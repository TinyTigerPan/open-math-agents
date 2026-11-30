import Mathlib

/-!
# Small regions cut out by random diagonals

Source: https://mathoverflow.net/questions/360785
Credit: @TinyTigerPan

Each original square independently receives either diagonal with probability one half.
Wolfgang's unit cell is a diamond of area two in the original coordinates. A domino
is a pair of such cells sharing a side. We compare the *closure* of a complementary
component with its shape: a drawn diagonal can be an interior slit in a domino.
Only fully enclosed regions are counted; the denominator is the original grid area.
-/

namespace OMA.S_mo_360785

open Filter Set

abbrev Board (n : ℕ) := Fin n × Fin n → Bool

/-- The complement in the plane of all the drawn closed diagonal segments. -/
def passages {n : ℕ} (b : Board n) : Set (ℝ × ℝ) :=
  {p | ¬ ∃ i j : Fin n,
    let x := p.1 - (i.val : ℝ)
    let y := p.2 - (j.val : ℝ)
    0 ≤ x ∧ x ≤ 1 ∧ (if b (i, j) then y = x else y = 1 - x)}

/-- The closed rotated square centered at an original lattice vertex. -/
def diamond (i j : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.1 - (i : ℝ)| + |p.2 - (j : ℝ)| ≤ 1}

def isRegion {n : ℕ} (b : Board n) (shape : Set (ℝ × ℝ)) : Prop :=
  ∃ p ∈ passages b, closure (connectedComponentIn (passages b) p) = shape

/-- Possible lower coordinates of the centers, leaving room for the whole shape. -/
def anchors (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)

noncomputable def singles {n : ℕ} (b : Board n) : ℕ := by
  classical
  exact ((anchors (n - 1)).filter fun (i, j) => isRegion b (diamond i j)).card

noncomputable def dominoes {n : ℕ} (b : Board n) : ℕ := by
  classical
  let a := anchors (n - 2)
  exact (a.filter fun (i, j) => isRegion b (diamond i j ∪ diamond (i + 1) (j + 1))).card +
    (a.filter fun (i, j) => isRegion b (diamond i (j + 1) ∪ diamond (i + 1) j)).card

/-- Average the count uniformly over boards, then divide by the original area. -/
noncomputable def density (n : ℕ) (count : Board n → ℕ) : ℝ :=
  (∑ b : Board n, (count b : ℝ)) / (Fintype.card (Board n) : ℝ) / (n : ℝ) ^ 2

theorem main :
    Tendsto (fun n => density n singles) atTop (nhds (1 / 16)) ∧
    Tendsto (fun n => density n dominoes) atTop (nhds (1 / 64)) := by
  sorry

end OMA.S_mo_360785
