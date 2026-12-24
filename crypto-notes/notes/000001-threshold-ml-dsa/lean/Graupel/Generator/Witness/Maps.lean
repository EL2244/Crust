import Graupel.Generator.Main
import Graupel.Statement.Plain
/-! The design's two tables and its map to quarters are step maps mod 769 whose arcs have 16 residues or more, so the
theorem covers them. A control shows that arcs of 17 residues or more do not fit these tables. -/
namespace Graupel.Generator.Witness
open Graupel.Generator

instance : Fact (Nat.Prime 769) := ⟨by norm_num⟩

/-- An odd map from the widths and values of its cells beyond the zero cell `[-16, 16]`. -/
def odd (widths : List ℕ) (values : List ℤ)
    (wide : ∀ c : Fin 31, 16 ≤ (widths.reverse ++ 33 :: widths).getD c 0 := by decide)
    (total : ∑ c : Fin 31, (widths.reverse ++ 33 :: widths).getD c 0 = 769 := by decide) : Steps 769 16 ℤ :=
  ⟨-384, 31, fun c => (widths.reverse ++ 33 :: widths).getD c 0,
    fun c => ((values.map (-·)).reverse ++ 0 :: values).getD c 0, wide, total⟩

def tableA : Steps 769 16 ℤ := odd [36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16]
  [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]
def tableB : Steps 769 16 ℤ := odd [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16]
  [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140]
/-- The quarter of `[0, 384]` that holds the size of the residue. -/
def quarters : Steps 769 16 ℤ :=
  ⟨-384, 7, ![96, 96, 96, 193, 96, 96, 96], ![3, 2, 1, 0, 1, 2, 3], by decide, by decide⟩

theorem first_cells : tableA.first ⟨15, by decide⟩ = -16 ∧ tableA.val ⟨15, by decide⟩ = 0 ∧
    tableB.first ⟨16, by decide⟩ = 17 ∧ tableB.val ⟨16, by decide⟩ = 27 ∧ quarters.first ⟨4, by decide⟩ = 97 := by
  decide +kernel

/-- The maps as the specification computes them, from the centred residue `v`: the cell of `|v|` is the count of cells that
begin below it. -/
def lookUp (widths : List ℕ) (values : List ℤ) (y : ZMod 769) : ℤ :=
  let v : ℤ := if y.val ≤ 384 then y.val else y.val - 769
  let cell := ((List.range 15).filter fun c => 16 + (widths.take c).sum < v.natAbs).length
  if cell = 0 then 0 else v.sign * values.getD (cell - 1) 0

theorem arc_of (f : Steps 769 16 ℤ) (g : ZMod 769 → ℤ)
    (h : ∀ c, ∀ i : Fin (f.len c), g (f.first c + (i.val : ℕ)) = f.val c) (y : ZMod 769) : f.at y = g y := by
  obtain ⟨x, rfl⟩ := f.places.surjective y
  rw [Steps.at, f.arc_places, f.places_apply, h]

theorem tableA_eq : ∀ y, tableA.at y = lookUp [36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16]
    [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137] y := arc_of _ _ (by decide +kernel)
theorem tableB_eq : ∀ y, tableB.at y = lookUp [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16]
    [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140] y := arc_of _ _ (by decide +kernel)
theorem quarters_eq : ∀ y, quarters.at y = ((min y.val (769 - y.val) - 1) / 96 : ℕ) :=
  arc_of _ (fun y => ((min y.val (769 - y.val) - 1) / 96 : ℕ)) (by decide +kernel)

/-- Control: the tables have arcs of 16 residues, so `w = 17` is too wide. -/
theorem not_wider : ¬ ∀ c, 17 ≤ tableB.len c := by decide

/-- The three maps are those of the design's block in the clear. -/
theorem tableA_step0 : ∀ y, tableA.at y = Graupel.step0 y := arc_of _ _ (by decide +kernel)
theorem tableB_step1 : ∀ y, tableB.at y = Graupel.step1 y := arc_of _ _ (by decide +kernel)
theorem quarters_quarter : ∀ y, quarters.at y = Graupel.quarter y := arc_of _ _ (by decide +kernel)
/-- Control: the second table is not the first map. -/
theorem tableB_ne_step0 : tableB.at 17 ≠ Graupel.step0 17 := by rw [tableB_step1]; decide +kernel

/-- The theorem at the design's sizes: dimension 768, 60 rows, two orbits and `2 ^ 75` samples. -/
theorem at_sizes (D : Distinguisher 769 767 16 60 2 ℤ) :
    |generator D - ∑ h : Fin 60, lweRamp 769 767 16 (reduction h D)| ≤ 120 / (769 : ℝ) ^ 768 ∧
    ∀ h, D.Calls (fun _ => true) (2 ^ 75) → (reduction h D).Calls (fun _ => true) (2 ^ 75) := by
  refine ⟨?_, fun h => (from_lwe 769 767 16 60 2 ℤ D).2 h _⟩
  have := (from_lwe 769 767 16 60 2 ℤ D).1
  norm_num at this ⊢
  exact this
end Graupel.Generator.Witness
