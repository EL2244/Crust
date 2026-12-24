import MoulinTracked.Proof.Lines35.LibNamesDefs
import MoulinTracked.Proof.Lines35.Spec

open MeasureTheory Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

noncomputable def lines : PLines (Fin H) Point 93 where
  pt := point
  low := 4
  w l k := if k.val < 4 then 1 else weight (lineType l) k
  h := 2
  σt := √2575222

noncomputable def V : Matrix (Fin H) (Fin H) ℝ := fun i j => (U i j : ℝ) / √H

abbrev Fn := Signs → (Fin H → ℝ) → ℝ

noncomputable def moment (p : ℕ) (G : Fn) : ℝ := ∑ A, law.u A * ∫ y, G A y ^ p ∂(γ (Fin H))

def NormLt (G : Fn) (p : ℕ) (N : ℚ) : Prop := moment p G < (N : ℝ) ^ p

noncomputable def F : Fn := fun A y => (law.S A).F rho y

noncomputable def F0 (y : Fin H → ℝ) : ℝ := ∑ A, law.u A * F A y

noncomputable def evenSub (L : ℕ) : Finset (Names.Sub (Fin H) 93) :=
  univ.filter fun S => EvenS lines S ∧ (∀ l, Even (S l).card) ∧ (inc S).card = 2 * L

noncomputable def Z (L K : ℕ) : Fn := fun A y => ∑ S ∈ evenSub L, chiS A S * GS lines V 1 S K y

def evens (a b : ℕ) : Finset ℕ := (Icc a b).filter Even

noncomputable def low (L : ℕ) : Fn := fun A y => ∑ K ∈ evens 4 52, rho ^ K * Z L K A y

noncomputable def lowDeg (K : ℕ) : Fn := fun A y => ∑ L ∈ Icc 4 K, Z L K A y

noncomputable def delta (l : Fin H) (k : ℕ) : ℝ := if k = 0 then 0 else lc lines rho l ∅ k

noncomputable def row (r K : ℕ) : (Fin H → ℝ) → ℝ :=
  Pi (rot V fun x => ∑ R ∈ powersetCard r (univ : Finset (Fin H)), chaos R K (fun m => ∏ l ∈ R, delta l (m l)) x)

noncomputable def rows2 (K : ℕ) (y : Fin H → ℝ) : ℝ := ∑ r ∈ Icc 2 K, row r K y

noncomputable def base52 (y : Fin H → ℝ) : ℝ := ∑ K ∈ evens 4 52, (row 1 K y + rows2 K y)

noncomputable def above52 (y : Fin H → ℝ) : ℝ := F0 y - 1 - base52 y

noncomputable def high : Fn := fun A y => F A y - F0 y - ∑ L ∈ Icc 4 52, low L A y

end MoulinTracked.Proof.Lines35
