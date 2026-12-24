import Refine.GlazeSamples.Statement.Wide
import Mathlib.RingTheory.AdjoinRoot
/-! # The ring K = F_P[X] / (X^5 - 2) (section 3 of specs/glaze-lasting-samples.md)

That it is a field stands in Refine.GlazeSamples.Main.few, from Glaze.Samples.Main.polynomial. -/
noncomputable section
namespace Refine.GlazeSamples
open Polynomial Finset
open Glaze (F)

abbrev Kq := AdjoinRoot (X ^ 5 - C 2 : F[X])
/-- The element with these coefficients, and the coefficients of an element, lowest first. -/
def Kq.of (v : Fin 5 → F) : Kq := ∑ i, v i • AdjoinRoot.root _ ^ i.val
def Kq.coords (e : Kq) (i : Fin 5) : F := (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (2 : F) (by decide : 5 ≠ 0)) e).coeff i
/-- The five words hold this element. -/
def IsE (x : glaze_lasting_samples.field.K) (e : Kq) : Prop := IsK x e.coords
/-- Elements from residues in a row, five for each. -/
def Kq.group (v : List F) (n : ℕ) : List Kq := (List.range n).map fun s => .of fun i => v[5 * s + i.val]!

end Refine.GlazeSamples
