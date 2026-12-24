import Gyre.Records.Late.Witness.Signs
import Gyre.Records.Quantum.Proof.Format
/-! # Witness: the format of the typed party with many records meets the premises of the late game -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Ext)
open Gyre.Keyed (Digest)
open Gyre.Records.Typed.Lifted
variable (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (mat : Rho → Vec 6 Fq → List Fq) (pub : Public p.N π)

/-- Witness. The format of the typed party has a table as the witness of signing needs. Most digests of this table are 0, so its run has collisions. -/
theorem plain_typed : ∃ T, Plain (format mat pub) T := by
  refine ⟨fun
    | .hash (.task (.sign ..) ..) => 1 | .hash (.task (.reshare ..) ..) => 2 | .hash (.list a ..) => a | .hash (.name a ..) => a | .hash _ => 0
    | .kappa .. => 0 | .challenge _ => Ext.of 1 | .stream .. => 0 | .pad .. => 0, fun a => ?_, fun _ => rfl, fun x y M M' o o' k k' h e => ?_,
    fun _ _ _ _ _ _ h => h⟩
  · have plain {α : Type} (c : Prog (Typed.Node p π) (fun _ => Digest) α) (n) (h : Law.Plain (fun _ => true) c n) : NoDraw c := by
      induction c generalizing n with
      | ret => trivial
      | draw => exact h
      | ask x f ih => exact fun r => ih r _ (h.2.2 r)
    exact plain _ _ (code_plain mat pub a)
  · have value (x : Job (kinds p π)) (M o k) : digest (format mat pub) (fun
        | .hash (.task (.sign ..) ..) => 1 | .hash (.task (.reshare ..) ..) => 2 | .hash (.list a ..) => a | .hash (.name a ..) => a | .hash _ => 0
        | .kappa .. => 0 | .challenge _ => Ext.of 1 | .stream .. => 0 | .pad .. => 0) (.list x M o k) = (tag x : Digest) := by
      rcases x with ⟨_, _ | _, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩ | ⟨⟨_, _ | _, _⟩, _⟩ <;> cases k <;> rfl
    have := congrFun ((value x M o k).symm.trans (e.trans (value y M' o' k'))) 0
    cases x <;> cases y <;> first | exact h rfl | exact absurd this (by simp only [tag]; decide)
/-- Witness. The format of the typed party meets the laws, with 7 calls for a datum. -/
theorem format_ok (h : p.N ≤ 2 ^ 20) : ∃ names, (format mat pub).Ok names 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4) := formats p π mat pub h
end Gyre.Records.Late.Witness
