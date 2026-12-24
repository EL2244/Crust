import Common.Hops.Proof.Basic
import Common.Hops.Statement.Solver
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.MsisSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Sess
open Classical Function Shared.Games Common
variable {Q : Type} {R : Q → Type}
def reads {G : Setting} {T : Signer G} (s : (x : T.P) → Prog Q R (T.A x)) (f : Bytes → Prog Q R Out) :
    (x : Dealt.Call T) → Prog Q R x.Reply
  | .s x => s x | .f y => f y | .tries => pure none | .deal _ => pure none | .load .. => pure false | .name .. => pure ()
  | .request .. => pure (none, [])
theorem msis_shape (G : Setting) (T : Signer G) (C' : PieceSet G) (w : ℕ)
    (hw : ∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) :
    (toMsis T C').Reads Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => reads
      (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) (max · 1) ∧
    (toMsis T C').Steps Dealt.Call.isOra (Sum.elim (fun _ => true) fun _ => true) (fun _ => True) w := by
  refine ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..) | cases h
  · refine Law.calls_iff.1 (Law.calls_mono (calls_via (c := fun _ => true) (k := 1) (n := w) ?_ fun z => ?_) (by omega))
    · cases x <;> simp only [Dealt.answer]
      case s | f => exact (h rfl).elim
      case tries => exact calls_ite (fun _ _ => trivial) trivial
      case deal | load | name => trivial
      case request =>
        split <;> [skip; trivial]
        refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (hw ..) fun y => ?_) (by omega))
        cases y <;> first | exact calls_one _ | exact calls_ite (calls_one _) trivial
    · cases z <;> exact calls_one _
theorem msis_coded {j : ℕ} (hj : 2 ≤ j) (G : Setting) (T : Signer G) :
    Coded (R' := fun _ : Bytes => Out) (V := Dealt.Ora.Ans (T := T)) Dealt.Call.isOra (fun _ => true)
      (fun _ : Unit => reads (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) j := by
  refine fun A _ code => ⟨fun z => code _, fun _ _ h => h, fun _ x hx => ?_⟩
  cases x with
  | s x => exact .inr ⟨rfl, by rw [if_neg (by omega)]; exact ⟨hj, fun _ => trivial⟩⟩
  | f y => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
  | _ => cases hx
end Rime.Mldsa87.MaskedForm.Sess
