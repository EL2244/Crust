import Refine.Freshet.Proof.Carry.Joint
/-! # The end of the reduction's run -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Last

/-- The test of the card leaves what is kept, or notes the first forged vouch. -/
def Tested (a : Rho × Mat) (t t' : Kept Y) : Prop := t' = t ∨ ¬ t.Stopped ∧ ∃ m list who body, t.members = some m ∧
  t' = { t with forged := forgedIn (Y.group m a) t list who body }
/-- After the adversary's moves the reduction gives a forgery with no token, or asks for the token of one party and hands it in. -/
theorem finish_eq (a : Rho × Mat) (pub : Party Y → Bytes) (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) :
    ∃ tail : Code.Output × Kept Y → Below Y (Dealing.Forgery Y.G × Kept Y), finish a pub E A = (A (a, pub)).serve (relay a pub) .start >>= tail ∧
      ∀ r, (∃ F t', tail r = pure (F, t') ∧ F.vouches = (fun _ => none) ∧ Tested a r.2 t') ∨
        ∃ j pk τ, ∃ who : Fin Y.G.D ↪ Party Y, ∃ M s σ' t', who 0 ≠ j ∧ Tested a r.2 t' ∧ tail r = move (.sign j (PK.encode pk ++ τ)) >>= fun σ =>
          pure (⟨pk, τ, who, fun n => if who n = j then σ.join else none, M, s, σ'⟩, t') := by
  refine ⟨_, rfl, fun ⟨o, t⟩ => ?_⟩
  dsimp only
  split
  · rename_i m c e hm _
    split
    · exact .inl ⟨_, _, rfl, rfl, .inl rfl⟩
    · rename_i run
      split
      · split
        · rename_i who hw
          refine .inr ⟨_, _, _, who, _, _, _, _, ?_, .inr ⟨run, m, _, _, _, hm, rfl⟩, rfl⟩
          unfold chosen at hw
          split at hw
          · rename_i h; cases hw; exact h.choose_spec.1
          · cases hw
        · exact .inl ⟨_, _, rfl, rfl, .inr ⟨run, m, _, _, _, hm, rfl⟩⟩
      · exact .inl ⟨_, _, rfl, rfl, .inr ⟨run, m, _, _, _, hm, rfl⟩⟩
  · exact .inl ⟨_, _, rfl, rfl, .inl rfl⟩

end Last
end Refine.Freshet.Whole
