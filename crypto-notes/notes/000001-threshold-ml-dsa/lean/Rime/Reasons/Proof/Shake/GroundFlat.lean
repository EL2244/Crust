import Rime.Proof.Shake.GroundFlat
import Rime.Reasons.Statement.Shake.Reductions
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Grounding
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
variable {I Q α β Z τ : Type} {V : Z → Type}
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
namespace Shown
theorem sent_relay (y : Model.Move ρ W) (s) : Each Sent (Reasons.relay (Rep := Rep) y s) := by
  cases y
  case deliver | recover => exact sent_map _ (sent_send _)
  all_goals exact sent_map _ (Grounding.sent_relay _ s)
end Shown
open Rime.Shake.Swing
namespace Shown
theorem chain_congr (C : Whole.Coding (signer ρ W)) (use : Bool)
    {g g' : (c : Shell.Sg (setting ρ W) ⊕ (Shown.chain C use).Z) → Prog Z V (Two (Signing W.identity (HonestParty (setting ρ W))) (Shown.chain C use).V c)}
    (e : shift (shift (shift (shift g))) = shift (shift (shift (shift g')))) :
    (∀ y s, ((Shown.chain C use).host (.inr y) s).via g = ((Shown.chain C use).host (.inr y) s).via g') ∧
    ∀ f s, ((Shown.chain C use).last f s).via g = ((Shown.chain C use).last f s).via g' := by
  refine ⟨fun y s => (Hop.via_map ..).trans (Eq.trans (congrArg _ ?_) (Hop.via_map ..).symm), fun f s => ?_⟩
  · refine (Hop.via_serve ..).trans (Eq.trans (Each.serve ?_ (sent_relay y s.1) _) (Hop.via_serve ..).symm)
    rintro _ t ⟨y, rfl⟩
    refine right_congr (forward_congr _ _ _ _ _ _ rfl (forward_congr _ _ _ _ _ _ rfl
      (forward_congr _ _ _ _ y.call (fun r => (r, kept y r t.2.2.1)) (by cases y <;> rfl) ?_)))
    exact congrArg (Prog.via · _) e
  · have u (p : Shell.Full (signer ρ W) (Option (Shell.Forged (setting ρ W)))) :
        (right (right (right (right p)))).via g = (right (right (right (right p)))).via g' :=
      right_congr (right_congr (right_congr (right_congr (congrArg (Prog.via · _) e))))
    cases use <;> exact u _
end Shown
end Rime.Shake.Grounding
