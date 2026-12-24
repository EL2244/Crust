import Sylvanite.Spec.Passwords.AccountClaims
import Sylvanite.Proof.Math.Passwords.AccountMild
import Sylvanite.Proof.Math.Passwords.AccountLinY
import Sylvanite.Proof.Math.Passwords.AccountMoreLin
import Sylvanite.Proof.Math.Passwords.AccountMoreSlip
import Sylvanite.Proof.Math.Passwords.AccountTie
import Sylvanite.Proof.Math.Passwords.AccountTieCost
import Sylvanite.Proof.Math.Passwords.AccountIdeal
/-! `veiled_of`: the veiled claim for the accounts, from the crowded and slip bounds of the parts. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Ind
variable {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak} {hard} {shape : Bytes → Option Shape}
variable {o : Oprf M Leak} {work δ δ'}

theorem veiled_of (N : M.Slices) (c : Crowded shape (fun g => g.play S hard) o work δ)
    (s : Slips (M := M) (fun g => g.play S hard) shape work δ') :
    Veiled (fun g => g.play S hard) shape o work fun q w => δ q w + (δ' q w + (q : ℝ≥0∞) ^ 2 / 2 ^ 256) := by
  have obs : ∀ A b T, o.Covers weights b T A → adv ((clients shape).game.play S hard A) ((actor shape).game.play S hard A) ≤
      loss shape o work (fun q w => δ q w + (δ' q w + (q : ℝ≥0∞) ^ 2 / 2 ^ 256)) b T A := fun A b T h => by
    have l := safe_bounds (layer_bounds h.1)
    have r := real_close S hard shape N A
    rw [mild_play, mildSlip_play] at r
    rw [actor_eq, mild_play]
    refine (adv_triangle _ _ _).trans ((add_le_add (r.trans (s false _ b l)) (c _ b T ⟨l, h.2⟩)).trans_eq ?_)
    rw [loss]; ring
  refine ⟨obs, fun A b T h => ?_⟩
  have e := (actor shape).play_swapped hard S (actor_linear shape) A
  refine (adv_triangle _ ((actor shape).game.play S hard (reads (swapped false A))) _).trans (add_le_add (obs _ b T (h false)) ?_)
  rw [e]
  exact (adv_comm ..).trans_le (obs _ b T (h true))

end Sylvanite.Pw.Account
