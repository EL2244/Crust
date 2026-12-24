import Rime.Estimates.Proof.Via
import Rime.Estimates.Repair.Model.Protocol
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Sess
open Rime.Estimates.Sess
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q Q' α : Type} {R : Q → Type}
export Rime.Estimates.Sess (via_each via_call)
variable (f : Bytes → Prog Q R Out)
export Rime.Estimates.Sess (pointOf_via)
theorem verdict_via {G : Setting} (T : Signer G) (c k l ctx M' y y') :
    verdict T c f k l ctx M' y y' = (verdict T c call k l ctx M' y y' : P _).via f := by
  simp only [verdict, Hop.via_bind, Hop.via_pure, ← pointOf_via]
end Rime.Estimates.Repair.Sess
namespace Rime.Estimates.Repair
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G)
theorem noise_answer {T : Signer G} (x : T.P) (label : T.A x → Dig) (a : Held G) :
    (noise x label i).via a.answer = (fun r => blocks i a.rootKey a.pairKeys (label r)) <$> call (Ora.s x) := by
  simp only [noise, Hop.via_bind, Sess.via_call, Sess.via_each, Held.answer, map_eq_pure_bind]
  refine congrArg _ (funext fun r => Eq.trans (congrArg _ (funext fun j => ?_)) (each_pure _))
  unfold blocks; split_ifs <;> rfl
end Rime.Estimates.Repair
