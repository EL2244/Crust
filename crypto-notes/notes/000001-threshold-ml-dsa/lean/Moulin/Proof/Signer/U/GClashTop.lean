import Moulin.Proof.Signer.U.GClashLog
import Moulin.Proof.Signer.U.GPlan
import Moulin.Proof.Signer.U.TopBuilt
open Common.Hop
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Common.Hop (Tools Apart logger lower)
open Common (Gains Sends)
open Common.Hop.Tools (collide_le)
open Shared.Gauss.Share (calls_lower)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem calls_clash (c : Ora → Bool) (o : Plea) (s : State G) (l : Book) : Law.Calls c (clash o s l) 1024 := by
  cases o with
  | found no k => trivial
  | pair no f =>
    simp only [clash]; cases s.stored[no]?
    · trivial
    · simp only [Option.elim]
      exact Law.calls_mono (calls_add (n := 1) (m := 14) (calls_one _) fun _ =>
        calls_add (n := 14) (m := 0) (Firm.Built.calls_spots (fun y => calls_hash y) _ f) fun _ => trivial) (by omega)
theorem clash_le (T : Tools) (A : Attacker G Plea) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOra A) (hM : Sends Call.isOra A M) :
    (clashed : Game Unit (Call.Reply (G := G)) Plea).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  show (Game.on Ora.law (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds)
    fun o s => clash o s.1 s.2).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds) A watched T Call.isOra
    (fun o s => clash o s.1 s.2) mark LoggedB ?_ ?_ ?_ ?_ v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · exact (show LoggedB ((State.init : State G), ([] : Book)) [] from ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
  · intro x s L o h
    cases x <;> first | exact fun _ => h | cases o
  · exact fun x s L _ => step_loggedB x s L
  · exact fun o s L h => last_loggedB o s L h
  · intro x s o
    cases x <;> first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases o
  · intro z z' y a b _
    cases z <;> first | exact take_mass _ | cases a
  · exact (T.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 1024 ⟨fun _ => trivial, fun x s _ _ =>
      Chain.spends_any (calls_lower _ (Shared.Gauss.Core.calls_map _ (calls_answer ..))), fun o s _ => calls_lower _ (calls_clash _ o s.1 s.2)⟩
theorem clash_of (T : Tools) : Clash := fun _ A v M hv hM => (split T A).trans (add_le_add le_rfl (clash_le T A v M hv hM))
end Moulin.Proof.FirmUp
