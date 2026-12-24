import Refine.MoulinHelped.Join.RulesRun
import Refine.MoulinHelped.Join.SettleCore
import Refine.MoulinHelped.Join.TakeSplit
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (X : Tables)

def lateMid (r : Broadcast G) (H : Here G) : Here G :=
  { H with l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f r.list).elim 0 fun y =>
      (List.range H.l.live).countP fun n => (y 0 n).1 = 1 }, past := r :: H.past }

theorem late_mid (n : ℕ) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (H H₀ : Here G)
    (g : Broadcast G × (Party G → Vals) → Run G β) (L : Line) (h2 : 2 ≤ n) (hw : ¬ (n = 22 ∧ H.l.task matches .keygen _))
    (hk : H.l.task.slots = 0) :
    next X (Run.prog (takeRest n x r bad H >>= g) H₀) L = next X (Run.prog (takeEnd x r bad (lateMid r H) >>= g) (lateMid r H)) L := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [takeRest, takeMid, h0, h1, if_false, Task.receives, hk, if_true]
  rw [if_neg]
  · rfl
  · exact hw

theorem lateHead_bind {γ : Type} (a : OnlineRun G) (F : PostCommit G γ) (fin : γ → PostCommit G (Option ReadyBatch)) (s : State G) :
    lateHead X a (F >>= fin) s = match lateHead X a F s with
      | (.send m k, s') => (.send m fun r l => k r l >>= fin, s')
      | (.done b, s') => lateHead X a (fin b) s'
      | (.fail, s') => (.fail, s')
      | (.ask x k, s') => (.ask x fun y => k y >>= fin, s') := by
  induction F generalizing s with
  | done b => rfl
  | fail => rfl
  | send m k _ => rfl
  | ask x k ih => exact ih _ _

theorem lateHead_not_ask {γ : Type} (a : OnlineRun G) (F : PostCommit G γ) (s : State G) (x : Ask) (k : x.Ans → PostCommit G γ)
    (s' : State G) : lateHead X a F s ≠ (.ask x k, s') := by
  induction F generalizing s with
  | done b => simp [lateHead]
  | fail => simp [lateHead]
  | send m k' _ => simp [lateHead]
  | ask y k' ih => exact ih _ _

theorem settle_send (e : ℕ) (m : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (s : State G)
    (a : OnlineRun G) (ha : s.runs[e]? = some a) :
    Tables.valueOf X.ora (State.settle realHooks e (.send m k) s) =
      (let y := a.send m (m.body a.own.2) k s.tags; (.sent (m.body a.own.2), { s with runs := s.runs.set e y.1, tags := y.2 })) := by
  simp only [State.settle, ha, Option.elim, realHooks, pure_bind, Option.getD_some]; rfl

theorem step_after (e : ℕ) (m : Outgoing G OutputShares) (b : Message G) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch))
    (s : State G) (a : OnlineRun G) (ha : s.runs[e]? = some a) :
    ((s.runs.set e (a.send m b k s.tags).1).map (·.log.head?.elim .other (·.1.step)))[e]? = some m.step := by
  have he : e < s.runs.length := by
    rcases Nat.lt_or_ge e s.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; simp at ha
  simp [he, Run.send]
end Refine.Helped
