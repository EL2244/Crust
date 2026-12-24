import Refine.MoulinHelped.Join.TakeNext
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (X : Tables) (K : Kem)

theorem next_trade (M : Option Bytes) (H : Here G) (L : Line) :
    next X (Run.prog (lift (query (.trade M)) : Run G Got) H) L = .wait M (fun r => pure (.ok (r, H))) L := rfl

def lastOf (l : Link G) : Bool :=
  l.fields.any fun
    | .echo w _ to' .. => decide (l.party ∉ to' ∧ (l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (l.attempts ≠ 0)
    | .sum .. => if l.fast then decide (l.n = l.start + 3) else if l.task.receivers = ∅ then decide (l.n = 19 ∧ l.task.attempts ≠ 0) else decide (l.party ∈ l.task.parties)
    | _ => false
theorem lastOf_same {l l' : Link G} (hS : Same l l') : lastOf l = lastOf l' := by
  unfold lastOf; rw [hS.fields, hS.party, hS.attempts, hS.t, hS.n, hS.start, hS.short]

/-- A round of a session, written out: the message of the body b, the trade, and the answer. -/
theorem Here.send_eq (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    Here.oneRound K b echo lists spread step = (do
      let H ← get
      let H := H.staged step
      let m ← lift (H.message b)
      set { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }
      if H.l.fields.any (fun
          | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0
          | .sum .. => if H.l.fast then H.l.n = H.l.start + 3 else if H.l.task.receivers = ∅ then H.l.n = 19 ∧ H.l.task.attempts ≠ 0 else H.l.party ∈ H.l.task.parties
          | _ => false) then pure (.last m)
      else lift (query (.trade (if H.Sends then some m else none))) >>= Here.answer K (step matches .commit) :
        Run G (Last (Broadcast G × (Party G → Vals)))) := rfl

theorem late_send_eq (keep : OutputShares) (sv : (x : Ask) → Run G x.Ans) (s : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G γ) :
    late K keep sv (.send s k) = Here.oneRound K (s.body keep) s.echo s.lists s.spread s.step >>= Here.onward fun r l => late K keep sv (k r l) :=
  rfl

theorem late_send_next (keep : OutputShares) (sv : (x : Ask) → Run G x.Ans) (s : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G γ) (rest : Last γ → Run G β) (H : Here G) (L : Line) (hp : L.past = [])
    (msg : Bytes)
    (hm : exec X ((H.staged s.step).message (s.body keep)).run L =
      (.ok (.ok msg), L)) :
    let H1 : Here G := H.staged s.step
    let H2 : Here G := { H1 with l := { H1.l with last := s.body keep }, echo := s.echo, lists := s.lists, spread := s.spread }
    next X (Run.prog (late K keep sv (.send s k) >>= rest) H) L =
      if lastOf H1.l = true then
        next X (Run.prog (rest (.last msg)) H2) L
      else .wait (if H1.Sends then some msg else none) (fun got => Run.prog (Here.answer K (s.step matches .commit) got >>=
        Here.onward (fun r l => late K keep sv (k r l)) >>= rest) H2) L := by
  intro H1 H2
  have hmsg : EndsR X (lift (H1.message (s.body keep)) : Run G Bytes) H L (.ok (msg, H)) L :=
    endsR_lift (X := X) ⟨hm, next_of_exec X _ L _ _ hp hm⟩
  have hset : next X (Run.prog (set H2 : Run G PUnit) H) L = .done (.ok (⟨⟩, H2)) L := (endsR_set (X := X) H H2 L).2
  rw [late_send_eq, next_run_bind, next_run_bind, Here.send_eq]
  rw [next_run_bind, (endsR_get (X := X) H L).2]
  dsimp only
  rw [next_run_bind]; erw [hmsg.2]
  dsimp only
  rw [next_run_bind]; erw [hset]
  simp only [H1, H2]
  by_cases hc : lastOf (H.staged s.step).l = true
  · rw [if_pos, if_pos]
    · rfl
    all_goals exact hc
  · rw [if_neg]
    · conv_rhs => rw [if_neg hc]
      rw [next_run_bind, next_trade]
      dsimp only
      rfl
    · exact hc

end Refine.Helped
