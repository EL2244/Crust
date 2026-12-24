import Refine.MoulinMajorityFull.Proof.JoinSettleSend
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (X : Tables) (K : Kem)

theorem early_send_eq (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G γ) :
    early K (.send s k) = get >>= fun H => Here.send K (s.body H.own) s.echo s.lists s.spread s.step >>= fun x => match x with
      | .last m => pure (.last m) | .done (r, l) => (pure () : Run G Unit) >>= fun _ => early K (k r l) := by
  simp only [early, earlyP, partyRole]
  rfl

theorem early_send_next (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G γ) (rest : Last γ → Run G β)
    (H : Here G) (L : Line) (hp : L.past = []) (msg : Bytes)
    (hm : exec X ((H.staged s.step).message (s.body H.own)).run L = (.ok (.ok msg), L)) :
    let H1 : Here G := H.staged s.step
    let H2 : Here G := { H1 with l := { H1.l with last := s.body H.own }, echo := s.echo, lists := s.lists, spread := s.spread }
    next X (Run.prog (early K (.send s k) >>= rest) H) L =
      if H1.l.fields.any (fun | .echo w _ to' .. => H1.l.party ∉ to' ∧ (H1.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H1.l.attempts ≠ 0 | _ => false) then
        next X (Run.prog (rest (.last msg)) H2) L
      else .wait (if H1.Sends then some msg else none) (fun got => Run.prog (Here.answer K (s.step matches .commit) got >>=
        Here.onward (fun r l => early K (k r l)) >>= rest) H2) L := by
  intro H1 H2
  have hmsg : EndsR X (lift (H1.message (s.body H.own)) : Run G Bytes) H L (.ok (msg, H)) L :=
    endsR_lift (X := X) ⟨hm, next_of_exec X _ L _ _ hp hm⟩
  have hset : next X (Run.prog (set H2 : Run G PUnit) H) L = .done (.ok (⟨⟩, H2)) L := (endsR_set (X := X) H H2 L).2
  rw [early_send_eq, next_run_bind, next_run_bind, (endsR_get (X := X) H L).2]
  dsimp only
  rw [next_run_bind, Here.send_eq]
  rw [next_run_bind X (get : Run G (Here G)) _ H L, (endsR_get (X := X) H L).2]
  dsimp only
  rw [next_run_bind]; erw [hmsg.2]
  dsimp only
  rw [next_run_bind]; erw [hset]
  simp only [H1, H2]
  by_cases hc : ((H.staged s.step).l.fields.any
      fun | .echo w _ to' .. => (H.staged s.step).l.party ∉ to' ∧ ((H.staged s.step).l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => (H.staged s.step).l.attempts ≠ 0 | _ => false) = true
  · rw [if_pos, if_pos]
    · rfl
    all_goals exact hc
  · rw [if_neg]
    · conv_rhs => rw [if_neg hc]
      rw [next_run_bind, next_trade]
      dsimp only
      congr 1
      funext r
      simp only [Run.prog, StateT.run_bind, ExceptT.run_bind]
      rw [pure_bind]
      congr 1
      congr 1
      cases r with
      | none => rfl
      | some x => obtain ⟨c, p, n⟩ := x; rfl
    · exact hc

end Refine.MoulinMajorityFull
