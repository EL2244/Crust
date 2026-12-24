import Refine.MoulinHelped.Join.RulesEnds
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup} {α β γ : Type} (X : Tables)

theorem next_run_bind_wait {x : Run G α} {f : α → Run G β} {H H' : Here G} {L L' : Line} {m : Option Bytes}
    {x' : Got → Run G α} (h : next X (Run.prog x H) L = .wait m (fun r => Run.prog (x' r) H') L') :
    next X (Run.prog (x >>= f) H) L = .wait m (fun r => Run.prog (x' r >>= f) H') L' := by
  rw [next_run_bind, h]
  rfl

private theorem next_trade (m : Option Bytes) (g : Got → Run G α) (H : Here G) (L : Line) :
    next X (Run.prog (lift (query (.trade m)) >>= g) H) L = .wait m (fun r => Run.prog (g r) H) L := by
  rfl

theorem next_run_ends {x : Run G α} {g : α → Run G β} {H H₁ : Here G} {L L₁ : Line} {a : α}
    (h : EndsR X x H L (.ok (a, H₁)) L₁) : next X (Run.prog (x >>= g) H) L = next X (Run.prog (g a) H₁) L₁ := by
  rw [next_run_bind, h.2]

theorem send_wait (K : Kem) (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (L Lm : Line) (m : Bytes)
    (hm : EndsP X (H.message b) L (.ok m) Lm)
    (hnl : H.l.fields.any (fun | .echo w _ to' .. => decide (H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (H.l.attempts ≠ 0) | .sum .. => if H.l.fast then decide (H.l.n = H.l.start + 3) else if H.l.task.receivers = ∅ then decide (H.l.n = 19 ∧ H.l.task.attempts ≠ 0) else decide (H.l.party ∈ H.l.task.parties) | _ => false) = false)
    (hp : H.l.picks = []) (F : Last (Broadcast G × (Party G → MoulinMajority.Vals)) → Run G β) :
    next X (Run.prog (Here.oneRound K b echo lists spread .other >>= F) H) L =
      .wait (if H.Sends then some m else none)
        (fun got => Run.prog (Here.answer K false got >>= F) { H with l := { H.l with last := b }, echo := echo, lists := lists, spread := spread }) Lm := by
  have hf : H.staged .other = H := by
    show ({ H with l := { H.l with live := H.l.live, taken := H.l.taken, picks := [] } } : Here G) = H
    rw [← hp]
  unfold Here.oneRound Here.send
  simp only [LawfulMonad.bind_assoc]
  rw [next_run_ends X (endsR_get H L)]
  simp only [hf]
  erw [next_run_ends X (endsR_lift (H := H) hm)]
  erw [next_run_ends X (endsR_set _ _ _)]
  erw [if_neg (by rw [Bool.not_eq_true]; exact hnl)]
  erw [next_trade]
  simp only [hf]
  rfl
end Refine.Helped
