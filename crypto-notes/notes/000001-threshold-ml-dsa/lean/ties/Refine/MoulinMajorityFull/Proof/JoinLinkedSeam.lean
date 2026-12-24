import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import Refine.MoulinMajorityFull.Proof.JoinPlanWireLocal
import Refine.MoulinMajorityFull.Proof.JoinPointsLocalLate
import Refine.MoulinMajorityFull.Proof.StartSeamK
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Seamed
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (K : Kem) (d : Duty G)

theorem pure_inj {α : Type} {a b : α} (h : (pure a : Prog Query Query.Ans α) = pure b) : a = b := by cases h; rfl
theorem report_ends (keep : OutputShares) : EndsBy keyView keep PartySteps.done (reportTail (G := G)) := by
  refine ⟨⟨fun b => .inl ⟨b, rfl⟩, fun e H => ?_⟩, fun e H v H' y kp he hv => ?_⟩
  · cases e <;> exact ⟨_, _, rfl, rfl⟩
  · cases v <;> cases hv
def poolEnd (keep : OutputShares) : Last (Option ReadyBatch) → Run G (Last (ReadyBatch × OutputShares))
  | .done (some p) => pure (.done (p, keep))
  | .done none => pure (.last [])
  | .last m => pure (.last m)
theorem pool_ends (keep : OutputShares) : EndsBy poolView keep PartySteps.done (poolEnd (G := G) keep) := by
  refine ⟨⟨fun b => .inl ⟨b, rfl⟩, fun e H => ?_⟩, fun e H v H' y kp he hv => ?_⟩
  · rcases e with (_ | _) | _ <;> exact ⟨_, _, rfl, rfl⟩
  · rcases e with (_ | p) | _ <;> cases pure_inj he <;> cases hv
    exact ⟨rfl, rfl, _, rfl, rfl⟩
theorem online_ends (keep : OutputShares) : EndsBy onlineView keep onlineFin (pure : Last Bool → Run G (Last Bool)) := by
  refine ⟨⟨fun b => ?_, fun e H => ?_⟩, fun e H v H' y kp he hv => ?_⟩
  · cases b
    exacts [.inr rfl, .inl ⟨_, rfl⟩]
  · cases e <;> exact ⟨_, _, rfl, rfl⟩
  · cases v <;> cases hv
theorem batch_endsE (S : Finset (Party G)) (key : KeyInfo) (n : ℕ) : EndsK K (.batch S key n) d.share d (batchRestK K d key) poolEnd := by
  intro κ H hH
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [batchRestK, withKeep_late, StateT.run_bind, pass_run, pure_bind, StateT.run_get, Here.passed_of hk, entered, hH]
  simp only [late, lateP_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [poolEnd]

theorem quiet_of {rest : Last (PrepResult G) → Run G β} (share : Vals) (F : PrepResult G → Here G → PostCommit G γ) (tail : OutputShares → Last γ → Run G β)
    (hF : ∀ κ H, ∃ s k, F κ H = .send s k) (ht : ∀ X keep e H l, pointsAsked X (Run.prog (tail keep e) H) l = [] ∧ (next X (Run.prog (tail keep e) H) l).line = some l)
    (done : ∀ κ, rest (.done κ) = do let keep ← pass κ share; let H ← get; late K keep (serve d keep) (F κ H) >>= tail keep)
    (last : ∀ m, rest (.last m) = lift (halt .fail) ∨ ∃ v, rest (.last m) = pure v) : RestQuiet rest := by
  intro X e H l hl
  refine ⟨fun z hz hr => ?_, ?_⟩
  swap
  · rcases e with κ | m
    swap
    · rcases last m with e | ⟨v, e⟩ <;> rw [e] <;> rfl
    obtain ⟨s, k, e⟩ := hF κ H.passed
    obtain ⟨msg, hm⟩ := Wired.gives_message (X := X) (Here.staged H.passed s.step)
      (s.body (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share))
    have := late_send_next X K _ (serve d (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share)) s k (tail (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share)) _ l hl msg (hm l).1
    rw [done]
    simp only [Run.prog, StateT.run_bind, pass_run, pure_bind, StateT.run_get] at this ⊢
    rw [e, this]
    split
    exacts [(ht X _ _ _ _).2, rfl]
  rcases e with κ | m
  · rw [done] at hz
    simp only [Run.prog, StateT.run_bind, pass_run, pure_bind, StateT.run_get] at hz
    obtain ⟨s, k, e⟩ := hF κ H.passed
    rw [e, pointsAsked_prg_bind] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact absurd (pointsIn_late X K d _ (.send s k) _ l hl z hz hr) List.not_mem_nil
    · split at hz
      · exact absurd ((ht X _ _ _ _).1.symm ▸ hz :) List.not_mem_nil
      · exact absurd hz List.not_mem_nil
  · rcases last m with e | ⟨v, e⟩ <;> rw [e] at hz <;> exact absurd hz List.not_mem_nil
theorem key_seam (ρ : ℕ) : Seam K keyView d (.keygen ρ) 0 (keyRest K d) :=
  ⟨quiet_of K d 0 (fun _ H => keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
    (fun _ e => match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)) (fun _ _ => ⟨_, _, rfl⟩)
    (fun _ _ e _ _ => by cases e <;> exact ⟨rfl, rfl⟩) (fun _ => rfl) fun _ => .inl rfl, fun _ => reportTail, keyRest_ends K d ρ, report_ends⟩
theorem batch_seam (S key) (n : ℕ) : Seam K poolView d (.batch S key n) d.share (batchRestK K d key) :=
  ⟨quiet_of K d d.share (fun κ H => openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed) (fun keep e => pure (withKeep keep e))
    (fun _ _ => ⟨_, _, rfl⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ => by simp only [batchRestK, map_eq_pure_bind]) fun _ => .inr ⟨_, rfl⟩, _, batch_endsE K d S key n, pool_ends⟩

theorem reshare_seam (S key ρ) : Seam K keyView d (.reshare S key ρ) d.share (reshareRest K d key ρ) :=
  ⟨quiet_of K d d.share (fun _ H => resharing H.l.task H.l.party key ρ 0)
    (fun _ e => match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)) (fun _ _ => ⟨_, _, rfl⟩)
    (fun _ _ e _ _ => by cases e <;> exact ⟨rfl, rfl⟩) (fun _ => rfl) fun _ => .inl rfl, fun _ => reportTail, reshareRest_ends K d S key ρ, report_ends⟩
end Refine.MoulinMajorityFull.Seamed
