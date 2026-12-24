import Refine.MoulinMajorityFull.Proof.LevelPaceFlow
import Refine.MoulinMajorityFull.Proof.LevelPacePartySend
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {β : Type} (K : Kem)

theorem sc_ended (lock : Bool) : SC SmallH (Here.ended (G := G) (β := β) lock) 0 (fun _ => False) := by
  unfold Here.ended
  refine SC.mono (Q := fun _ => False) (SC.bind (Q' := fun _ => False) (sc_get (c := 0)) (c' := 0) fun H hH => ?_) (by omega)
  split_ifs
  · exact (sc_lift (cost_leave _)).next (c' := 0) (fun _ => sc_lift (cost_halt _)) le_rfl
  · exact sc_lift (cost_halt _)
theorem smallH_staged (H : Here G) (step : Step) (h : SmallH H) : SmallH (H.staged step) := h
theorem send_party (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    {f : Last (Broadcast G × (Party G → Vals)) → Run G β} {P : β × Here G → ℕ → ℕ → Prop} (hP : Up P) {t n : ℕ} (H : Here G)
    (hH : SmallH H) (ul : ∀ m H', SmallH H' → PS t (n + 32899) ((f (.last m)).run H') P)
    (ud : ∀ t', t = t' + 1 → ∀ y H', SmallH H' → PS t' n ((f (.done y)).run H') P) :
    PS t (n + 32899 + 512) (((partyRole K).oneRound b echo lists spread step >>= f).run H) P := by
  simp only [Role.oneRound, partyRole, Here.sendHead, lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_lift,
    LawfulMonad.pure_bind, LawfulMonad.bind_assoc]
  refine (cost_message _ (smallH_staged H step hH) b).then' (fun m _ => ?_) hP
  have h₁ : SmallH ({ H.staged step with l := { (H.staged step).l with last := b }, echo := echo, lists := lists, spread := spread } : Here G) := hH
  split
  · simp only [StateT.run_pure, LawfulMonad.pure_bind]
    exact (ul m _ h₁).up hP le_rfl
  · simp only [StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine ps_bind (ps_trade _ fun t' e got => ?_)
    rcases got with _ | ⟨common, private', k⟩
    · simp only [LawfulMonad.pure_bind]
      exact (sc_ended (β := Last (Landing G)) _ _ h₁).then' (fun r hr => hr.2.elim) hP
    · simp only [LawfulMonad.pure_bind, StateT.run_map, map_eq_pure_bind, LawfulMonad.bind_assoc, StateT.run_bind,
        StateT.run_pure]
      rw [show n + 32899 = (n + 32768) + 131 by omega]
      refine (sc_takeHead common private' _ h₁).then' (fun r hr => ?_) hP
      try simp only [StateT.run_bind, StateT.run_pure, StateT.run_map, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      exact (sc_takeTail K r.1 _ hr.1).then' (fun r' hr' => ud t' e _ _ hr'.1) hP
theorem budget_party (t x m F : ℕ) (hc : 2 ^ 16 ≤ F) (hm : (t + 1) * F + F + x = m + 32899 + 512) :
    t * F + F + x ≤ m := by
  have : (t + 1) * F = t * F + F := by rw [Nat.add_mul, one_mul]
  rw [this] at hm
  generalize t * F = a at hm ⊢
  norm_num at hc
  omega
theorem early_party (f : PreCommit G β) : Rate SmallH roundCost (earlyP (partyRole K) f) := by
  have hc : 2 ^ 16 ≤ roundCost := le_trans (by norm_num) roundCost_ge
  induction f with
  | done b => intro t H x hH; exact ⟨hH, by omega⟩
  | fail => intro t H x _; exact trivial
  | ask x => exact x.elim
  | send s k ih =>
    intro t H x hH
    rw [earlyP]
    refine (sc_get (c := 0) (I := SmallH)).then0 (fun H₁ H₂ _ h₂ => ?_) (up_rate roundCost x) H hH
    obtain ⟨m, hm⟩ : ∃ m, t * roundCost + roundCost + x = m + 32899 + 512 :=
      ⟨t * roundCost + roundCost + x - 33411, by have : 2 ^ 16 ≤ t * roundCost + roundCost := le_add_left hc; omega⟩
    rw [hm]
    refine send_party K _ _ _ _ _ (up_rate roundCost x) H₂ h₂ (fun m' H' h' => ⟨h', ?_⟩) (fun t' e y H' h' => ?_)
    · have : 2 ^ 16 ≤ t * roundCost + roundCost := le_add_left hc
      norm_num at this; omega
    · subst e
      obtain ⟨r, l⟩ := y
      simp only [partyRole, StateT.run_bind, StateT.run_pure, LawfulMonad.pure_bind]
      exact (ih r l t' H' x h').up (up_rate roundCost x) (budget_party t' x m roundCost hc hm)
end Refine.MoulinMajorityFull.Level
