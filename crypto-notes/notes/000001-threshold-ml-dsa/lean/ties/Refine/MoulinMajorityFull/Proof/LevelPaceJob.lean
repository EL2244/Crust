import Refine.MoulinMajorityFull.Proof.LevelPaceFlow
import MoulinMajority.Proof.TopCallsFlow
open Refine.MoulinMajorityFull.Coordinator MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {β : Type}

theorem early_rate (F : ℕ) (hc : 2 ^ 16 + 4 ≤ F) (f : PreCommit G β) : Rate Small F (earlyP role f) := by
  induction f with
  | done b => intro t D x hD; exact ⟨hD, by omega⟩
  | fail => intro t D x _; exact trivial
  | ask x => exact x.elim
  | send s k ih =>
    intro t D x hD
    rw [earlyP]
    simp only [runState_send, runState_after]
    refine (sc_get (c := 0) (I := Small)).then (n := t * F + F + x) (fun D₁ D₂ _ h₂ => ?_)
      (up_rate F x) D hD
    obtain ⟨m, hm⟩ : ∃ m, t * F + F + x = m + 4 := ⟨t * F + F + x - 4, by omega⟩
    rw [hm]
    refine send_runState _ _ (up_rate F x) D₂ h₂ fun t' e y D₃ h₃ => ?_
    subst e
    cases y with
    | last m' => exact ⟨h₃, by have := budget_step t' x m F 0 (by omega) hm; omega⟩
    | done b =>
      obtain ⟨r, l⟩ := b
      exact ((sc_after (G := G) s.lists s.spread).then (n := t' * F + F + x)
        (fun _ D₄ _ h₄ => ih r l t' D₄ x h₄) (up_rate F x) D₃ h₃).up (up_rate F x)
        (budget_step t' x m F (2 ^ 16) hc hm)
theorem sc_serve (x : Ask) : SC Small (Coordinator.serve (G := G) x) x.cost := by
  cases x with
  | matrix rho => exact sc_up (cost_ora _)
  | weights rid ω => exact sc_up (cost_ora _)
  | spend key A m =>
    refine sc_up ?_
    show Cost (digest (fun y => query (.ora (.h y))) (key.pk A) m) 2
    unfold digest
    exact (cost_ora _).next (c' := 1) (fun _ => (cost_ora _).next (c' := 0) (fun _ => cost_pure trivial) le_rfl) le_rfl
  | offsets r A mu wt =>
    simp only [Coordinator.serve]
    refine (sc_up (c := 32 * 32) (Q := fun _ => True) ?_).next (c' := 0) (fun y => ?_) (by simp [Ask.cost])
    · refine (cost_each (m := 32) (c := 32) fun τ => ?_).map _
      cases wt τ with
      | none => exact cost_pure trivial
      | some w =>
        show Cost (pickOffset r (fun y => query (.ora (.h y))) A mu w) 32
        unfold pickOffset
        exact (cost_each (m := 16) (c := 1) fun _ => (cost_ora _).map _).next (c' := 16)
          (fun _ => (cost_each (m := 16) (c := 1) fun _ => (cost_ora _).map _).next (c' := 0) (fun _ => cost_pure trivial) le_rfl)
          (by norm_num)
    · exact SC.next (c := 0) (c' := 0) (e := 0) (sc_modify fun D h => h) (fun _ => sc_pure (Q := fun _ => True) trivial)
  | store key share => exact sc_pure (Q := fun _ => True) trivial
  | report key => exact sc_pure (Q := fun _ => True) trivial
irreducible_def lateCost : ℕ := roundCost + 1024
theorem late_rate (f : PostCommit G β) : ∀ o, Fine f o (fun _ _ => True) → ∀ t (D : RunState G) x, Small D →
    PS t (t * lateCost + lateCost + o + x) ((lateP role 0 Coordinator.serve f).run D) fun r t' n' => Small r.2 ∧ t' * lateCost + x ≤ n' := by
  induction f with
  | done b => intro o _ t D x hD; exact ⟨hD, by omega⟩
  | fail => intro o _ t D x _; exact trivial
  | ask z k ih =>
    intro o hf t D x hD
    rw [lateP]
    have h1 := hf.1
    rw [show t * lateCost + lateCost + o + x = (t * lateCost + lateCost + (o - z.cost) + x) + z.cost by omega]
    exact (sc_serve z).then (fun y D₁ _ h₁ => ih y (o - z.cost) (hf.2 y) t D₁ x h₁) (up_rate lateCost x) D hD
  | send s k ih =>
    intro o hf t D x hD
    have hc : 2 ^ 16 + 1024 + 4 ≤ lateCost := by have := roundCost_ge; rw [lateCost_def]; omega
    rw [lateP]
    simp only [runState_send, runState_after]
    obtain ⟨m, hm⟩ : ∃ m, t * lateCost + lateCost + o + x = m + 4 := ⟨t * lateCost + lateCost + o + x - 4, by omega⟩
    rw [hm]
    refine send_runState _ _ (up_rate lateCost x) D hD fun t' e y D₃ h₃ => ?_
    subst e
    cases y with
    | last m' => exact ⟨h₃, by have := budget_step t' (o + x) m lateCost 0 (by omega) (by rw [← hm]; ring); omega⟩
    | done b =>
      obtain ⟨r, l⟩ := b
      refine ((sc_after (G := G) s.lists s.spread).then (n := t' * lateCost + lateCost + 1024 + x)
        (fun _ D₄ _ h₄ => ih r l 1024 (hf r l) t' D₄ x h₄) (up_rate lateCost x) D₃ h₃).up (up_rate lateCost x) ?_
      have := budget_step t' (o + x) m lateCost (2 ^ 16 + 1024) hc (by rw [← hm]; ring)
      omega
end Refine.MoulinMajorityFull.Level
