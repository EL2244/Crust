import Sponge.Tree
import Sponge.FiveMid
/-! Histories. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

variable {Q A Q' A' α σ τ : Type}
theorem post_real (T : List (St × St)) (h : His) (g : (St → St) → Rat) :
    (post (sysR T) h).E g = (perms T).E fun π => if ∀ e ∈ h, world π e.1 = e.2 then g π else 0 := by
  induction h generalizing g with
  | nil => exact E_congr _ fun π => (if_pos nofun).symm
  | cons e h ih =>
    obtain ⟨q, a⟩ := e
    refine (E_post_cons (sysR T) q a h g).trans ((ih _).trans (E_congr _ fun π => ?_))
    have e : ∀ f : (Y ⊕ St) × (St → St) → Rat, ((sysR T).step π q).E f = f (world π q, π) := fun f => E_pure ..
    refine (congrArg (fun z => if ∀ e ∈ h, world π e.1 = e.2 then z else 0) (e _)).trans ?_
    by_cases a1 : ∀ e ∈ h, world π e.1 = e.2 <;> by_cases a2 : world π q = a <;> simp only [List.forall_mem_cons, a1, a2] <;> simp
theorem beh_real (T : List (St × St)) (h : His) :
    beh (sysR T) h = (perms T).Pr fun π => decide (∀ e ∈ h, world π e.1 = e.2) := by
  refine (post_real T h fun _ => 1).trans (E_congr _ fun π => ?_)
  dsimp only
  split
  · rename_i a; rw [decide_eq_true a]; rfl
  · rename_i a; rw [decide_eq_false a]; rfl
theorem real_under (T : List (St × St)) (D : Dis) : real T D = (perms T).E fun π => (under (world π) D).Pr id :=
  E_congr _ fun π => (Orc.E_under ..).symm
theorem run_real (T : List (St × St)) (π : St → St) (D : Prog (XQ ⊕ PQ) (Y ⊕ St) α) (g : α → Rat) :
    (D.run (sysR T).step π).E (fun r => g r.1) = (under (world π) D).E g := by
  induction D with
  | ret a => simp [run, Orc.under_ret]
  | ask q k ih => rw [Orc.under_ask, ← ih]; exact (E_bind ..).trans (E_pure ..)
  | coin d k ih => rw [Orc.under_coin]; exact (E_bind ..).trans (E_congr _ ih)
theorem real_eq (T : List (St × St)) (D : Dis) : real T D = (D.out (sysR T)).Pr id := by
  rw [real_under, Dist.Pr, out, E_map, E_bind]
  exact E_congr _ fun π => (run_real T π D _).symm
theorem ideal_eq (next : Rule) (T : List (St × St)) (D : Dis) : ideal next T D = (D.out (sysI next T)).Pr id := by
  rw [Dist.Pr, out, E_map, E_bind]
  exact (E_run_via (both next) (lazy (MM.univ Y)) D (.start T) [] fun r => ind r.1).trans (E_pure ..).symm
theorem step_total (next : Rule) (s : Sim) (p : PQ) : Total (s.step5 next p) := by
  have u : (unifT St).mass = 1 := mass_unif (univ_ne zero)
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step5] <;> split
  · trivial
  · exact ⟨u, fun _ => trivial⟩
  · trivial
  · refine ⟨u, fun _ => ?_⟩
    split
    · trivial
    · refine Total.bind ?_ fun _ => trivial
      cases parse _ with
      | none => trivial
      | some q => exact (total_asks _ _).bind fun _ => trivial
theorem sysI_mass (next : Rule) (T : List (St × St)) (s q) : ((sysI next T).step s q).mass = 1 := by
  have : Total (both next s.1 q) := by
    cases q with
    | inl p => exact fun _ => trivial
    | inr p => exact (step_total next _ p).bind fun _ => trivial
  exact mass_bind (total_mass lazy_mass this s.2) fun _ => by simp [Dist.mass]
end Threshold.Sponge.Five
