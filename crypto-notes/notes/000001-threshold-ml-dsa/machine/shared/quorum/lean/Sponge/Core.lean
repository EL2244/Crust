import Sponge.Prime
import Sponge.Weight
import Sponge.Bad
import Sponge.Graph
/-! The sponge is indifferentiable from three random oracles. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)
variable {next : Rule} {New : Test} {fit : XQ → Prop} {term : Nat → Nat → Rat}

theorem pr_split (d : Dist Bool) : d.Pr id + d.E (fun b => ind (!b)) = d.mass := by
  rw [Dist.Pr, ← E_add]
  exact E_congr _ fun b => by cases b <;> decide +kernel
theorem out_total {Q A α : Type} (S : Sys Q A) (h0 : S.init.mass = 1) (h1 : ∀ s q, (S.step s q).mass = 1) {D : Prog Q A α}
    (h : Total D) : (D.out S).mass = 1 := mass_bind (mass_bind h0 (total_mass h1 h)) fun _ => E_pure ..
theorem out_mass (T : List (St × St)) {D : Dis} (h : Total D) : (D.out (sysI next T)).mass = 1 :=
  out_total (sysI next T) (E_pure (Sim.start T, ([] : Table XQ Y)) fun _ => 1) (sysI_mass next T) h
theorem out_pr (T : List (St × St)) (D : Dis) : (D.out (sysI next T)).Pr id = (D.run (sysI next T).step (Sim.start T, [])).Pr (·.1) := by
  rw [Dist.Pr, out, E_map, E_bind]; exact E_pure ..
theorem join_num {r r1 r0 m j0 i0 i1 i t : Rat} (a : r ≤ r1) (b : r1 + r0 = m) (b' : m ≤ 1) (c : j0 ≤ r0) (d : i0 ≤ j0 + t)
    (e : i1 + i0 = 1) (f : i1 ≤ i) : r ≤ i + t := by grind
theorem real_le {T : List (St × St)} (hS : Sound next New fit T) (hB : Stops next New fit term) (hT : Start T) (D : Dis) (N : Nat)
    (h : ∀ π, (perms T).Supp π → Paid fit π D [] N) :
    real T D ≤ ideal next T D + term T.length N := by
  have a : real T D ≤ real T (prime fit D [] N) := by
    rw [real_under, real_under]; exact E_mono_supp fun π hπ => prime_real π D [] N (h π hπ)
  have b := pr_split ((prime fit D [] N).out (sysR T))
  have b' := ((prime fit D [] N).out (sysR T)).mass_le_one
  have c : ((prime fit D [] N).out (sysJ next New T)).E (fun b => ind (!b)) ≤ ((prime fit D [] N).out (sysR T)).E fun b => ind (!b) := by
    rw [E_out MM.nodup_univ MM.mem_univ, E_out MM.nodup_univ MM.mem_univ]
    exact treeE_le _ (beh_le hS) (fun _ => ind_nonneg _) _ [] (prime_leaves D [] N (covered_nil N) [] nofun)
  have d := hB T _ N hT (prime_budget D [] N (covered_nil N)) (prime_reach D [] N (Nat.le_refl N) (covered_nil N)) _ (test_ind fun b => !b)
  have e := pr_split ((prime fit D [] N).out (sysI next T))
  rw [out_mass T (prime_total D [] N)] at e
  have f : ((prime fit D [] N).out (sysI next T)).Pr id ≤ ideal next T D := by
    rw [ideal_eq, out_pr, out_pr]; exact prime_le ..
  rw [real_eq T (prime fit D [] N)] at a
  exact join_num a b b' c d e f
/-- **The sponge over a random permutation against three random oracles and the simulator.** -/
theorem indiff_of (hS : ∀ T, Start T → Sound next New fit T) (hB : Stops next New fit term) : Indifferentiable next fit term :=
  ⟨fun T D N hT h => real_le (hS T hT) hB hT D N h, step_budget next⟩
theorem indifferentiable : Indifferentiable Sim.long Octal termLong := indiff_of (fun _ => sound_long) stops_long

/-- The laws of the permutation are not empty. -/
theorem start_mass {T : List (St × St)} (h : Start T) : (perms T).mass = 1 := by
  rcases h with rfl | rfl <;> exact perms_mass (by simp [pinned]) (by simp [pinned])

end Threshold.Sponge
