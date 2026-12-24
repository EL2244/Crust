import Sponge.Prime
import Sponge.Weight
/-! Indifferentiability from two random oracles, for a sound rule. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under)

theorem pr_split (d : Dist Bool) : d.Pr id + d.E (fun b => ind (!b)) = d.mass := by
  rw [Dist.Pr, ← E_add]
  exact E_congr _ fun b => by cases b <;> decide +kernel
theorem out_total {Q A α : Type} (S : Sys Q A) (h0 : S.init.mass = 1) (h1 : ∀ s q, (S.step s q).mass = 1) {D : Prog Q A α}
    (h : Total D) : (D.out S).mass = 1 := mass_bind (mass_bind h0 (total_mass h1 h)) fun _ => E_pure ..
theorem join_num {r r1 r0 m j0 i0 i1 i t : Rat} (a : r ≤ r1) (b : r1 + r0 = m) (b' : m ≤ 1) (c : j0 ≤ r0) (d : i0 ≤ j0 + t)
    (e : i1 + i0 = 1) (f : i1 ≤ i) : r ≤ i + t := by grind

variable {next : Rule} {New : Test} {fit : XQ → Prop} {term : Nat → Rat}

theorem out_mass {D : Dis} (h : Total D) : (D.out (sysI next)).mass = 1 :=
  out_total (sysI next) (E_pure (Sim.start, ([] : Table XQ Y)) fun _ => 1) (sysI_mass next) h
theorem out_pr (D : Dis) : (D.out (sysI next)).Pr id = (D.run (sysI next).step (Sim.start, [])).Pr (·.1) := by
  rw [Dist.Pr, out, E_map, E_bind]; exact E_pure ..
theorem real_le (hS : Sound next New fit) (hB : Stops next New fit term) (D : Dis) (N : Nat)
    (h : ∀ π, Paid fit π D [] N) :
    real D ≤ ideal next D + term N := by
  have a : real D ≤ real (prime fit D [] N) := by
    rw [real_under, real_under]; exact E_mono _ fun π => prime_real π D [] N (h π)
  have b := pr_split ((prime fit D [] N).out sysR)
  have b' := ((prime fit D [] N).out sysR).mass_le_one
  have c : ((prime fit D [] N).out (sysJ next New)).E (fun b => ind (!b)) ≤ ((prime fit D [] N).out sysR).E fun b => ind (!b) := by
    rw [E_out FinSum.nodup_univ FinSum.mem_univ, E_out FinSum.nodup_univ FinSum.mem_univ]
    exact treeE_le _ (beh_le hS) (fun _ => ind_nonneg _) _ [] (prime_leaves D [] N (.nil N) [] nofun)
  have d := hB _ N (prime_budget D [] N (.nil N)) (prime_reach D [] N (Nat.le_refl N) (.nil N)) _ (test_ind fun b => !b)
  have e := pr_split ((prime fit D [] N).out (sysI next))
  rw [out_mass (prime_total D [] N)] at e
  have f : ((prime fit D [] N).out (sysI next)).Pr id ≤ ideal next D := by
    rw [ideal_eq, out_pr, out_pr]; exact prime_le ..
  rw [real_eq (prime fit D [] N)] at a
  exact join_num a b b' c d e f
/-- **The sponge over a random permutation against two random oracles and the simulator.** -/
theorem indiff_of (hS : Sound next New fit) (hB : Stops next New fit term) : Indifferentiable next fit term :=
  ⟨real_le hS hB, step_budget next⟩
end MlDsa.Sponge
