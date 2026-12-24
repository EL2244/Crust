import MoulinHelped.Witness.Controls.RunShowDraw
open Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem walk_arc_hit (a c y g : Fp) (ha : a ≠ 0) :
    avg (unif PairStreams) (fun e => if y + (a * (e .online ⟨0, by norm_num⟩).1 + c) = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  refine (avg_at inferInstance inferInstance _ _ Use.online
    (fun f : Fin (2 ^ 21) → Twin => if y + (a * (f ⟨0, by norm_num⟩).1 + c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
  refine (avg_at inferInstance inferInstance _ _ (⟨0, by norm_num⟩ : Fin (2 ^ 21))
    (fun t : Twin => if y + (a * t.1 + c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
  refine (Up.Alg.avg_unif_onto (AddMonoidHom.fst Fp _ : Twin →+ Fp) Prod.fst_surjective
    (fun u : Fp => if y + (a * u + c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
  have h (b : Fp) : (y + (a * b + c) = g) ↔ (a * b + (y + c) = g) := by constructor <;> intro h <;> linear_combination h
  simp only [h]; exact guess_once a (y + c) g ha

theorem walk_entry_hit (j : Party G3) (a c y g : Fp) (ha : a ≠ 0) :
    avg (unif (Party G3 → PairStreams)) (fun b => if y + (a * (b j .online ⟨0, by norm_num⟩).1 + c) = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ :=
  (avg_at inferInstance inferInstance _ _ j
    (fun e : PairStreams => if y + (a * (e .online ⟨0, by norm_num⟩).1 + c) = g then (1 : ℝ≥0∞) else 0)).trans (walk_arc_hit a c y g ha)

theorem walk_pad_eq0 (π : Table G3) : (padOver s0 univ (fun j => (π s0 j, π j s0)) .online 0).1 =
    (π s0 s1' .online ⟨0, by norm_num⟩).1 + (π s0 s2 .online ⟨0, by norm_num⟩).1 := by
  have hs : (univ : Finset (Party G3)).erase s0 = {s1', s2} := by decide
  simp only [padOver, if_pos (mem_univ _), hs]
  rw [Finset.sum_pair (by decide)]
  simp only [show s0 < s1' from by decide, show s0 < s2 from by decide, if_true]
  simp only [Pi.add_apply, Prod.fst_add, nth_zero']

theorem walk_pad_eq2 (π : Table G3) : (padOver s2 univ (fun j => (π s2 j, π j s2)) .online 0).1 =
    -(π s0 s2 .online ⟨0, by norm_num⟩).1 - (π s1' s2 .online ⟨0, by norm_num⟩).1 := by
  have hs : (univ : Finset (Party G3)).erase s2 = {s0, s1'} := by decide
  simp only [padOver, if_pos (mem_univ _), hs]
  rw [Finset.sum_pair (by decide)]
  simp only [show ¬ (s2 < s0) from by decide, show ¬ (s2 < s1') from by decide, if_false]
  simp only [Pi.add_apply, Pi.neg_apply, Prod.fst_add, Prod.fst_neg, nth_zero']
  ring

theorem walk_pad_hit0 (y g : Fp) : avg (unif (Table G3))
    (fun π => if y + (padOver s0 univ (fun j => (π s0 j, π j s0)) .online 0).1 = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [walk_pad_eq0]
  rw [Find.unif_inst _ Pi.instFintype inferInstance inferInstance, ← Tool.Hyb.avg_update s0]
  simp only [Function.update_self, Tool.Hyb.avg_const]
  rw [Find.unif_inst _ Pi.instFintype inferInstance inferInstance, ← Tool.Hyb.avg_update s1']
  simp only [Function.update_self, Function.update_of_ne (show s2 ≠ s1' by decide)]
  rw [avg_swap']
  refine (congrArg _ (funext fun b => ?_)).trans (Tool.Hyb.avg_const _ _)
  refine (congrArg _ (funext fun e => ?_)).trans (walk_arc_hit 1 (b s2 .online ⟨0, by norm_num⟩).1 y g one_ne_zero)
  exact if_congr (by constructor <;> intro h <;> linear_combination h) rfl rfl

theorem walk_pad_hit2 (y g : Fp) : avg (unif (Table G3))
    (fun π => if y + (padOver s2 univ (fun j => (π s2 j, π j s2)) .online 0).1 = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [walk_pad_eq2]
  rw [Find.unif_inst _ Pi.instFintype inferInstance inferInstance, ← Tool.Hyb.avg_update s0]
  simp only [Function.update_self, Function.update_of_ne (show s1' ≠ s0 by decide)]
  rw [avg_swap']
  refine (congrArg _ (funext fun x => ?_)).trans (Tool.Hyb.avg_const _ _)
  refine (congrArg _ (funext fun b => ?_)).trans
    (walk_entry_hit s2 (-1) (-(x s1' s2 .online ⟨0, by norm_num⟩).1) y g (neg_ne_zero.2 one_ne_zero))
  exact if_congr (by constructor <;> intro h <;> linear_combination h) rfl rfl

theorem walk_pad_hit (j : Party G3) (y g : Fp) : avg (unif (Table G3))
    (fun π => if y + (padOver j univ (fun i => (π j i, π i j)) .online 0).1 = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have : j = s0 ∨ j = s1' ∨ j = s2 := by fin_cases j <;> simp [s0, s1', s2]
  rcases this with rfl | rfl | rfl
  · exact walk_pad_hit0 y g
  · exact pad_hit y g
  · exact walk_pad_hit2 y g
end MoulinHelped.Ablation.Game
