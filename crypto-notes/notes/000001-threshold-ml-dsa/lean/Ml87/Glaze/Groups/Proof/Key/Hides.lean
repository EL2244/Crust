import Ml87.Glaze.Groups.Proof.Key.Apart
/-! # The hidden part given the known values -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian JointTest Real Classical Function
open Finset hiding image pi
open scoped ENNReal
variable {ρ : Row} {U : PieceSet ρ}

theorem exp_iota (n : ℕ) : exp (n * iota) = band ^ n := by rw [exp_nat_mul, show iota = log band from rfl, exp_log (zero_lt_one.trans_le one_le_band)]
theorem m_pos (ρ : Row) : 0 < ρ.m := Nat.succ_pos _
theorem steps_gt (c : ρ.Class) {w : ℚ} (hw : w ∈ [ρ.width.1, ρ.width.2]) (x : Copy ρ) : (4 : ℝ) < ρ.steps #x.set w := by
  exact_mod_cast (c.widths w hw).2.1 _ (mem_Icc.2 ⟨x.2.1.card_pos, x.2.2.1⟩)
theorem wd_mem (k : Place) : wd ρ k ∈ [ρ.width.1, ρ.width.2] := by cases k <;> simp [wd]
theorem var_gt (c : ρ.Class) (k : Place) (x : Inner U) : 4 < var U k x := steps_gt c (wd_mem k) x.1
theorem inner_nonempty (c : ρ.Class) : Nonempty (Inner U) :=
  (Fintype.card_pos_iff.1 ((card_out (U := U) c).symm ▸ Nat.succ_pos _ : 0 < Fintype.card (Outside U))).map (ownOf U)
theorem precision_pos (c : ρ.Class) {w : ℚ} (hw : w ∈ [ρ.width.1, ρ.width.2]) : 0 < ∑ x : Inner U, (1024 : ℝ) / (ρ.steps #x.1.set w - 4) :=
  have := inner_nonempty (U := U) c
  sum_pos (fun x _ => div_pos (by norm_num) (sub_pos.2 (steps_gt c hw x.1))) univ_nonempty
/-- The budget. -/
theorem pooled_mem (c : ρ.Class) {w : ℚ} (hw : w ∈ [ρ.width.1, ρ.width.2]) : (w : ℝ) ^ 2 ≤ pooled U w 4 ∧ pooled U w 4 ≤ pooled U w 0 := by
  have := inner_nonempty (U := U) c
  have p := precision_pos (U := U) c hw
  refine ⟨?_, inv_anti₀ (sum_pos (fun x _ => div_pos (by norm_num) (by linarith [steps_gt c hw x.1])) univ_nonempty) (sum_le_sum fun x _ => ?_)⟩
  · have b : ((ρ.spent w 4 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (c.widths w hw).2.2
    rw [pooled, ← one_div, le_div_iff₀ p, sum_inner ⟨c.sizes.1, c.sizes.2.1⟩ U fun z => (1024 : ℝ) / (ρ.steps z w - 4), mul_sum]
    refine le_of_eq_of_le ?_ b
    rw [Row.spent]; push_cast
    exact sum_congr rfl fun z _ => by rw [nsmul_eq_mul]; push_cast; ring
  · have := steps_gt c hw x.1
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
/-- The offsets and residues at one place, read from the known values. -/
def readAt (o : Deal ρ) (k : Place) : (Inner U → ℤ) × (Outside U → ℤ) := (fun x => cf (o.copy x.1) k, fun i => cf (o.copy (.own i) + o.noise i) k)
theorem readAt_patch (z : Place → Cell U) (o : Deal ρ) (k : Place) : readAt (patch z o).1 k = (z k).1 := by
  refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
  · simp only [readAt, patch, dif_pos x.2, cf_of]
  · simp only [readAt, patch, dif_pos (own_apart U i.2), dif_neg i.2, cf_add, cf_of]; exact add_sub_cancel ..

theorem hides : Hides := fun ρ c U => by
  have := inner_nonempty (U := U) c
  refine ⟨fun w hw => pooled_mem c hw, ?_⟩
  choose p hp near using fun k => one_hides (e := ownOf U) (V := var U k) (v := pooled U (wd ρ k) 0) (m_pos ρ) (card_out c) (fun x => by linarith [var_gt c k x])
    (by simp only [pooled, var, sub_zero])
  refine ⟨fun o k => p (.inl k) (readAt o (.inl k)), fun o k => p (.inr k) (readAt o (.inr k)), ext_mean fun F => ?_, fun o => ?_⟩
  · have e (o : Deal ρ) : indep₂ (fun k => p (.inl k) (readAt o (.inl k))) (fun k => p (.inr k) (readAt o (.inr k))) = _ := indep₂_eq fun k => p k (readAt o k)
    simp only [mean_map, mean_bind', mean_pure', e]
    rw [mean_shown c F, mean_shown c fun x => mean (pi fun k => p k (readAt x.1 k)) fun s => F (x.1, ofPlaces s), funext hp]
    simp only [pi_bind, pi_map, mean_bind, mean_map, readAt_patch]
    refine congrArg _ (funext fun z => ?_)
    exact (mean_comm ..).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun _ => rfl)))
  · have e : exp ((ρ.m - 1) * iota) = band ^ (ρ.m - 1) := by rw [← exp_iota, Nat.cast_pred (m_pos ρ)]
    have at' (k) : Near ((ρ.m - 1) * iota) (p k (readAt o k)) (gauss √(pooled U (wd ρ k) 0) (centre U (wd ρ k) fun x => cf (o.copy x) k)) := by
      rw [Near, e, centre]; exact near k (readAt o k)
    exact ⟨fun k => at' (.inl k), fun k => at' (.inr k)⟩

end Glaze.Game.Joined.Groups
