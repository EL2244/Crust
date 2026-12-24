import LowerBounds.Copies.Proof.Weighted
import LowerBounds.Copies.Witness.Counter
/-! # Witnesses for the weighted bound

The unweighted class is the case of weight 1. A key with local counters whose hidden nonces are twice as wide weighs a
quarter in each response, and falls when each of nine processes gives four times as many responses. -/
noncomputable section
namespace LowerBounds.Copies.Weights
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball

theorem of_short {Ω K ι St In Out : Type} {ℓ τ η B : ℕ} {v : ℝ≥0} (S : Capped Ω K ι St In Out ℓ) (h : S.Short v η B)
    (hτ : 0 < τ) (hv : 0 < v) (hf : Fair S.chal) (hb : ∀ c ∈ S.chal.support, c ∈ Ball τ) :
    S.Weighted (fun _ => 1) τ v η B := by
  refine ⟨⟨hτ, hv⟩, ⟨hf, hb⟩, h.key, fun _ => le_rfl, fun t st m r hr y hy => ?_, fun t st m k a => ?_⟩
  · rw [one_mul]; exact_mod_cast h.nonce t st m r hr y hy
  · by_cases ha : 1 = a
    · subst ha; simpa using h.square t st m k
    · simp [ha, Common.mean]

theorem answersIn_true {Ω K ι St In Out : Type} {ℓ : ℕ} (S : Capped Ω K ι St In Out ℓ) (i : ι) (h : List (Seen Out ℓ)) :
    S.answersIn (fun _ => True) i h = S.answers i h := by
  unfold Capped.answersIn Capped.answers
  congr 2; funext t o; simp

variable (X : ℕ) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ))

theorem quarter (hs : size s ≤ 68) (hd : Draws d (12000 ^ 2) 96000) :
    (Counter.key X s d Witness.uniform).Weighted (fun _ => 1 / 4) 49 (6000 ^ 2) 68 48000 := by
  refine ⟨by norm_num, ⟨Witness.uniform_fair, Witness.uniform_ball⟩, fun _ => hs,
    fun _ => by rw [← NNReal.coe_le_coe]; norm_num, fun t st m r hr y hy => ?_, fun t st m k a => ?_⟩
  · have : size y ≤ 96000 := by
      simp only [Counter.key] at hr
      split_ifs at hr
      · obtain ⟨y', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact Option.some.inj hy ▸ hd.size y' h
      · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hy; simp at hy
    have : (size y : ℝ) ≤ 96000 := by exact_mod_cast this
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  · by_cases hc : m = true ∧ st < X
    · simp only [Counter.key, if_pos hc]
      exact hd.weighed (by rw [← NNReal.coe_le_coe]; norm_num) _ k a
    · simp [Counter.key, if_neg hc, Copies.mean_pure]

theorem lone_quarter (ν : PMF Poly) (i : Fin 9) :
    ((Counter.key X s d ν).loneSeen Counter.apart (fun _ _ _ => true) false (9 * X) i).toOuterMeasure
      {h | (Counter.key X s d ν).spent (fun _ => 1 / 4) i h < X * (1 / 4)} = 0 := by
  have h3 := Counter.lone_sure X s d ν i
  rw [Capped.lone, PMF.toOuterMeasure_map_apply] at h3
  rw [Capped.loneSeen, PMF.toOuterMeasure_map_apply]
  refine le_zero_iff.1 (le_trans (MeasureTheory.measure_mono fun z hz => ?_) h3.le)
  have h4 := ((Counter.key X s d ν).answersIn_le (fun _ => 1 / 4) (P := fun _ => True) (fun _ _ => le_rfl) i z.2).trans_lt hz
  rw [answersIn_true] at h4
  exact_mod_cast lt_of_mul_lt_mul_right h4 zero_le

/-- With nonces of root mean square 12,000 and a cap of four ninths of `2^26` for each process, the key falls with chance 15/16. -/
theorem falls (hs : size s ≤ 68) (hd : Draws d (12000 ^ 2) 96000) :
    1 ≤ (Counter.key 29826164 s d Witness.uniform).winWeighted (fun _ => 1 / 4) Counter.apart (fun _ _ _ => true)
      (9 * 29826164) 49 + .ofReal (1 / 16) := by
  have h1 := weightedSure _ _ _ _ _ _ _ 6 49 (2 ^ 26) (9 * 29826164) _ _ _ _ _ Counter.apart (fun _ _ _ => true) false
    (fun _ => (29826164 : ℕ) * (1 / 4)) (quarter 29826164 s d hs hd) (by norm_num)
    (by rw [← NNReal.coe_le_coe]; norm_num)
  simp only [lone_quarter, sum_const_zero, add_zero] at h1
  exact h1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal bound_17_25) _)
end LowerBounds.Copies.Weights
