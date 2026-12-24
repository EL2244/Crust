import LowerBounds.Copies.Refusing.Main
import LowerBounds.Copies.Witness.Counter
import LowerBounds.Copies.Witness.Filtered
/-! # The premises for a wide key can be met, and the count for a narrow key does not serve -/
namespace LowerBounds.Copies.Refusing.Witness
open Common LowerBounds.Leak Finset
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ))

theorem short (X : ℕ) (ν : PMF Poly) (hs : size s ≤ 1024) (hd : ∀ y ∈ d.support, size y ≤ 6000) :
    (Counter.key X s d ν).Short (6000 ^ 2) 1024 48000 := by
  have h1 : ∀ t st m, ∀ r ∈ ((Counter.key X s d ν).code.act t st m).support, ∀ y ∈ r.2.2, size y ≤ 6000 := by
    intro t st m r hr y hy
    simp only [Counter.key] at hr
    split_ifs at hr
    · obtain ⟨y', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact Option.some.inj hy ▸ hd y' h
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hy; simp at hy
  refine ⟨fun _ => hs, fun t st m r hr y hy => (h1 t st m r hr y hy).trans (by norm_num), fun t st m k => ?_⟩
  rw [prob_eq, ← mean_mul]
  refine mean_mono fun r hr => ?_
  rcases r with ⟨st', o, _ | y⟩
  · simp
  · simp only [Option.elim, ind, Set.mem_ofPred_eq, Option.isSome_some, if_true, mul_one]
    have h2 : (y k).natAbs ≤ 6000 := (le_sup (f := fun i => (y i).natAbs) (mem_univ k)).trans (h1 t st m _ hr y rfl)
    have h3 : |(y k : ℝ)| ≤ 6000 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2)

/-- **Witness.** Nine processes with counters, a block of size at most 1,024, uniform challenges and the test on the places
modulo 4, which refuses some challenge, meet all premises together. The lone counts under this test are not bounded here. -/
theorem counters (X n : ℕ) (hs : size s ≤ 1024) (hd : ∀ y ∈ d.support, size y ≤ 6000) :
    (∃ c ∈ Ball 49, c ∉ FilteredWitness.mixed) ∧
    ∃ h, ∀ A, 15 / 16 ≤ ((Counter.key X s d Witness.uniform).recode FilteredWitness.mixed h).win Counter.apart A n
        (average 49) (2 ^ 28) + ∑ i, (((Counter.key X s d Witness.uniform).recode FilteredWitness.mixed h).lone
          Counter.apart A false n i).toOuterMeasure {x | x < 29826162} := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := FilteredWitness.mixed_meets Witness.ball_nonempty
  exact ⟨h3, h5, fun A => wide _ _ _ _ _ _ _ n _ _ h5 _ A false (fun _ => 29826162) (short s d X _ hs hd) h1 h2 h4 (by simp)⟩

/-- **Witness.** With a test that refuses nothing, counters at a ninth of `2^28` reach their counts for certain, and the block
falls with chance at least 15/16. -/
theorem falls (hs : size s ≤ 1024) (hd : ∀ y ∈ d.support, size y ≤ 6000) :
    ∃ h, 15 / 16 ≤ ((Counter.key 29826162 s d Witness.uniform).recode Set.univ h).win Counter.apart (fun _ _ _ => true)
      (9 * 29826162) (average 49) (2 ^ 28) := by
  obtain ⟨c, hc⟩ := Witness.uniform.support_nonempty
  have h : ∃ c ∈ (Set.univ : Set Poly), c ∈ (Counter.key 29826162 s d Witness.uniform).chal.support := ⟨c, trivial, hc⟩
  have same : ∀ t, ((Counter.key 29826162 s d Witness.uniform).recode Set.univ h).net t =
      (Counter.key 29826162 s d Witness.uniform).net t := fun t => by
    rw [(recoding _ _ _ _ _ _ _ _ _ h).1]
    simp only [Capped.refusing, Capped.net, Set.mem_univ, if_true]
    congr 1
  have lone : ∀ i, ((Counter.key 29826162 s d Witness.uniform).recode Set.univ h).lone Counter.apart (fun _ _ _ => true)
      false (9 * 29826162) i = (Counter.key 29826162 s d Witness.uniform).lone Counter.apart (fun _ _ _ => true)
      false (9 * 29826162) i := fun i => by
    simp only [Capped.lone, Capped.play, same]; rfl
  refine ⟨h, ?_⟩
  simpa only [lone, Counter.lone_sure, sum_const_zero, add_zero] using wide _ _ _ _ _ _ _ (9 * 29826162) _ _ h
    Counter.apart (fun _ _ _ => true) false (fun _ => 29826162) (short s d _ _ hs hd) (even_uniform Witness.ball_nonempty)
    (fun _ _ _ _ _ _ => trivial) (by rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]; norm_num) (by simp)

/-- **Control.** At the size 1,024 the bound under such a test says nothing after `2^26` responses. -/
theorem narrow_count_void : 1 ≤ boundAt (100 / 99) 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000 := by
  have h1 : Real.exp 3 ≤ 3072 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have h2 : 1 / 3072 ≤ Real.exp (-3) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 3) h1
  unfold boundAt bound
  refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 ?_)) (by norm_num))
  norm_num

end LowerBounds.Copies.Refusing.Witness
