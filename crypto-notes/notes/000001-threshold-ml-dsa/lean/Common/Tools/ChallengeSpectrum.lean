import Common.Tools.ChallengeUniform
import Common.Tools.ChallengeRoots
import Common.Tools.ChallengeTie
import Common.Tools.ChallengePsd

/-! # The chance that N challenges pass a bound at some root of X^256 + 1

The sum of `|c_i(ζ)|²` passes `B` with chance at most `128 exp(-x B)/(1 - 49 x)^N`, by the moment bound and a union over the
128 roots with positive imaginary part. A stream of 256 bytes falls short with chance below `2^-256`. -/

open Finset
open scoped ENNReal ComplexConjugate

namespace Common.Challenge

/-- The check that a stream of 256 uniform bytes falls short with chance below 2^-256, in integers. -/
def short248 : Bool := decide ((dp (List.range' 207 49) 248).headD 0 * 2 ^ 256 ≤ 256 ^ 248)

theorem short248_true : short248 = true := by decide +kernel

theorem failCount_248 : failCount 248 (List.range' 207 49) * 2 ^ 256 ≤ 256 ^ 248 := by
  have h : (dp (List.range' 207 49) 248).headD 0 * 2 ^ 256 ≤ 256 ^ 248 := of_decide_eq_true short248_true
  exact (congrArg (· * 2 ^ 256) (failCount_eq_dp 248 (List.range' 207 49))).trans_le h

theorem fail_card : (streamCount (8 + 248) (fun s => sampleInBall s = none) : ℝ) * 2 ^ 256 ≤ 256 ^ 256 := by
  rw [count_fail 248]
  have := failCount_248
  have h2 : (256 ^ 8 * failCount 248 (List.range' 207 49) * 2 ^ 256 : ℕ) ≤ 256 ^ 256 := by
    calc 256 ^ 8 * failCount 248 (List.range' 207 49) * 2 ^ 256
        = 256 ^ 8 * (failCount 248 (List.range' 207 49) * 2 ^ 256) := by ring
      _ ≤ 256 ^ 8 * 256 ^ 248 := Nat.mul_le_mul_left _ this
      _ = 256 ^ 256 := by rw [← pow_add]
  exact_mod_cast h2

/-- The moment bound for SampleInBall on 256 uniform bytes, counting streams that suffice. -/
theorem mgf_card {ζ : ℂ} (hζ : ζ ^ 256 = -1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 49) :
    ∑ o : Out, (sampleInBall (List.ofFn o)).elim 0 (fun c => Real.exp (x * spec c ζ)) ≤ 256 ^ 256 / (1 - 49 * x) := by
  have h := moment_stream 248 hζ hx0 hx
  have hs : (streamCount (8 + 248) (fun s => sampleInBall s ≠ none) : ℝ) ≤ 256 ^ 256 := by
    have : streamCount (8 + 248) (fun s => sampleInBall s ≠ none) ≤ Fintype.card (Fin (8 + 248) → Byte) :=
      card_le_univ _
    simp only [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : 0 < 1 - 49 * x := by linarith
  calc _ ≤ _ := h
    _ ≤ 256 ^ 256 * (1 / (1 - 49 * x)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem card_out : (Fintype.card Out : ℝ) = 256 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num

end Common.Challenge

namespace Common
open Finset Challenge
open scoped ENNReal ComplexConjugate Classical

theorem mean_unif_ind {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    mean (unif α) (fun a => ind (E a)) = (#{a | E a} : ℝ≥0∞) / Fintype.card α := by
  classical
  simp only [mean, unif, PMF.uniformOfFintype_apply, tsum_fintype, ind]
  rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The mean of an event under a uniform distribution, as the count of its points over the size of the type, in reals. -/
theorem mean_unif_ind_real {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    mean (unif α) (fun a => ind (E a)) = ENNReal.ofReal ((∑ a, if E a then (1 : ℝ) else 0) / Fintype.card α) := by
  rw [mean_unif_ind, Finset.sum_boole]
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem spectrum : Spectrum := by
  intro N B x hB hx0 hx
  set K : ℝ := (Fintype.card Out : ℝ) with hK
  have hK' : K = 256 ^ 256 := card_out
  have hKpos : 0 < K := by rw [hK']; positivity
  have hx' : x < 1 / 49 := by linarith
  have h49 : 0 < 1 - 49 * x := by linarith
  let ok (a : Out) : Prop := Challenge.sampleInBall (List.ofFn a) ≠ none
  let g (ζ : ℂ) (a : Out) : ℝ := (Challenge.sampleInBall (List.ofFn a)).elim 0 (fun c => Real.exp (x * spec c ζ))
  have hg0 : ∀ ζ a, 0 ≤ g ζ a := by
    intro ζ a; simp only [g]; cases Challenge.sampleInBall (List.ofFn a) <;> simp [Real.exp_nonneg]
  have hg_ok : ∀ ζ a, ok a → g ζ a = Real.exp (x * spec (Common.sampleInBall a) ζ) := by
    intro ζ a ha
    simp only [ok, ne_eq, Option.ne_none_iff_exists'] at ha
    obtain ⟨c, hc⟩ := ha
    simp only [g, hc, Option.elim_some, tie hc]
  -- each point of the bad set is counted by a failing stream or by an upper root
  have hpt : ∀ o : Fin N → Out, (if ¬ (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef then (1 : ℝ) else 0) ≤
      (∑ i, if ¬ ok (o i) then (1 : ℝ) else 0) +
      ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) := by
    intro o
    have hA : 0 ≤ ∑ i, if ¬ ok (o i) then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hB' : 0 ≤ ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) :=
      sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hg0 _ _)
    by_cases ho : (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef
    · rw [if_neg (not_not.mpr ho)]; exact add_nonneg hA hB'
    rw [if_pos ho]
    · by_cases hall : ∀ i, ok (o i)
      · have : ¬ ∀ ζ : ℂ, ζ ^ 256 = -1 → ∑ i, spec (Common.sampleInBall (o i)) ζ ≤ B :=
          fun h => ho (psd_of_spec o B h)
        push Not at this
        obtain ⟨ζ, hζ, hlt⟩ := this
        have hterm : ∀ ζ', ζ' ^ 256 = -1 → B < ∑ i, spec (Common.sampleInBall (o i)) ζ' →
            1 ≤ Real.exp (-(x * B)) * ∏ i, g ζ' (o i) := by
          intro ζ' _ hl
          rw [prod_congr rfl fun i _ => hg_ok ζ' (o i) (hall i), ← Real.exp_sum, ← Real.exp_add]
          apply Real.one_le_exp
          rw [← mul_sum]; nlinarith
        rcases Roots.root_cover hζ with hu | hu
        · have := hterm ζ hζ hlt
          calc (1 : ℝ) ≤ Real.exp (-(x * B)) * ∏ i, g ζ (o i) := this
            _ ≤ ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) :=
              single_le_sum (f := fun ζ => Real.exp (-(x * B)) * ∏ i, g ζ (o i))
                (fun _ _ => mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hg0 _ _)) hu
            _ ≤ _ := le_add_of_nonneg_left hA
        · have := hterm (conj ζ) (Roots.conj_root hζ) (by simpa [Roots.spec_conj] using hlt)
          calc (1 : ℝ) ≤ Real.exp (-(x * B)) * ∏ i, g (conj ζ) (o i) := this
            _ ≤ ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) :=
              single_le_sum (f := fun ζ => Real.exp (-(x * B)) * ∏ i, g ζ (o i))
                (fun _ _ => mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hg0 _ _)) hu
            _ ≤ _ := le_add_of_nonneg_left hA
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have : (1 : ℝ) ≤ ∑ i, if ¬ ok (o i) then (1 : ℝ) else 0 :=
          (by simp [hi] : (1 : ℝ) ≤ if ¬ ok (o i) then 1 else 0).trans
            (single_le_sum (f := fun i => if ¬ ok (o i) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (mem_univ i))
        linarith
  -- the failing streams
  have hF : (∑ a : Out, if ¬ ok a then (1 : ℝ) else 0) ≤ K / 2 ^ 256 := by
    have e : (∑ a : Out, if ¬ ok a then (1 : ℝ) else 0) =
        (streamCount (8 + 248) (fun s => Challenge.sampleInBall s = none) : ℝ) := by
      rw [streamCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Challenge.sampleInBall (List.ofFn a) = none
      · rw [if_pos (show ¬ ok a from fun hh => hh h), if_pos h, Nat.cast_one]
      · rw [if_neg (show ¬¬ ok a from fun hh => hh h), if_neg h, Nat.cast_zero]
    rw [e, hK', le_div_iff₀ (by positivity)]
    exact fail_card
  have hfail : ∀ i : Fin N, (∑ o : Fin N → Out, if ¬ ok (o i) then (1 : ℝ) else 0) ≤ K / 2 ^ 256 * K ^ (N - 1) := by
    intro i
    have e1 : ∀ o : Fin N → Out, (if ¬ ok (o i) then (1 : ℝ) else 0) =
        ∏ j, (fun j (a : Out) => if j = i then (if ¬ ok a then (1 : ℝ) else 0) else 1) j (o j) := by
      intro o
      rw [Finset.prod_ite_eq' univ i (fun j => if ¬ ok (o j) then (1 : ℝ) else 0), if_pos (mem_univ _)]
    rw [Finset.sum_congr rfl fun o _ => e1 o,
      ← Fintype.prod_sum (fun j (a : Out) => if j = i then (if ¬ ok a then (1 : ℝ) else 0) else 1)]
    have e2 : ∀ j, (∑ a : Out, (fun j (a : Out) => if j = i then (if ¬ ok a then (1 : ℝ) else 0) else 1) j a) =
        if j = i then ∑ a : Out, (if ¬ ok a then (1 : ℝ) else 0) else K := by
      intro j
      by_cases hj : j = i
      · simp only [if_pos hj]
      · simp only [if_neg hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hK]
    rw [Finset.prod_congr rfl fun j _ => e2 j, ← Finset.mul_prod_erase univ _ (mem_univ i), if_pos rfl,
      Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj), Finset.prod_const,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hF (by positivity)
  have hroot : ∀ ζ ∈ Roots.upperRoots, (∑ o : Fin N → Out, ∏ i, g ζ (o i)) ≤ (K / (1 - 49 * x)) ^ N := by
    intro ζ hζ
    rw [← Fintype.sum_pow]
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => hg0 _ _)
    rw [hK']
    exact mgf_card (Roots.mem_upperRoots.1 hζ).1 hx0 hx'
  -- the whole count
  have htot : (∑ o : Fin N → Out, if ¬ (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef then (1 : ℝ) else 0)
      ≤ N * (K / 2 ^ 256 * K ^ (N - 1)) + 128 * (Real.exp (-(x * B)) * (K / (1 - 49 * x)) ^ N) := by
    refine (Finset.sum_le_sum fun o _ => hpt o).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun i _ => hfail i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [Finset.sum_comm]
      calc (∑ ζ ∈ Roots.upperRoots, ∑ o : Fin N → Out, Real.exp (-(x * B)) * ∏ i, g ζ (o i))
          ≤ ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * (K / (1 - 49 * x)) ^ N := by
            refine Finset.sum_le_sum fun ζ hζ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hroot ζ hζ) (Real.exp_nonneg _)
        _ ≤ 128 * (Real.exp (-(x * B)) * (K / (1 - 49 * x)) ^ N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Roots.card_upperRoots_le) (by positivity)
  -- divide by the size of the type
  rw [mean_unif_ind_real]
  apply ENNReal.ofReal_le_ofReal
  have hcard : ((Fintype.card (Fin N → Out) : ℕ) : ℝ) = K ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => by congr)) (htot.trans (le_of_eq ?_))
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; norm_num
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel, div_pow, neg_mul]
    field_simp
    ring

end Common
