import Freshet.Witness.Rows
import Common.Tools.ChallengeSpectrum
import ShortLived.Proof.Ledger
/-! # The budget holds at the rows

The `L` challenges of a key are `SampleInBall` of uniform answers of `H`. Their sum of `|c(ζ)|²` passes a bound at some
root of `X^256 + 1` with chance at most `128 exp(-x B)/(1 - 49 x)^L` plus the chance that a stream falls short
(`rootSum`, the event of `Common.spectrum` before its step to matrices). The ledger's charge is at most `2^32 |c(ζ_j)|² + 2^31`
(`charge_upper`), so a sum of charges over `2^32 B` needs a sum of `|c(ζ_j)|²` over `B - L/2`. -/
noncomputable section
namespace Freshet.Rows
open Common Challenge Finset
open scoped ENNReal ComplexConjugate Classical

/-- **The sum of `|c_i(ζ)|²` passes `B` at some root** with chance at most `128 exp(-x B)/(1 - 49 x)^N + N/2^256`. -/
theorem rootSum (N : ℕ) (B x : ℝ) (hx0 : 0 ≤ x) (hx : 49 * x < 1) :
    mean (unif (Fin N → Out)) (fun o => ind (∃ ζ : ℂ, ζ ^ 256 = -1 ∧ B < ∑ i, spec (Common.sampleInBall (o i)) ζ)) ≤
      .ofReal (128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256) := by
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
  let E (o : Fin N → Out) : Prop := ∃ ζ : ℂ, ζ ^ 256 = -1 ∧ B < ∑ i, spec (Common.sampleInBall (o i)) ζ
  have hpt : ∀ o : Fin N → Out, (if E o then (1 : ℝ) else 0) ≤
      (∑ i, if ¬ ok (o i) then (1 : ℝ) else 0) +
      ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) := by
    intro o
    have hA : 0 ≤ ∑ i, if ¬ ok (o i) then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hB' : 0 ≤ ∑ ζ ∈ Roots.upperRoots, Real.exp (-(x * B)) * ∏ i, g ζ (o i) :=
      sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hg0 _ _)
    by_cases ho : E o
    · rw [if_pos ho]
      obtain ⟨ζ, hζ, hlt⟩ := ho
      by_cases hall : ∀ i, ok (o i)
      · have hterm : ∀ ζ', ζ' ^ 256 = -1 → B < ∑ i, spec (Common.sampleInBall (o i)) ζ' →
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
    · rw [if_neg ho]; exact add_nonneg hA hB'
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
  have htot : (∑ o : Fin N → Out, if E o then (1 : ℝ) else 0)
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
end Freshet.Rows

namespace Freshet.Rows
open Common Challenge Finset ShortLived
open scoped ENNReal Classical

/-- The chance that the budget fails, as a mean over the answers of `H`. -/
theorem overBudget_eq (S : Signer) : Core.overBudget S =
    (mean (unif (Fin S.cap → Out)) (fun o => ind (¬ Fits S.B (List.ofFn fun i => sampleInBall (o i))))).toReal := by
  unfold Core.overBudget Common.Pr
  congr 1
  simp only [sample, bind, Prog.bind, law, mean, ind, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun a => ?_
  congr 1
  show (law (Prog.ret _) fun _ => none) True = _
  by_cases h : Fits S.B (List.ofFn fun i => sampleInBall (a i)) <;> simp [h, law, PMF.pure_apply]

/-- The root `ζ_j = exp(iπ(2j + 1)/256)` at which the ledger charges. -/
def zetaJ (j : Fin 128) : ℂ := Complex.exp (Real.pi * Complex.I * ((2 * j + 1 : ℕ) : ℂ) / 256)

theorem zetaJ_pow (j : Fin 128) : zetaJ j ^ 256 = -1 := by
  unfold zetaJ
  rw [← Complex.exp_nat_mul]
  have : ((256 : ℕ) : ℂ) * (Real.pi * Complex.I * ((2 * j + 1 : ℕ) : ℂ) / 256) =
      ((2 * j + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact Odd.neg_one_pow ⟨j, by ring⟩

theorem atRoot_eq (c : Fin 256 → ℤ) (j : Fin 128) : atRoot c j = evalAt c (zetaJ j) := by
  unfold atRoot evalAt zetaJ
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

/-- **The charge is at most `2^32 |c(ζ_j)|² + 2^31`.** -/
theorem charge_upper {c : Fin 256 → ℤ} (hc : Light c) (j : Fin 128) :
    (charge c j : ℝ) ≤ 2 ^ 32 * spec c (zetaJ j) + 2 ^ 31 := by
  have a := table_close hc fun k => k * (2 * j + 1)
  have b := table_close hc fun k => k * (2 * j + 1) + 384
  rw [← atRoot_re] at a; rw [← atRoot_im] at b
  change |(re c j : ℝ) - _| ≤ _ at a; change |(im c j : ℝ) - _| ≤ _ at b
  have n := norm_atRoot hc j
  have r := (Complex.abs_re_le_norm _).trans n
  have i := (Complex.abs_im_le_norm _).trans n
  have one : ∀ x u : ℝ, |u - 65536 * x| ≤ 49 / 2 → |x| ≤ 49 → (|u| + 25) ^ 2 ≤ 2 ^ 32 * x ^ 2 + 2 ^ 30 := fun x u h hx => by
    have : |u| + 25 ≤ 65536 * |x| + 50 := by
      have := abs_sub_abs_le_abs_sub u (65536 * x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)] at this; linarith
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    rw [← sq_abs x]; nlinarith
  have hs : spec c (zetaJ j) = (atRoot c j).re ^ 2 + (atRoot c j).im ^ 2 := by
    rw [spec, ← atRoot_eq, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [charge_cast, hs]
  linarith [one _ _ a r, one _ _ b i]

/-- A budget that the charges pass is passed by the sums of `|c(ζ)|²`, less half the number of challenges. -/
theorem root_of_not_fits (N B : ℕ) (o : Fin N → Out) (h : ¬ Fits B (List.ofFn fun i => sampleInBall (o i))) :
    ∃ ζ : ℂ, ζ ^ 256 = -1 ∧ ((B : ℝ) - N / 2) < ∑ i, spec (sampleInBall (o i)) ζ := by
  unfold Fits at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine ⟨zetaJ j, zetaJ_pow j, ?_⟩
  rw [List.map_ofFn, List.sum_ofFn] at hj
  have hj' : (B : ℝ) * 2 ^ 32 < ∑ i, (charge (sampleInBall (o i)) j : ℝ) := by exact_mod_cast hj
  have hu : ∑ i, (charge (sampleInBall (o i)) j : ℝ) ≤ ∑ i : Fin N, (2 ^ 32 * spec (sampleInBall (o i)) (zetaJ j) + 2 ^ 31) :=
    sum_le_sum fun i _ => charge_upper (light_ball (o i)) j
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  nlinarith

/-- **The budget fails** with chance at most `128 exp(-x (B - L/2))/(1 - 49 x)^L + L/2^256`. -/
theorem overBudget_le (S : Signer) (x : ℝ) (hx0 : 0 ≤ x) (hx : 49 * x < 1) :
    Core.overBudget S ≤ 128 * Real.exp (-x * ((S.B : ℝ) - S.cap / 2)) / (1 - 49 * x) ^ S.cap + S.cap / 2 ^ 256 := by
  rw [overBudget_eq]
  have hm := (mean_mono (unif (Fin S.cap → Out)) (g := fun o => ind (¬ Fits S.B (List.ofFn fun i => sampleInBall (o i))))
    (g' := fun o => ind (∃ ζ : ℂ, ζ ^ 256 = -1 ∧ ((S.B : ℝ) - S.cap / 2) < ∑ i, spec (sampleInBall (o i)) ζ))
    fun o _ => ind_mono (root_of_not_fits S.cap S.B o)).trans (rootSum S.cap _ x hx0 hx)
  have h49 : 0 < 1 - 49 * x := by linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hm
end Freshet.Rows

namespace Freshet.Rows
open Common ShortLived Real

/-- The numbers of the bound: if `k log 2 ≤ x (B - L/2)` and `(1 - 49 x)^L ≥ 2^-m`, the bound is at most
`2^(7 - k + m) + L/2^256`. -/
theorem budget_num (L B : ℕ) (x : ℝ) (k m : ℕ) (hx : 49 * x < 1)
    (hk : (k : ℝ) * 0.6931471808 ≤ x * ((B : ℝ) - L / 2)) (hm : 1 ≤ 2 ^ m * (1 - 49 * x) ^ L) :
    128 * Real.exp (-x * ((B : ℝ) - L / 2)) / (1 - 49 * x) ^ L + L / 2 ^ 256 ≤ 128 / 2 ^ k * 2 ^ m + L / 2 ^ 256 := by
  have h49 : 0 < 1 - 49 * x := by linarith
  have hP : 0 < (1 - 49 * x) ^ L := pow_pos h49 _
  have he : Real.exp (-x * ((B : ℝ) - L / 2)) ≤ 1 / 2 ^ k := by
    have hl : (k : ℝ) * Real.log 2 ≤ x * ((B : ℝ) - L / 2) := by
      have := Real.log_two_lt_d9
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    calc Real.exp (-x * ((B : ℝ) - L / 2)) ≤ Real.exp (-((k : ℝ) * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 ^ k := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
  have hinv : 1 / (1 - 49 * x) ^ L ≤ 2 ^ m := by
    rw [div_le_iff₀ hP]; linarith
  have : 128 * Real.exp (-x * ((B : ℝ) - L / 2)) / (1 - 49 * x) ^ L ≤ 128 / 2 ^ k * 2 ^ m := by
    calc 128 * Real.exp (-x * ((B : ℝ) - L / 2)) / (1 - 49 * x) ^ L
        = 128 * Real.exp (-x * ((B : ℝ) - L / 2)) * (1 / (1 - 49 * x) ^ L) := by ring
      _ ≤ 128 * (1 / 2 ^ k) * 2 ^ m := by gcongr
      _ = 128 / 2 ^ k * 2 ^ m := by ring
  linarith

/-- The last step in integers. -/
theorem final_num (L k m : ℕ) (h : 2 ^ (7 + m) * 2 ^ 256 * 2 ^ 160 + L * 2 ^ k * 2 ^ 160 ≤ 2 ^ k * 2 ^ 256) :
    (128 : ℝ) / 2 ^ k * 2 ^ m + L / 2 ^ 256 ≤ 1 / 2 ^ 160 := by
  have h' : ((2 ^ (7 + m) * 2 ^ 256 * 2 ^ 160 + L * 2 ^ k * 2 ^ 160 : ℕ) : ℝ) ≤ ((2 ^ k * 2 ^ 256 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  have e : (128 : ℝ) / 2 ^ k * 2 ^ m = 2 ^ (7 + m) / 2 ^ k := by rw [pow_add]; ring
  rw [e, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `(1 - 49 x)^L ≥ 2^-m` from integers, with `1 - 49 x = p/r`. -/
theorem pow_num (L m p r : ℕ) (x : ℝ) (hx : 1 - 49 * x = p / r) (hr : 0 < r) (h : r ^ L ≤ 2 ^ m * p ^ L) :
    1 ≤ 2 ^ m * (1 - 49 * x) ^ L := by
  rw [hx, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

theorem rowsBudget_core : RowsBudget := by
  intro w hw
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine (overBudget_le _ (3 / 392) (by norm_num) (by norm_num)).trans ?_
    refine (budget_num 1024 78713 (3 / 392) 863 695 (by norm_num) (by norm_num)
      (pow_num 1024 695 5 8 _ (by norm_num) (by norm_num) (by decide +kernel))).trans ?_
    exact final_num 1024 863 695 (by decide +kernel)
  · refine (overBudget_le _ (3 / 392) (by norm_num) (by norm_num)).trans ?_
    refine (budget_num 1024 78713 (3 / 392) 863 695 (by norm_num) (by norm_num)
      (pow_num 1024 695 5 8 _ (by norm_num) (by norm_num) (by decide +kernel))).trans ?_
    exact final_num 1024 863 695 (by decide +kernel)
  · refine (overBudget_le _ (1 / 98) (by norm_num) (by norm_num)).trans ?_
    refine (budget_num 512 46529 (1 / 98) 681 512 (by norm_num) (by norm_num)
      (pow_num 512 512 1 2 _ (by norm_num) (by norm_num) (by decide +kernel))).trans ?_
    exact final_num 512 681 512 (by decide +kernel)
  · refine (overBudget_le _ (1 / 98) (by norm_num) (by norm_num)).trans ?_
    refine (budget_num 256 29002 (1 / 98) 425 256 (by norm_num) (by norm_num)
      (pow_num 256 256 1 2 _ (by norm_num) (by norm_num) (by decide +kernel))).trans ?_
    exact final_num 256 425 256 (by decide +kernel)
end Freshet.Rows
