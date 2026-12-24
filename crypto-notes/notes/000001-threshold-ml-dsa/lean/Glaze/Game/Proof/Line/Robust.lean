import Glaze.Game.Proof.Line.Plan
/-! # The reals behind the words rarely lie near a cut -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Turn
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal

theorem measurableSet_apart : MeasurableSet {u : ℝ | Apart (2 ^ 64 * u)} := by
  simp only [Apart, Set.setOf_forall]
  exact .iInter fun n => measurableSet_le measurable_const (by fun_prop)

theorem near_grid (N : ℕ) (N0 : 0 < N) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    volume (Set.Ico (0 : ℝ) 1 ∩ {u | ∃ n : ℤ, |N * u - n| < ε}) ≤ .ofReal (4 * ε) := by
  have p : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have s : Set.Ico (0 : ℝ) 1 ∩ {u | ∃ n : ℤ, |N * u - n| < ε} ⊆ ⋃ n ∈ Icc (0 : ℤ) N, Set.Ioo ((n - ε) / N) ((n + ε) / N) := by
    rintro u ⟨⟨u0, u1⟩, n, hn⟩
    obtain ⟨a, b⟩ := abs_lt.1 hn
    have lo : (-1 : ℝ) < n := by nlinarith
    have hi : (n : ℝ) < N + 1 := by nlinarith
    refine Set.mem_iUnion₂.2 ⟨n, mem_Icc.2 ⟨?_, ?_⟩, ?_, ?_⟩
    · have : (-1 : ℤ) < n := by exact_mod_cast lo
      omega
    · have : n < (N : ℤ) + 1 := by exact_mod_cast hi
      omega
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]; linarith
  refine (measure_mono s).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have e (n : ℤ) : volume (Set.Ioo ((n - ε) / N) ((n + ε) / N)) = .ofReal (2 * ε / N) := by
    rw [Real.volume_Ioo]; congr 1; ring
  simp only [e, sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show ((N : ℤ) + 1 - 0).toNat = N + 1 by omega, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  push_cast; nlinarith

theorem apart_rare : volume.restrict (Set.Ico (0 : ℝ) 1) {u | Apart (2 ^ 64 * u)}ᶜ ≤ 2⁻¹ ^ 448 := by
  rw [Measure.restrict_apply measurableSet_apart.compl, Set.inter_comm]
  refine (le_of_eq ?_).trans ((near_grid (2 ^ 64) (by positivity) (ε := 2⁻¹ ^ 450) (by positivity) (by norm_num)).trans (le_of_eq ?_))
  · congr 2; ext u; simp only [Apart, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, Nat.cast_pow, Nat.cast_ofNat]
  · rw [show (4 : ℝ) * 2⁻¹ ^ 450 = 2⁻¹ ^ 448 by norm_num, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem half_wide (t : Fin 257) : 2⁻¹ ≤ Pairs.even (Twist.wide t) := by
  have := (Twist.wordLaw.2.2.2.2 t).1
  have a : ∀ t : Fin 257, 1 / 2 ≤ Twist.keepLo (256 - t) := by decide +kernel
  have b := (Twist.chances Twist.wordLaw Twist.idealLaw (Twist.rule_of Twist.pairErr) t).1
  have c : (1 / 2 : ℝ) ≤ Twist.keepLo (256 - t) := by simpa using (Rat.cast_le (K := ℝ)).2 (a t)
  rw [Pairs.even_wide]
  refine le_trans ?_ (measure_mono_ae (Pairs.kept_wide t))
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact c.trans b)

theorem _root_.Glaze.Game.Line.robustRare : RobustRare := by
  let A : Set ℝ := {u | Apart (2 ^ 64 * u)}
  let good : Set Twist.Reals := Set.univ.pi fun _ => A ×ˢ A
  have m : MeasurableSet good := .univ_pi fun _ => measurableSet_apart.prod measurableSet_apart
  have e : {y | Robust y} = reals ⁻¹' good := Set.ext fun y => ⟨fun h j _ => h j, fun h j => h j trivial⟩
  refine ⟨e ▸ Pairs.measurable_reals m, fun t => ?_⟩
  have one : Twist.unit (A ×ˢ A)ᶜ ≤ 2⁻¹ ^ 448 + 2⁻¹ ^ 448 := by
    rw [Set.compl_prod_eq_union]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_) <;> rw [Twist.unit, Measure.prod_prod, measure_univ]
    · rw [mul_one]; exact apart_rare
    · rw [one_mul]; exact apart_rare
  have all : Pairs.even goodᶜ ≤ 129 * (2⁻¹ ^ 448 + 2⁻¹ ^ 448) := by
    have s : goodᶜ ⊆ ⋃ j, (fun w : Twist.Reals => w j) ⁻¹' (A ×ˢ A)ᶜ := fun w hw => by
      by_contra c
      exact hw fun j _ => by_contra fun d => c (Set.mem_iUnion.2 ⟨j, d⟩)
    refine (measure_mono s).trans ((measure_iUnion_fintype_le _ _).trans ((sum_le_sum (g := fun _ => 2⁻¹ ^ 448 + 2⁻¹ ^ 448) fun j _ => ?_).trans (by simp [mul_add])))
    exact ((measurePreserving_eval (fun _ : Fin 129 => Twist.unit) j).measure_preimage
      (measurableSet_apart.prod measurableSet_apart).compl.nullMeasurableSet).trans_le one
  rw [show {y | ¬ Robust y} = reals ⁻¹' goodᶜ from congrArg compl e, (Pairs.long_reals t).measure_preimage m.compl.nullMeasurableSet,
    cond_apply (Pairs.measurableSet_wide t)]
  refine (mul_le_mul' (ENNReal.inv_le_inv.2 (half_wide t)) ((measure_mono Set.inter_subset_right).trans all)).trans ?_
  rw [inv_inv, show 448 = 438 + 10 from rfl, pow_add]
  generalize (2⁻¹ : ℝ≥0∞) ^ 438 = x
  rw [← mul_add, mul_left_comm 129, mul_left_comm 2]
  refine mul_le_of_le_one_right' ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end Glaze.Game.Line.Turn
