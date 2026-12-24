import Glaze.Game.Proof.Line.NormalLaw
/-! # Normal values under the rule on norms: the law -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open scoped ENNReal
open Pingo.Scores
open Pingo.Scores.Proof (tail_sub tail_anti)

theorem placed_put (t : Fin 257) (g : Normals) :
    placed t g = Twist.put t (WithLp.toLp 2 fun k => g ⟨k, by have := Twist.len_le t; omega⟩) := by
  ext i
  simp only [placed, Twist.put]
  split_ifs <;> rfl
theorem norm_law (t : Fin 257) : Pairs.normal.map (fun g => ‖placed t g‖) = chiLaw (Twist.len t) := by
  have l := Twist.len_le t
  let ι (k : Fin (Twist.len t)) : Fin 258 := ⟨k, by omega⟩
  have ind := (iIndepFun_pi (μ := fun _ : Fin 258 => gaussianReal 0 1) (X := fun _ => id) fun _ => aemeasurable_id).precomp (g := ι)
    fun a b h => Fin.ext (congrArg Fin.val h :)
  have law := ind.map_fun_eq_pi_map fun k => (measurable_pi_apply _).aemeasurable
  have e (k) : (Measure.pi fun _ : Fin 258 => gaussianReal 0 1).map (fun ω => ω (ι k)) = gaussianReal 0 1 := (measurePreserving_eval _ (ι k)).map_eq
  simp only [id, e] at law
  have m : Measurable fun (ω : Normals) k => ω (ι k) := Measurable.of_eval fun k => measurable_pi_apply _
  rw [← Twist.map_norm_std (Twist.len_pos t), ← map_pi_eq_stdGaussian, ← law, Measure.map_map (PiLp.continuous_toLp 2 _).measurable m,
    Measure.map_map measurable_norm ((PiLp.continuous_toLp 2 _).measurable.comp m)]
  exact congrArg (Measure.map · _) (funext fun g => by rw [placed_put, Twist.norm_put]; rfl)
theorem norm_sq_placed (t : Fin 257) (g : Normals) : ‖placed t g‖ ^ 2 = ∑ k : Fin 258, if t.val + k < 257 then g k ^ 2 else 0 := by
  have l := Twist.add_len t
  rw [placed_put, Twist.norm_put, EuclideanSpace.real_norm_sq_eq, Twist.sum_split (a := Twist.len t) (b := t + 1) (n := 258) (by omega),
    sum_eq_zero (s := (univ : Finset (Fin (t + 1)))) fun k _ => if_neg (show ¬ t.val + (Twist.len t + k.val) < 257 by omega), add_zero]
  exact sum_congr rfl fun k _ => (if_pos (show t.val + k.val < 257 by omega)).symm

/-- The least norm that the rule keeps. -/
def least (t : Fin 257) : ℝ := √(257 - t : ℕ) / 2 * (1 - 2.2 / 2 ^ 29)
theorem least_mem (t : Fin 257) : 0.49 ≤ least t ∧ least t ≤ 8.5 := by
  have a : 1 ≤ √(257 - t : ℕ) := one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ 257 - t.val))
  have b : √(257 - t : ℕ) ≤ 17 := sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast (by omega : 257 - t.val ≤ 17 ^ 2)⟩
  unfold least
  constructor <;> nlinarith
theorem short_le : ∀ t : Fin 257, Twist.short (256 - t) ≤ 0.399 := by decide +kernel
theorem long_often (t : Fin 257) : ENNReal.ofReal 0.6005 ≤ Pairs.normal {g | least t ≤ ‖placed t g‖} := by
  have l : Twist.len t = 256 - t + 1 := by unfold Twist.len; omega
  have e := Measure.map_apply (μ := Pairs.normal) (Pairs.measurable_placed t).norm (measurableSet_Ici (a := least t))
  rw [norm_law, l] at e
  have a := (Twist.shell_le (k := 256 - t) (by omega)).1
  have b : (Twist.short (256 - t) : ℝ) ≤ 0.399 := by have := (Rat.cast_le (K := ℝ)).2 (short_le t); push_cast at this; exact this
  have c := tail_anti (n := 256 - t + 1) (Nat.succ_pos _) (show least t ≤ √(256 - t + 1 : ℕ) / 2 * (1 + Twist.slack) by
    rw [least, show 257 - t.val = 256 - t + 1 by omega]
    exact mul_le_mul_of_nonneg_left (by unfold Twist.slack; norm_num) (by positivity))
  rw [← Twist.chi_Ici (least t), measureReal_def, e] at c
  exact ENNReal.ofReal_le_of_le_toReal (le_trans (by linarith) c)
theorem one_le_total : ∀ k, 1 ≤ Twist.totalLo k
  | 0 => by norm_num [Twist.totalLo]
  | 1 => le_rfl
  | k + 2 => one_le_mul_of_one_le_of_one_le (by simp) (one_le_total k)
theorem shell_rare (t : Fin 257) :
    Pairs.normal {g | ‖placed t g‖ ∈ Set.Ioc (least t - 1 / 2 ^ 1200) (least t + 1 / 2 ^ 1200)} ≤ .ofReal (1 / 2 ^ 380) := by
  have l : Twist.len t = 256 - t + 1 := by unfold Twist.len; omega
  have e := Measure.map_apply (μ := Pairs.normal) (Pairs.measurable_placed t).norm
    (measurableSet_Ioc (a := least t - 1 / 2 ^ 1200) (b := least t + 1 / 2 ^ 1200))
  rw [norm_law, l] at e
  obtain ⟨lo, hi⟩ := least_mem t
  have n : 2 * (1 / 2 ^ 1200) * 9 ^ 256 ≤ (1 : ℝ) / 2 ^ 380 := by norm_num
  have d0 : (0 : ℝ) < 1 / 2 ^ 1200 := by positivity
  have d1 : (1 : ℝ) / 2 ^ 1200 ≤ 0.1 := by norm_num
  generalize (1 : ℝ) / 2 ^ 1200 = δ at *
  have hk : 256 - t.val ≤ 256 := Nat.sub_le ..
  generalize 256 - t.val = k at *
  have le : least t - δ ≤ least t + δ := by linarith
  have a := Twist.tail_sub_le k (show 0 ≤ least t - δ by linarith) le
  rw [tail_sub k.succ_pos le, measureReal_def, e] at a
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (a.trans (le_trans ?_ n))
  have b := (le_abs_self _).trans (abs_pow_sub_pow_le (least t + δ) (least t - δ) (k + 1))
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left le, Nat.add_sub_cancel] at b
  have c : (least t + δ) ^ k ≤ 9 ^ 256 := (pow_le_pow_left₀ (by linarith) (by linarith) k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have o : (1 : ℝ) ≤ Twist.totalLo k := by exact_mod_cast one_le_total k
  generalize (9 : ℝ) ^ 256 = N at *
  rw [div_le_iff₀ (by positivity)]
  push_cast at b
  have N0 : 0 ≤ N := le_trans (by positivity) c
  calc _ ≤ (least t + δ - (least t - δ)) * (k + 1) * N := b.trans (mul_le_mul_of_nonneg_left c (by positivity))
    _ = 2 * δ * N * ((k + 1) * 1) := by ring
    _ ≤ _ := by gcongr

/-- Low places are dropped. -/
theorem drop_near (G : ℤ) {a n p : ℕ} (hp : p = a + n) : |((G / 2 ^ n : ℤ) : ℝ) / 2 ^ a - G / 2 ^ p| ≤ 1 / 2 ^ a := by
  subst hp
  have e : (2 : ℝ) ^ n * (G / 2 ^ n : ℤ) + (G % 2 ^ n : ℤ) = G := by exact_mod_cast Int.mul_ediv_add_emod G (2 ^ n)
  have r0 : (0 : ℝ) ≤ (G % 2 ^ n : ℤ) := by exact_mod_cast Int.emod_nonneg G (by positivity)
  have r1 : ((G % 2 ^ n : ℤ) : ℝ) ≤ 2 ^ n := by exact_mod_cast (Int.emod_lt_of_pos G (by positivity)).le
  have A : (0 : ℝ) < 2 ^ a := by positivity
  have N : (0 : ℝ) < 2 ^ n := by positivity
  rw [pow_add]
  generalize ((G / 2 ^ n : ℤ) : ℝ) = q at *
  generalize ((G % 2 ^ n : ℤ) : ℝ) = r at *
  generalize (2 : ℝ) ^ a = x at *
  generalize (2 : ℝ) ^ n = y at *
  rw [← e, show q / x - (y * q + r) / (x * y) = -(r / y * (1 / x)) by field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one N).2 r1)
theorem edge_iff {θ r s δ : ℝ} (lo : 0.49 ≤ θ) (d0 : 0 < δ) (d1 : δ ≤ 0.1) (r0 : 0 ≤ r) (h : |s - r ^ 2| ≤ δ / 2) (out : r ∉ Set.Ioc (θ - δ) (θ + δ)) :
    θ ^ 2 ≤ s ↔ θ ≤ r := by
  obtain ⟨a, b⟩ := abs_le.1 h
  rcases not_and_or.1 out with c | c
  · have c := not_lt.1 c
    exact iff_of_false (not_le.2 (by nlinarith)) (not_le.2 (by linarith))
  · have c := not_le.1 c
    exact iff_of_true (by nlinarith) (by linarith)
theorem test_iff {t : Fin 257} {G : Ints 258} {g : Normals} (h : ∀ k, Normal (G k) (g k))
    (out : ‖placed t g‖ ∉ Set.Ioc (least t - 1 / 2 ^ 1200) (least t + 1 / 2 ^ 1200)) : longTest t G ↔ least t ≤ ‖placed t g‖ := by
  let x (k : Fin 258) : ℝ := ((G k / 2 ^ (P - 1280) : ℤ) : ℝ) / 2 ^ 1280
  have near (k) : |x k ^ 2 - g k ^ 2| ≤ 260 * (1 / 2 ^ 1280) := by
    have a : |x k - G k / 2 ^ P| ≤ 1 / 2 ^ 1280 := drop_near (G k) rfl
    have b : |G k / 2 ^ P - g k| ≤ 1 / 2 ^ 1280 := (h k).1.trans (by
      rw [one_div, ← inv_pow]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
    have c := abs_le.1 (h k).2
    have d := (abs_sub_le _ _ _).trans (add_le_add a b)
    have e : (1 : ℝ) / 2 ^ 1280 ≤ 1 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1280 = ε at *
    have f := abs_le.1 d
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul (show |x k + g k| ≤ 130 from abs_le.2 ⟨by linarith, by linarith⟩) d (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have sum : |(∑ k : Fin 258, if t.val + k < 257 then x k ^ 2 else 0) - ‖placed t g‖ ^ 2| ≤ 1 / 2 ^ 1200 / 2 := by
    rw [norm_sq_placed, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (260 * (1 / 2 ^ 1280)) fun k _ => ?_).trans ?_)
    · split_ifs
      exacts [near k, by rw [sub_zero, abs_zero]; positivity]
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [← edge_iff (least_mem t).1 (by positivity) (by norm_num) (norm_nonneg _) sum out, longTest, ← Int.cast_le (R := ℝ)]
  have e : (∑ k : Fin 258, if t.val + k < 257 then x k ^ 2 else 0) =
      ((∑ k : Fin 258, if t.val + k < 257 then (G k / 2 ^ (P - 1280)) ^ 2 else 0 : ℤ) : ℝ) / 4 ^ 1280 := by
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [Int.cast_pow, div_pow, pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
    · rw [Int.cast_zero, zero_div]
  rw [e]
  generalize (∑ k : Fin 258, if t.val + k < 257 then (G k / 2 ^ (P - 1280)) ^ 2 else 0 : ℤ) = s
  have S : (0 : ℝ) < 4 ^ 1280 := by positivity
  rw [le_div_iff₀ S, least, mul_pow (_ / 2), div_pow, sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega)]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat]
  generalize (4 : ℝ) ^ 1280 = T at *
  constructor <;> intro k <;> linarith

theorem longNear_of (h : NormalNear) : LongNear := fun t => by
  let A : Set Normals := {g | least t ≤ ‖placed t g‖}
  have mA : MeasurableSet A := measurableSet_le measurable_const (Pairs.measurable_placed t).norm
  have all := ((normals_near h (n := 258) (by norm_num)).avoid (shell_rare t)).reject (φ := A.indicator 1) (measurable_one.indicator mA)
    (fun g => Set.indicator_le_self' (fun _ _ => zero_le_one) g) (ok := fun G => pure (decide (longTest t G))) (η := 0) (fun G g r => by
      have e : (pure (decide (longTest t G)) : PMF Bool) true = A.indicator 1 g := by
        change PMF.pure _ _ = _
        by_cases c : g ∈ A
        · rw [Set.indicator_of_mem c, decide_eq_true ((test_iff r.1 r.2).2 c), PMF.pure_apply_self]; rfl
        · rw [Set.indicator_of_notMem c, decide_eq_false (mt (test_iff r.1 r.2).1 c), PMF.pure_apply_of_ne _ _ (by decide)]
      simp only [e, add_zero, le_refl, and_self]) (a := .ofReal 0.6) (by
      rw [lintegral_indicator_one mA, add_zero, ← ofReal_half, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans (long_often t)) 200 0
  rw [lintegral_indicator_one mA, withDensity_indicator_one mA] at all
  refine all.mono (fun G _ g r => ⟨r.1.1, (least_mem t).1.trans (Set.mem_of_indicator_ne_zero r.2 : g ∈ A)⟩) ?_
  rw [add_zero, ← ofReal_half, ← ofReal_half, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem longNear : LongNear := longNear_of normalNear

end Glaze.Game.Line
