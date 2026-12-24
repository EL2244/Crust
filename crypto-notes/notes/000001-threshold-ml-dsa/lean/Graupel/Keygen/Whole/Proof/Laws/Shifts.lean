import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Laws.Widths
import Common.Tools.GaussShift
/-! # Key generation: the shifts of centres from Game 6 to Game 7 -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Gauss Matrix
open scoped ENNReal
namespace Shift

/-! ## Costs -/
/-- The bound on a Rényi sum of order 640 at the cost c. -/
def cost (c : ℝ) : ℝ≥0∞ := .ofReal (Real.exp (640 * 639 * c))
theorem cost_add (c c' : ℝ) : cost c * cost c' = cost (c + c') := by
  rw [cost, cost, cost, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
theorem cost_mono {c c' : ℝ} (h : c ≤ c') : cost c ≤ cost c' :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
theorem order : (1 : ℝ) < 640 := by norm_num
section
variable {ι β γ : Type} [Fintype ι] {p p' : PMF β} {f f' : β → PMF γ} {s c c' : ℝ} {r : ℝ≥0∞}
theorem step (h : renyi 640 p p' ≤ cost c) (h' : ∀ b, renyi 640 (f b) (f' b) ≤ cost c') :
    renyi 640 (p >>= f) (p' >>= f') ≤ cost (c + c') :=
  (renyi_bind_le_mul order _ _ fun b _ => h' b).trans ((mul_le_mul_left h _).trans_eq (cost_add ..))
theorem same (h : ∀ b, renyi 640 (f b) (f' b) ≤ r) : renyi 640 (p >>= f) (p >>= f') ≤ r :=
  renyi_bind_right order p fun b _ => h b
theorem last (h : renyi 640 p p' ≤ r) : renyi 640 (p >>= f) (p' >>= f) ≤ r := (renyi_bind_left order ..).trans h
theorem apart {g g' : ι → PMF β} {a : ι → ℝ} (h : ∀ i, renyi 640 (g i) (g' i) ≤ cost (a i)) :
    renyi 640 (indep g) (indep g') ≤ cost (∑ i, a i) := by
  refine (renyi_map order ..).trans ((renyi_each order ..).trans ?_)
  rw [cost, mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
    ← (Fintype.equivFin ι).symm.prod_comp]
  exact prod_le_prod' fun k _ => h _
/-- Integer centres. -/
theorem at_int (hs : s ≠ 0) (u v : ι → ℤ) (h : ∑ i, ((u i : ℝ) - v i) ^ 2 ≤ 2 * s ^ 2 * c) :
    renyi 640 (indep fun i => gauss s (u i)) (indep fun i => gauss s (v i)) ≤ cost c := by
  refine (apart (a := fun i => ((u i : ℝ) - v i) ^ 2 / (2 * s ^ 2)) fun i => (renyi_gauss_int hs ..).trans_eq ?_).trans
    (cost_mono ?_)
  · rw [cost]; congr 2; ring
  · rwa [← sum_div, div_le_iff₀' (by positivity)]
/-- Real centres, from width 2 on. -/
theorem at_real (hs : 2 ≤ s) (hι : Fintype.card ι ≤ 512) (u v : ι → ℝ) (h : ∑ i, (u i - v i) ^ 2 ≤ 2 * s ^ 2 * c) :
    renyi 640 (indep fun i => gauss s (u i)) (indep fun i => gauss s (v i)) ≤ cost (c + 1 / 10 ^ 9) := by
  have d : delta 2 ≤ 1 / 10 ^ 12 := delta_two_le.trans <|
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show -(112.9 : ℝ) ≤ (-40 : ℤ) by norm_num)).trans
      (by rw [Real.rpow_intCast]; norm_num)
  have d0 := delta_nonneg 2
  have k : (1 + delta 2) / (1 - delta 2) ≤ Real.exp (639 / 10 ^ 12) :=
    (Widths.factor_le d0 d (by norm_num)).trans (Real.exp_le_exp.2 (by norm_num))
  refine (apart (a := fun i => (u i - v i) ^ 2 / (2 * s ^ 2) + 1 / 10 ^ 12) fun i =>
    (renyi_gauss_le one_le_two hs order ..).trans (ENNReal.ofReal_le_ofReal ?_)).trans (cost_mono ?_)
  · refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) k (by norm_num))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  · have : (Fintype.card ι : ℝ) ≤ 512 := by exact_mod_cast hι
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add ((div_le_iff₀' (by positivity)).2 h) (by linarith)
end

/-! ## Sizes of the moves -/
variable {P : Public} {x : Place → ℤ} {Γ : Gamma}
theorem split (g : Fin 128 → ℝ) : ∑ k, g k = g 0 + ∑ k with k ≠ 0, g k := by
  rw [filter_ne', add_sum_erase _ _ (mem_univ _)]
theorem auto_range (h : Bounded x) : (257177 : ℝ) ≤ x (.auto 0) ∧ (x (.auto 0) : ℝ) ≤ 479662 ∧
    171500 * x (.auto 0) + ∑ k with k ≠ 0, (x (.auto k) : ℝ) ^ 2 ≤ 82261899999 := by
  have h1 : 171500 * x (.auto 0) + ∑ k with k ≠ 0, (x (.auto k) : ℝ) ^ 2 ≤ 82261899999 := by exact_mod_cast h.key
  have h2 : 0 ≤ ∑ k with k ≠ 0, (x (.auto k) : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by exact_mod_cast h.low, by linarith, h1⟩
theorem auto_sq (h : Bounded x) : ∑ k, (x (.auto k) : ℝ) ^ 2 ≤ 231 * 10 ^ 9 := by
  obtain ⟨h1, h2, h3⟩ := auto_range h
  rw [split]; nlinarith
theorem opened_sq (h : Bounded x) : ∑ p, (x p : ℝ) ^ 2 ≤ 61 * 10 ^ 13 := by
  let g : Place → ℝ := fun | .auto k => x (.auto k) ^ 2 | _ => 0
  have small {z b : ℤ} (h : |z| ≤ b) (hb : b ≤ 4) : z ^ 2 ≤ 52000 ^ 2 := by
    have := abs_le.1 h; nlinarith
  have each : ∀ p, (x p : ℝ) ^ 2 ≤ 52000 ^ 2 + g p := fun p => by
    have cast (h : x p ^ 2 ≤ 52000 ^ 2) : (x p : ℝ) ^ 2 ≤ 52000 ^ 2 + 0 := by rw [add_zero]; exact_mod_cast h
    cases p with
    | sk a k => exact cast (small (h.sk a k) (by norm_num))
    | ok k => exact cast (small (h.ok k) (by norm_num))
    | lock j n => exact cast (small (h.lock j n) (by norm_num))
    | s1 i => exact cast (small (h.s1 i) le_rfl)
    | s2 i => exact cast (small (h.s2 i) le_rfl)
    | auto k => exact le_add_of_nonneg_left (by norm_num)
    | square a k =>
      refine cast (le_trans ?_ (h.square.trans (by norm_num)))
      exact (single_le_sum (f := fun k => x (.square a k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans
        (single_le_sum (f := fun a => ∑ k, x (.square a k) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
    | product j k =>
      refine cast (le_trans ?_ h.product)
      exact (single_le_sum (f := fun k => x (.product j k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans
        (single_le_sum (f := fun j => ∑ k, x (.product j k) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  have e : ∑ k, (x (.auto k) : ℝ) ^ 2 = ∑ p, g p :=
    Fintype.sum_of_injective Place.auto (fun _ _ => Place.auto.inj) _ _
      (fun p hp => by cases p <;> first | rfl | exact absurd ⟨_, rfl⟩ hp) fun _ => rfl
  refine (sum_le_sum fun p _ => each p).trans ?_
  rw [sum_add_distrib, ← e, sum_const, card_univ, Widths.card_place, nsmul_eq_mul]
  have := auto_sq h
  norm_num at this ⊢
  linarith
/-- The weights are within 1/2 of the real factors times 2 ^ 24. -/
theorem gap_sq (h : Bounded x) : ∑ k, (2 ^ 24 * (bar x k - aim x k)) ^ 2 ≤ 58 * 10 ^ 9 := by
  have one (k : Fin 128) : (2 ^ 24 * (bar x k - aim x k)) ^ 2 ≤ (x (.auto k) : ℝ) ^ 2 / 4 := by
    have e : 2 ^ 24 * (bar x k - aim x k) = (2 ^ 24 * gammaFactor * (if k = 0 then 49 else 2) - weight k) * x (.auto k) := by
      rw [bar, aim]; push_cast; ring
    have : (2 ^ 24 * gammaFactor * (if k = 0 then 49 else 2) - weight k) ^ 2 ≤ 1 / 4 := by
      rw [weight]; split_ifs <;> norm_num [gammaFactor, q]
    rw [e, mul_pow]; nlinarith [sq_nonneg (x (.auto k) : ℝ)]
  refine (sum_le_sum fun k _ => one k).trans ?_
  have := auto_sq h
  rw [← sum_div]; linarith
theorem third_move (hP : Narrow P.bits) (h : Bounded x) (hΓ : Rounds x Γ) :
    ∑ r, (thirdOn P x Γ r : ℝ) ^ 2 ≤ 38 ^ 2 * (955 * 10 ^ 7) := by
  obtain ⟨h1, h2, h3⟩ := auto_range h
  let u (k : Fin 128) : ℝ := Γ k - rounded k * x (.auto k) - if k = 0 then 116906 else 0
  have e (r : Fin 512) : (thirdOn P x Γ r : ℝ) = ∑ k : Fin 128, entry P.bits r k * u k := by
    simp only [u, mul_sub (_ : ℝ) (_ - _), sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, thirdOn]
    push_cast; rw [mul_comm (116906 : ℝ)]; rfl
  have near (k : Fin 128) : |2 ^ 24 * (Γ k : ℝ) - weight k * x (.auto k)| ≤ 61 * 2 ^ 24 := by exact_mod_cast hΓ k
  have first : u 0 ^ 2 ≤ 35400 ^ 2 := by
    have := abs_le.1 (near 0)
    simp only [weight, if_true] at this
    simp only [u, rounded, if_true]
    push_cast at this ⊢
    exact sq_le_sq' (by linarith) (by linarith)
  have others (k : Fin 128) (hk : k ≠ 0) : u k ^ 2 ≤ 480009 + 0.2151 * (x (.auto k) : ℝ) ^ 2 := by
    have := abs_le.1 (near k)
    simp only [weight, if_neg hk] at this
    simp only [u, rounded, if_neg hk]
    push_cast at this ⊢
    generalize (x (.auto k) : ℝ) = a at *
    obtain ⟨d, hd⟩ : ∃ d : ℝ, Γ k = 141967651 / 2 ^ 24 * a + d := ⟨_, (add_sub_cancel _ _).symm⟩
    rw [hd] at this ⊢
    have : d ^ 2 ≤ 61 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith [sq_nonneg (128 * d - 7749923 / 2 ^ 24 * a), sq_nonneg a]
  simp only [e]
  refine (hP.2 u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have rest := sum_le_sum fun k (hk : k ∈ ({k | k ≠ 0} : Finset (Fin 128))) => others k (mem_filter.1 hk).2
  have count : (#{k : Fin 128 | k ≠ 0} : ℝ) ≤ 128 := by exact_mod_cast (card_filter_le ..).trans_eq (card_fin 128)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at rest
  rw [split]; linarith
theorem tie_move (hP : Narrow P.bits) (h : Bounded x) :
    ∑ r, ((((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => Γ k - aim x k) r -
      (((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => Γ k - bar x k) r) ^ 2 ≤ 38 ^ 2 * (58 * 10 ^ 9) := by
  refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_))
    ((hP.2 fun k => 2 ^ 24 * (bar x k - aim x k)).trans (mul_le_mul_of_nonneg_left (gap_sq h) (by norm_num)))
  simp only [mulVec, dotProduct, Matrix.smul_apply, Public.columns, smul_eq_mul, ← sum_sub_distrib]
  exact congrArg (· ^ 2) (sum_congr rfl fun k _ => by ring)

/-! ## The chain -/
variable (P x) in
/-- The draws that follow Γ. -/
def after (new : Bool) (y : (Place → ℤ) × Gamma) : PMF Tuple := do
  let m ← maskedThird P (((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => y.2 k - (if new then bar x else aim x) k)
    fun d => if new then sumAt P d else sumOn P x y.2 d
  let z ← indep fun r => gauss thirdWidth (if new then 0 else thirdOn P x y.2 r)
  pure { opened := y.1, gamma := y.2, e := m.e, second := m.second, third := z, shown := m.shown, sums := m.sums }
theorem staged_old : staged P x false = roundedAt (fun p => x p) (aim x) >>= after P x false := rfl
theorem staged_new : staged P x true = roundedAt 0 (bar x) >>= after P x true := rfl
theorem upTo (h : Bounded x) :
    renyi 640 (roundedAt (fun p => x p) (aim x)) (roundedAt 0 (bar x)) ≤ cost (1 / 10 ^ 7 + (58 / 10 ^ 7 + 1 / 10 ^ 9)) := by
  have w := Widths.wide_sq
  have g := Widths.gammaWidth_sq
  have h1 := at_int (s := wide) (c := 1 / 10 ^ 7) (by rintro e; norm_num [e] at w) x 0 (by
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero]; linarith [opened_sq h])
  simp only [Pi.zero_apply, Int.cast_zero] at h1
  refine step h1 fun o => same fun coin => last (at_real (by linarith [Widths.gammaWidth_mem.1]) (by simp) _ _ ?_)
  have e (k) : (aim x k + offset o coin k - (bar x k + offset o coin k)) ^ 2 = (2 ^ 24 * (bar x k - aim x k)) ^ 2 / 2 ^ 48 := by
    ring
  simp only [e, ← sum_div]
  exact (div_le_div_of_nonneg_right (gap_sq h) (by positivity)).trans (by linarith)
theorem fromThere (hM : Moves) (hP : Narrow P.bits) (h : Bounded x) (y : (Place → ℤ) × Gamma) (hΓ : Rounds x y.2) :
    renyi 640 (after P x false y) (after P x true y) ≤ cost (12 / 10 ^ 7 + 1 / 10 ^ 9 + 2417 / 10 ^ 7 + 120 / 10 ^ 7) := by
  have w := Widths.wide_sq
  have t := Widths.tieWidth_sq
  have z := Widths.thirdWidth_sq
  have s := Widths.restWide_sq
  have h1 := at_real (s := tieWidth) (c := 12 / 10 ^ 7) (by linarith [Widths.tieWidth_mem.1]) (by simp) _ _
    ((tie_move (Γ := y.2) hP h).trans (by linarith))
  have h2 := at_int (s := √(wide ^ 2 - 2 ^ 68)) (c := 2417 / 10 ^ 7) (by rintro e; rw [e] at s; linarith)
    (sumOn P x y.2) (sumAt P) (by
      have : ∑ d, ((sumOn P x y.2 d : ℝ) - sumAt P d) ^ 2 ≤ 2140 * 10 ^ 15 := by exact_mod_cast hM P x _ h hΓ
      rw [s]; linarith)
  have h3 := at_int (s := thirdWidth) (c := 120 / 10 ^ 7) (by rintro e; norm_num [e] at z) (thirdOn P x y.2) 0 (by
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero]; linarith [third_move hP h hΓ])
  simp only [Pi.zero_apply, Int.cast_zero] at h3
  exact step (same fun _ => same fun _ => same fun _ => same fun _ => step h1 fun _ => last h2) fun _ => last h3
theorem budget : (2609 / 10 ^ 7 : ℝ) ≤ 2 ^ (-11.89 : ℝ) := by
  have l := Real.log_two_gt_d9
  rw [show (-11.89 : ℝ) = (-12 : ℤ) + 0.11 by norm_num, Real.rpow_add two_pos, Real.rpow_intCast, Real.rpow_def_of_pos two_pos]
  have := Real.add_one_le_exp (Real.log 2 * 0.11)
  norm_num at this ⊢
  linarith
end Shift
open Shift

/-- The centres move to those of the reduction at a Rényi cost of order 640. The law in the middle draws as Game 6 up to Γ,
and after it as Game 6 if Γ is near w a and as Game 7 if not. -/
theorem shifts (hM : Moves) : Shifts := fun P x φ hP h h1 h0 => by
  let middle := roundedAt (fun p => x p) (aim x) >>= fun y => if Rounds x y.2 then after P x false y else after P x true y
  have near : mean (staged P x false) φ ≤ mean middle φ := by
    rw [staged_old, mean_bind', mean_bind']
    refine mean_mono _ fun y _ => ?_
    split_ifs with hy
    · rfl
    · rw [after, mean_bind']
      refine (mean_mono _ fun m _ => ?_).trans ((mean_const _ 0).trans_le zero_le)
      rw [mean_bind']
      refine (mean_mono _ fun z _ => ?_).trans_eq (mean_const _ 0)
      rw [mean_pure']
      exact le_of_eq (by_contra fun e => hy (h0 _ e))
  have far : renyi 640 middle (staged P x true) ≤ cost (2 ^ (-11.89 : ℝ)) := by
    rw [staged_new]
    refine (Shift.step (c' := 12 / 10 ^ 7 + 1 / 10 ^ 9 + 2417 / 10 ^ 7 + 120 / 10 ^ 7) (upTo h) fun y => ?_).trans
      (cost_mono (le_trans (by norm_num) budget))
    split_ifs with hy
    · exact fromThere hM hP h y hy
    · rw [renyi_self order]; exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by norm_num))
  refine near.trans ((mean_le_renyi order (ne_top_of_le_ne_top ENNReal.ofReal_ne_top far) h1).trans ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (1 - 640⁻¹ : ℝ) = 639 / 640 by norm_num]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow far (by norm_num)).trans_eq ?_) _
  rw [cost, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    ← Real.exp_mul]
  congr 2; ring
end Graupel.Keygen.Whole
