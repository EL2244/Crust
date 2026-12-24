import PackedResponses.Proof.Masses
import PackedResponses.Proof.Second
/-! # Lemma 1 -/
noncomputable section
namespace PackedResponses.Proof
open Classical Real Finset Matrix Common Common.Gauss
open scoped ENNReal

/-- The bounds on the masses in numbers. -/
theorem numbers {C P d e v : ℝ} {a b : ℕ} (ha : (a : ℝ) = 1280) (hb : (b : ℝ) = 1536) {ι : Type} [Fintype ι] {Z : ℝ≥0∞} {K : ι → ℝ≥0∞}
    (C0 : 0 < C) (P0 : 0 < P) (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 200) (e0 : 0 ≤ e) (e1 : e ≤ 2.9291 / 2 ^ 54) (v0 : 0 ≤ v)
    (v1 : v ≤ 4.29 / 2 ^ 108) (z1 : .ofReal (C * (1 - d) ^ (a + b)) ≤ Z) (z2 : Z ≤ .ofReal (C * (1 + d) ^ (a + b)))
    (k : ∀ m, .ofReal (C / P * (1 - e) ^ a * (1 - d) ^ b) ≤ K m ∧ K m ≤ .ofReal (C / P * (1 + e) ^ a * (1 + d) ^ b))
    (k3 : ∑ m, K m ^ 2 ≤ .ofReal (C ^ 2 / P * (1 + v) ^ a * (1 + d) ^ (2 * b))) : (Z ≠ 0 ∧ Z ≠ ⊤) ∧
    (∀ m, |P * (K m / Z).toReal - 1| ≤ 0.9154 / 2 ^ 42) ∧ (∑ m, (P * (K m / Z).toReal) ^ 2) / P ≤ 1 + 1.341 / 2 ^ 96 := by
  have zt : Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top z2
  have kt m := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k m).2
  replace z1 := (ENNReal.ofReal_le_iff_le_toReal zt).1 z1
  replace z2 := ENNReal.toReal_le_of_le_ofReal (by positivity) z2
  have k1 m := (ENNReal.ofReal_le_iff_le_toReal (kt m)).1 (k m).1
  have k2 m := ENNReal.toReal_le_of_le_ofReal (by positivity) (k m).2
  replace k3 := ENNReal.toReal_le_of_le_ofReal (by positivity) k3
  rw [ENNReal.toReal_sum fun m _ => ENNReal.pow_ne_top (kt m)] at k3
  simp only [ENNReal.toReal_pow, ENNReal.toReal_div] at k3 ⊢
  have up (N : ℕ) (hN : (N : ℝ) ≤ 4096) : (1 + d) ^ N ≤ 1 + 1 / 2 ^ 180 := by
    have h1 : N * d ≤ 4096 * (1 / 2 ^ 200) := mul_le_mul hN d1 d0 (by norm_num)
    have h0 : 0 ≤ N * d := by positivity
    have := pow_up N d0 (by linarith)
    generalize (1 + d) ^ N = A at *
    generalize N * d = x at *
    nlinarith
  have down (N : ℕ) (hN : (N : ℝ) ≤ 4096) : 1 - 1 / 2 ^ 180 ≤ (1 - d) ^ N := by
    have h1 : N * d ≤ 4096 * (1 / 2 ^ 200) := mul_le_mul hN d1 d0 (by norm_num)
    linarith [pow_down N (show d ≤ 1 by linarith)]
  have up' : (1 + e) ^ a ≤ 1 + 0.91535 / 2 ^ 42 := by
    have := pow_up a e0 (by rw [ha]; linarith)
    rw [ha] at this; nlinarith
  have down' : 1 - 0.91535 / 2 ^ 42 ≤ (1 - e) ^ a := by
    have := pow_down a (show e ≤ 1 by linarith)
    rw [ha] at this; linarith
  have upv : (1 + v) ^ a ≤ 1 + 1.3407 / 2 ^ 96 := by
    have := pow_up a v0 (by rw [ha]; linarith)
    rw [ha] at this; nlinarith
  have u1 := up (a + b) (by push_cast; linarith); have u2 := up b (by linarith); have u3 := up (2 * b) (by push_cast; linarith)
  have l1 := down (a + b) (by push_cast; linarith); have l2 := down b (by linarith)
  have zl : C * (1 - 1 / 2 ^ 180) ≤ Z.toReal := le_trans (by gcongr) z1
  have zu : Z.toReal ≤ C * (1 + 1 / 2 ^ 180) := z2.trans (by gcongr)
  have z0 : 0 < Z.toReal := lt_of_lt_of_le (by positivity) zl
  refine ⟨⟨fun e => by simp [e] at z0, zt⟩, fun m => ?_, ?_⟩
  · have lo : C / P * (1 - 0.91535 / 2 ^ 42) * (1 - 1 / 2 ^ 180) ≤ (K m).toReal :=
      le_trans (mul_le_mul (by gcongr) l2 (by norm_num) (mul_nonneg (by positivity) (by linarith))) (k1 m)
    have hi : (K m).toReal ≤ C / P * (1 + 0.91535 / 2 ^ 42) * (1 + 1 / 2 ^ 180) := (k2 m).trans (by gcongr)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at lo hi
    rw [div_le_iff₀' P0] at lo; rw [le_div_iff₀' P0] at hi
    rw [← mul_div_assoc, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ z0, div_le_iff₀ z0]
    constructor <;> linarith
  · have hi : ∑ m, (K m).toReal ^ 2 ≤ C ^ 2 / P * (1 + 1.3407 / 2 ^ 96) * (1 + 1 / 2 ^ 180) := k3.trans (by gcongr)
    simp only [mul_pow, div_pow, ← mul_sum, ← sum_div]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' P0] at hi
    rw [sq P, mul_assoc, mul_div_cancel_left₀ _ P0.ne', ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : (C * (1 - 1 / 2 ^ 180)) ^ 2 ≤ Z.toReal ^ 2 := by gcongr
    nlinarith [sq_nonneg C]

variable {p : ℕ} [NeZero p] {S : Matrix Place Place ℝ} (u : Place → ℝ)
theorem class_facts (hp : 3 ≤ p) (W : Wide p S) : (tsum (weight S u) ≠ 0 ∧ tsum (weight S u) ≠ ⊤) ∧
    (∀ m, |classMass p S u m - 1| ≤ 0.9154 / 2 ^ 42) ∧ (∑ m, (classMass p S u m - 1) ^ 2) / (p : ℝ) ^ 1280 ≤ 1.341 / 2 ^ 96 := by
  obtain ⟨s, u', c, w1, w2, t⟩ := form (by norm_num) (by positivity) W.1 W.2 u
  replace t y : weight S u y = tri s u' (joined _ _ y) := t y
  obtain ⟨C, C0, ⟨z1, z2⟩, k, k3⟩ := masses hp c w1 w2
  have eZ : mass (fun _ _ => ()) s u' (fun _ => ()) = tsum (weight S u) := by
    rw [mass, ← (joined _ _).tsum_eq]; exact tsum_congr fun y => by rw [t, if_pos fun _ => rfl]
  have eK m : mass (cls p) s u' (Fin.append m 0) = ∑' y, if res p y.1 = m then weight S u y else 0 := by
    rw [mass, ← (joined _ _).tsum_eq]
    refine tsum_congr fun y => if_congr ⟨fun h => funext fun j => ?_, fun h i => ?_⟩ (t y).symm rfl
    · simpa only [cls, Fin.addCases_left, Fin.append_left, joined_left, res] using h (Fin.castAdd _ j)
    · cases i using Fin.addCases with
      | left j => simpa only [cls, Fin.addCases_left, Fin.append_left, joined_left, res] using congrFun h j
      | right j => simp only [cls, Fin.addCases_right, Fin.append_right, Pi.zero_apply]
  rw [eZ] at z1 z2
  simp only [eK] at k k3
  have P0 : (0 : ℝ) < (p : ℝ) ^ (5 * 256) := pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _
  have b0 := bee_pos 1.37
  have b2 : bee 1.37 ^ 2 ≤ (1.4645 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ b0.le bee_le 2
  have b4 : bee 1.37 ^ 4 ≤ (1.4645 / 2 ^ 54) ^ 4 := pow_le_pow_left₀ b0.le bee_le 4
  rw [add_assoc] at k3
  obtain ⟨ok, a, b⟩ := numbers (by norm_num) (by norm_num) C0 P0 (delta_nonneg _) delta_wide (delta_nonneg _) delta_le
    (by positivity) (by linarith) z1 z2 k k3
  have eY m : classMass p S u m = (p : ℝ) ^ (5 * 256) *
      ((∑' y, if res p y.1 = m then weight S u y else 0) / tsum (weight S u)).toReal := by
    rw [classMass, PMF.toOuterMeasure_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine congrArg (fun x : ℝ≥0∞ => (p : ℝ) ^ 1280 * x.toReal) (tsum_congr fun y => ?_)
    rw [plain, dif_pos ok, Set.indicator_apply, PMF.normalize_apply]
    simp only [Set.mem_setOf_eq, ite_mul, zero_mul]
  have total : ∑ m, classMass p S u m = (p : ℝ) ^ 1280 := by
    simp only [classMass, ← mul_sum, ← mean_ind]
    rw [← ENNReal.toReal_sum fun m _ => mean_ind_ne_top _ _, ← mean_sum, mean_congr _ (g' := fun _ => 1) fun y _ => by
      rw [sum_eq_single (res p y.1) (fun m _ h => ind_neg h.symm) (by simp), ind_pos rfl]]
    simp
  refine ⟨ok, fun m => eY m ▸ a m, ?_⟩
  simp only [← eY] at b
  have card : (Fintype.card (Vec 5 (ZMod p)) : ℝ) = (p : ℝ) ^ 1280 := by simp [ZMod.card]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_one, ← mul_sum, total, one_pow, sum_const, card_univ, nsmul_eq_mul, card]
  rw [add_div, sub_div, mul_div_assoc, div_self P0.ne']
  linarith

theorem event_toReal (m : Vec 5 (ZMod p)) :
    (plain S u).toOuterMeasure {y | res p y.1 = m} = .ofReal (classMass p S u m / (p : ℝ) ^ 1280) := by
  rw [classMass, mul_div_cancel_left₀ _ (by have := NeZero.pos p; positivity), ENNReal.ofReal_toReal (event_ne_top _ _)]
theorem classed_apply (pos : ∀ m, 0 < classMass p S u m) (y : Pair) :
    classed p S u y = plain S u y * .ofReal (1 / classMass p S u (res p y.1)) := by
  have P0 : (0 : ℝ) < (p : ℝ) ^ 1280 := by have := NeZero.pos p; positivity
  have ne m : (plain S u).toOuterMeasure {y | res p y.1 = m} ≠ 0 := by
    rw [event_toReal]; simpa using div_pos (pos m) P0
  rw [classed, PMF.bind_apply, tsum_eq_single (res p y.1) fun m h => by rw [onClass, given_apply (ne m), if_neg h.symm]; simp,
    onClass, given_apply (ne _), if_pos rfl, event_toReal, unif_apply, ← ENNReal.ofReal_inv_of_pos (div_pos (pos _) P0),
    mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
    ← ENNReal.ofReal_mul (by positivity), show (Fintype.card (Vec 5 (ZMod p)) : ℝ) = (p : ℝ) ^ 1280 by simp [ZMod.card]]
  congr 2
  rw [inv_div, ← mul_div_assoc, inv_mul_cancel₀ P0.ne']

theorem classLemma : ClassLemma := by
  intro p _ hp S u W
  obtain ⟨ok, a, b⟩ := class_facts u hp W
  have P0 : (0 : ℝ) < (p : ℝ) ^ 1280 := by have := NeZero.pos p; positivity
  have lo m : 1 - 0.9154 / 2 ^ 42 ≤ classMass p S u m := by linarith [(abs_le.1 (a m)).1]
  have pos m : 0 < classMass p S u m := lt_of_lt_of_le (by norm_num) (lo m)
  have inv m : |1 / classMass p S u m - 1| ≤ 0.9155 / 2 ^ 42 := by
    rw [div_sub_one (pos m).ne', abs_div, abs_of_pos (pos m), abs_sub_comm, div_le_iff₀ (pos m)]
    linarith [a m, lo m]
  have app := classed_apply u pos
  refine ⟨ok, fun m => (a m).trans_lt (lt_of_lt_of_le (by norm_num) le_421.1), b.trans_lt (lt_of_lt_of_le (by norm_num) le_9557),
    fun E => ?_, fun g γ hg γ0 hγ => ?_⟩
  · have cmp (c : ℝ) : .ofReal c * (plain S u).toOuterMeasure E = ∑' y, E.indicator (fun y => plain S u y * .ofReal c) y := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by by_cases h : y ∈ E <;> simp [h, mul_comm]
    have up : (classed p S u).toOuterMeasure E ≤ .ofReal (1 + 0.9155 / 2 ^ 42) * (plain S u).toOuterMeasure E := by
      rw [cmp, PMF.toOuterMeasure_apply]
      exact ENNReal.tsum_le_tsum fun y => Set.indicator_le_indicator (app y ▸ mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (inv (res p y.1))).2])) _)
    have down : .ofReal (1 - 0.9155 / 2 ^ 42) * (plain S u).toOuterMeasure E ≤ (classed p S u).toOuterMeasure E := by
      rw [cmp, PMF.toOuterMeasure_apply]
      exact ENNReal.tsum_le_tsum fun y => Set.indicator_le_indicator (app y ▸ mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (inv (res p y.1))).1])) _)
    have up := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top _ _)) up
    have down := ENNReal.toReal_mono (event_ne_top _ _) down
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at up down
    have := le_421.1
    have b0 := ENNReal.toReal_nonneg (a := (plain S u).toOuterMeasure E)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have sq : mean (plain S u) (fun y => .ofReal ((1 / classMass p S u (res p y.1) - 1) ^ 2)) ≤ .ofReal (1.3411 / 2 ^ 96) := by
      rw [← mean_map (plain S u) (fun y => res p y.1) fun m => .ofReal ((1 / classMass p S u m - 1) ^ 2), mean, tsum_fintype]
      calc _ ≤ ∑ m, ENNReal.ofReal ((classMass p S u m - 1) ^ 2 / (p : ℝ) ^ 1280 * 1.00001) := sum_le_sum fun m _ => by
              rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
              rw [show (fun y : Pair => res p y.1) ⁻¹' {m} = {y | res p y.1 = m} from rfl, event_toReal,
                ← ENNReal.ofReal_mul (div_pos (pos m) P0).le]
              refine ENNReal.ofReal_le_ofReal ?_
              have h0 := pos m; have h1 := lo m
              generalize classMass p S u m = Y at h0 h1
              generalize (p : ℝ) ^ 1280 = P at P0
              rw [show Y / P * (1 / Y - 1) ^ 2 = (Y - 1) ^ 2 / P * (1 / Y) by field_simp; ring]
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) P0.le)
              rw [div_le_iff₀ h0]; linarith
        _ ≤ _ := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (div_nonneg (sq_nonneg _) P0.le) (by norm_num),
                ← sum_mul, ← sum_div]
              exact ENNReal.ofReal_le_ofReal (by linarith)
    have := renyi_kept (N := 2 ^ 14) (by norm_num) app (fun y => inv _) (by norm_num) (by norm_num) sq hg γ0 hγ
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
    rw [add_comm, add_le_add_iff_right, cost, ← mul_div_assoc _ _ γ, ← mul_div_assoc _ _ γ, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ γ0.le
    linarith [le_825.1]
end PackedResponses.Proof
