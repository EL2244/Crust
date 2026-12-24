import Common.Hops.Proof.Renyi
/-! # Random oracles of two laws -/
noncomputable section
namespace Refine.Glaze.Play
open Classical Function Common Common.Hop Common.Hop.Moment
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

theorem one_le_ex {x : ℝ} (h : 0 ≤ x) : 1 ≤ ex x := by rw [← ex_zero]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem avg_const_mul {β : Type} (P : PMF β) (c : ℝ≥0∞) (y : β → ℝ≥0∞) : avg P (fun b => c * y b) = c * avg P y := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
/-- Each marked call costs the charge c. -/
theorem lazy_renyi {a c : ℝ} (ha : 1 < a) (hc : 0 ≤ c) {ν ν' : (z : Z) → PMF (V z)} {o : Z → Bool}
    (hm : ∀ z, moment a (ν' z) (ν z) 1 ≤ ex (c * (o z).toNat)) {φ : α → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) (p : Prog Z V α) :
    ∀ (n : ℕ) T, Law.Calls o p n → avg (lazy ν' p T) φ ≤ (ex (c * n / (a - 1)) * avg (lazy ν p T) φ) ^ (1 - a⁻¹) := by
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have i0 : 0 < a⁻¹ := inv_pos.2 (by linarith)
  have a1 : 0 < a - 1 := by linarith
  induction p with
  | ret b =>
    intro n T _
    rw [lazy, lazy, avg_pure]
    calc φ b = φ b ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ φ b ^ (1 - a⁻¹) := ENNReal.rpow_le_rpow_of_exponent_ge (hφ b) (by linarith)
      _ ≤ _ := ENNReal.rpow_le_rpow (le_mul_of_one_le_left' (one_le_ex (by positivity))) (by linarith)
  | draw d k ih =>
    intro n T h
    rw [lazy, lazy, avg_bind, avg_bind]
    exact ((avg_mono_on fun b hb => ih b n T (h b hb)).trans (jensen d _ (by linarith) (by linarith))).trans (le_of_eq (by rw [avg_const_mul]; rfl))
  | ask z k ih =>
    intro n T h
    have e : (n : ℝ) = (o z).toNat + (n - (o z).toNat : ℕ) := by rw [← Nat.cast_add, Nat.add_sub_cancel' h.1]
    rw [lazy, lazy]
    cases T z with
    | some v =>
      refine (ih v _ T (h.2 v)).trans (ENNReal.rpow_le_rpow (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _) (by linarith))
      gcongr; exact Nat.sub_le _ _
    | none =>
      dsimp only
      rw [avg_bind, avg_bind]
      refine (step_le ha (ν' z) (ν z) (fun _ => c * (o z).toNat) ?_ _ _ fun v _ => ih v _ _ (h.2 v)).trans (le_of_eq ?_)
      · rw [moment_const]
        exact (mul_le_mul_left (hm z) _).trans (by rw [← ex_add, add_neg_cancel, ex_zero])
      · congr 1
        rw [avg_const_mul, avg_const_mul, ← mul_assoc, ← ex_add]
        congr 2
        conv_rhs => rw [e]
        ring

/-- A number of 80 bits modulo q. -/
def wide80 : PMF Fq := (unif (Fin (2 ^ 80))).map fun x => (x.val : Fq)
theorem map_unif {β γ : Type} [Fintype β] [Nonempty β] [DecidableEq γ] (f : β → γ) (v : γ) :
    (unif β).map f v = (Finset.univ.filter fun x => v = f x).card * (Fintype.card β : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
theorem sum_two {β : Type} [Fintype β] (P : β → Prop) [DecidablePred P] (x y : ℝ) (F : ℝ → ℝ) :
    ∑ v, F (if P v then x else y) = (Finset.univ.filter P).card * F x + (Finset.univ.filter fun v => ¬ P v).card * F y := by
  simp only [apply_ite F, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
theorem card_mod (n : ℕ) {r : ℕ} [NeZero r] (v : ZMod r) :
    (Finset.univ.filter fun x : Fin n => v = (x.val : ZMod r)).card = n / r + if v.val < n % r then 1 else 0 := by
  have := Nat.count_modEq_card n (r := r) (NeZero.pos r) v.val
  rw [Nat.mod_eq_of_lt (ZMod.val_lt v), Nat.count_eq_card_filter_range] at this
  rw [← this]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ e => Fin.ext e) fun b hb => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨x.isLt, by rw [hx, ZMod.val_natCast]; exact (Nat.mod_modEq _ _).symm⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).2 hb.2).trans (ZMod.natCast_zmod_val v) |>.symm, rfl⟩
theorem card_low {r : ℕ} [NeZero r] {k : ℕ} (h : k ≤ r) : (Finset.univ.filter fun v : ZMod r => v.val < k).card = k ∧
    (Finset.univ.filter fun v : ZMod r => ¬ v.val < k).card = r - k := by
  have cnt : (Finset.univ.filter fun v : ZMod r => v.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => by simpa using hv) (fun _ _ _ _ e => ZMod.val_injective _ e) fun b hb => ?_
    have : b < r := (Finset.mem_range.1 hb).trans_le h
    exact ⟨b, by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt this] using hb, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]⟩
  rw [Finset.card_range] at cnt
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod r))) fun v => v.val < k
  rw [cnt, Finset.card_univ, ZMod.card] at this
  exact ⟨cnt, by omega⟩
theorem wide80_apply (v : Fq) : wide80 v = ENNReal.ofReal ((1 + if v.val < 489402 then (7891015 / 2 ^ 80 : ℝ) else -489402 / 2 ^ 80) / 8380417) := by
  have card := card_mod (2 ^ 80) v
  rw [show 2 ^ 80 % q = 489402 by norm_num, show 2 ^ 80 / q = 144256045924042822 by norm_num] at card
  have e (k n : ℕ) (h : 0 < n) : (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (k / n) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast h), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
  rw [wide80, map_unif, card, Fintype.card_fin, e _ _ (by norm_num)]
  clear card e
  refine congrArg ENNReal.ofReal ?_
  split <;> norm_num
theorem power_le {a e : ℝ} (ha : 1 < a) (h14 : a ≤ 2 ^ 14) (he : |e| ≤ 1 / 2 ^ 57) : (1 + e) ^ a ≤ 1 + a * e + 0.5001 * (a * e) ^ 2 := by
  have e1 := abs_le.1 he
  have x1 : |a * e| ≤ 1 / 2 ^ 43 := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc a * |e| ≤ 2 ^ 14 * (1 / 2 ^ 57) := mul_le_mul h14 he (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have b := Real.exp_bound (x := a * e) (x1.trans (by norm_num)) (n := 3) (by norm_num)
  have s : |a * e| ^ 3 ≤ 1 / 2 ^ 43 * (a * e) ^ 2 := by rw [pow_succ', sq_abs]; exact mul_le_mul_of_nonneg_right x1 (sq_nonneg _)
  have := (abs_le.1 b).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
  calc (1 + e) ^ a ≤ Real.exp e ^ a := Real.rpow_le_rpow (by norm_num at e1; linarith [e1.1]) (by linarith [Real.add_one_le_exp e]) (by linarith)
    _ = Real.exp (a * e) := by rw [← Real.exp_mul, mul_comm]
    _ ≤ _ := by norm_num at this s ⊢; nlinarith [sq_nonneg (a * e)]
theorem moment_wide {a : ℝ} (ha : 1 < a) (h14 : a ≤ 2 ^ 14) : moment a wide80 (unif Fq) 1 ≤ ex (a ^ 2 / 2 ^ (108.8 : ℝ) / 1280) := by
  let ε (v : Fq) : ℝ := if v.val < 489402 then 7891015 / 2 ^ 80 else -489402 / 2 ^ 80
  have small (v) : |ε v| ≤ 1 / 2 ^ 57 := by unfold ε; split <;> rw [abs_le] <;> constructor <;> norm_num
  have pos (v) : 0 < 1 + ε v := by have := (abs_le.1 (small v)).1; norm_num at this; linarith
  have term (v : Fq) : wide80 v ^ a * unif Fq v ^ (1 - a) * 1 ≤ ENNReal.ofReal ((1 + a * ε v + 0.5001 * (a * ε v) ^ 2) / 8380417) := by
    have u : unif Fq v = ENNReal.ofReal (1 / 8380417) := by
      rw [PMF.uniformOfFintype_apply, ZMod.card, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num [q]
    rw [wide80_apply, u, mul_one, ENNReal.ofReal_rpow_of_pos (div_pos (pos v) (by norm_num)), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos (pos v) (by norm_num)).le _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (power_le ha h14 (small v)) (by norm_num)))
    rw [div_eq_mul_one_div, Real.mul_rpow (pos v).le (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one,
      ← div_eq_mul_one_div]
  obtain ⟨cnt, rest⟩ := card_low (r := q) (k := 489402) (by norm_num)
  have two : (2 : ℝ) ^ (108.8 : ℝ) ≤ 2 ^ 108 * 1.75 := by
    rw [show (108.8 : ℝ) = (108 : ℕ) + 0.8 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun v _ => div_nonneg ((Real.rpow_nonneg (pos v).le a).trans (power_le ha h14 (small v))) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
  rw [sum_two (fun v : Fq => v.val < 489402) _ _ fun e => (1 + a * e + 0.5001 * (a * e) ^ 2) / 8380417, cnt, rest]
  clear cnt rest term small pos
  have : a ^ 2 / (2 ^ 108 * 1.75) ≤ a ^ 2 / 2 ^ (108.8 : ℝ) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) two
  norm_num at this ⊢
  nlinarith [sq_nonneg a]

end Refine.Glaze.Play
