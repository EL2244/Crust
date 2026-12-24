import Graupel.LockHides.Witness.Claims
import Graupel.LockHides.Proof.Rows
/-! # The controls that read no game -/
noncomputable section
namespace Graupel.Lock.Witness
open Classical Function Common Real
open scoped ENNReal

theorem ternaryLaw : Ternary := by
  have e (z : ℤ) : ternary z = ∑ b : Bool × Bool, if z = (b.1.toNat : ℤ) - b.2.toNat then 4⁻¹ else 0 := by
    rw [ternary, PMF.map_apply, tsum_fintype]; simp
  have half : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp [e, Fintype.sum_prod_type, half]
theorem lead_of {d : ℤ} {c n : ℕ} (h : d = (c * P ^ n : ℕ)) (c0 : c ≠ 0) (cp : ¬ P ∣ c) (b) :
    lead d b = some (.ofNat 5 (3 - n)) := by
  have pn : P ^ n ≠ 0 := pow_ne_zero _ (by decide)
  rw [lead, if_pos (h ▸ Nat.cast_ne_zero.2 (mul_ne_zero c0 pn)), h, padicValInt.of_nat, padicValNat.mul c0 pn,
    padicValNat.eq_zero_of_not_dvd cp, padicValNat.prime_pow, zero_add]
theorem unnamed : Unnamed := by
  refine ⟨fun u u' ⟨f, h⟩ => ?_, fun m m4 => ?_⟩
  · have a := h 0 0; have b := h 0 1; have c := h 1 0
    by_cases z : u = 0
    · exact zero_ne_one (congrFun (congrFun (congrFun (by simpa [z] using c.1 : (0 : LockMatrix) = 1) 0) 0) 0)
    have : f 0 1 = 0 := (smul_eq_zero_iff_right z).1 b.1
    exact zero_ne_one (congrFun (congrFun (congrFun (by simpa [this] using b.2 : (0 : LockMatrix) = 1) 0) 0) 0)
  have lt : m.val ≤ 3 ∧ Fin.ofNat 5 (3 - (3 - m.val)) = m := by revert m; decide
  have room : P ^ (3 - m.val) ≤ P ^ 3 := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  let a : Picked := ⟨0, ⟨2 * P ^ (3 - m.val), lt_of_le_of_lt (Nat.mul_le_mul_left 2 room) (by decide)⟩, fun _ => true⟩
  let l₁ : Fin P4 := ⟨P ^ (3 - m.val), lt_of_le_of_lt room (by decide)⟩
  have g₁ : a.delta l₁ = (1 * P ^ (3 - m.val) : ℕ) := by simp only [Picked.delta, a, l₁]; push_cast; ring
  have g₂ : a.delta bottom = (2 * P ^ (3 - m.val) : ℕ) := sub_zero _
  have value (c : ℕ) : share m (c * P ^ (3 - m.val) : ℕ) 0 = c / P := by
    have : (P : ℝ) ^ 4 = P ^ m.val * P ^ (3 - m.val) * P := by rw [← pow_add, ← pow_succ, Nat.add_sub_cancel' lt.1]
    rw [share, if_neg m4, tt_eq, this]; push_cast; have := p_ne; field_simp
  have cast : (fun k => ((Pi.single (finProdFinEquiv (0, 0)) 1 : LockSecret) k : ZP)) = Pi.single (finProdFinEquiv (0, 0)) 1 :=
    funext fun k => by simp [Pi.single_apply]
  refine ⟨a, l₁, bottom, fun _ _ _ _ => 1, fun _ => Pi.single (finProdFinEquiv (0, 0)) 1, 0,
    (lead_of g₁ (by decide) (by decide) _).trans (congrArg _ lt.2), (lead_of g₂ (by decide) (by decide) _).trans (congrArg _ lt.2),
    ?_, ?_⟩ <;> simp only [mask_sub, product, dot_single, cast, g₁, g₂, show ∀ l', a.rejected l' = 0 from fun _ => rfl, value,
      show (1 : ZP).valMinAbs = 1 from rfl, show (1 : ZP).val = 1 from rfl]
  · exact ⟨0, by simp⟩
  · exact not_whole (by norm_num [P]) (by norm_num [P])
theorem theta_le {s : ℝ} (hs : 1 ≤ s) (c : ℝ) : Gauss.theta s c ≤ 2.6 * s := by
  have d : Gauss.delta 1 ≤ 2 ^ (-(27 : ℝ)) := by
    have := Gauss.pi_sq_gt; have := Real.log_two_lt_d9
    apply Gauss.delta_le_rpow (by norm_num) <;> nlinarith
  have d' : (2 : ℝ) ^ (-(27 : ℝ)) ≤ 1 / 100 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have r : √(2 * π) ≤ 2.51 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have := (Gauss.theta_mem one_pos hs c).2
  have : s * √(2 * π) * (1 + Gauss.delta 1) ≤ s * 2.51 * (1 + 1 / 100) := by
    have := Gauss.delta_nonneg 1; gcongr; exact d.trans d'
  linarith
theorem gauss_ge {s c t : ℝ} (hs : 1 ≤ s) (x : ℤ) (h : (x - c) ^ 2 ≤ 2 * s ^ 2 * t) :
    .ofReal ((1 - t) / (2.6 * s)) ≤ gauss s c x := by
  rw [Gauss.gauss_apply (by linarith)]
  refine ENNReal.ofReal_le_ofReal (div_le_div₀ (Gauss.rho_pos ..).le ?_ (Gauss.theta_pos (by linarith) c) (theta_le hs c))
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [neg_div, ← sub_nonneg]
  have := (div_le_iff₀' (by positivity : 0 < 2 * s ^ 2)).2 h
  linarith
theorem le_bind {α β : Type} (P : PMF α) (f : α → PMF β) (a : α) (b : β) : P a * f a b ≤ P.bind f b :=
  (PMF.bind_apply ..).ge.trans' (ENNReal.le_tsum (f := fun a => P a * f a b) a)
theorem le_wireMod (rest V : ℝ) (y : ℤ) : noisy rest V y ≤ noisyMod rest V y := by
  rw [wireMod_eq]
  exact le_trans (by simp) (le_bind (noisy rest V) (PMF.pure ∘ Int.cast) y (y : Symbol))
theorem one_ge (N : ℕ) [NeZero N] : .ofReal (1 / 200) ≤ (noisyReal N 2 0).map Int.cast (1 : Symbol) := by
  rw [wrapped_eq, realError, PMF.bind_bind, PMF.bind_apply]
  refine (mean_const (unif (Fin N)) _).ge.trans (mean_mono _ fun r _ => ?_)
  have f0 : 0 ≤ gridPoint r := by unfold gridPoint; positivity
  have f1 : gridPoint r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast r.2.le) (by positivity)
  rw [PMF.bind_map]
  refine le_trans ?_ (le_bind _ _ 0 _)
  have a := gauss_ge (s := 1.5) (c := -gridPoint r) (t := 1 / 4) (by norm_num) 0 (by push_cast; nlinarith)
  have b := gauss_ge (s := 2) (c := 2 ^ 11 * (0 + (gridPoint r + (0 : ℤ)) / P)) (t := 1 / 2) (by norm_num) 1
    (by norm_num [P]; nlinarith)
  have c := le_wireMod 2 (0 + (gridPoint r + (0 : ℤ)) / P) 1
  rw [Int.cast_one] at c
  refine le_trans ?_ (mul_le_mul' a (b.trans c))
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem unif_wire (y : Symbol) : unif Symbol y = .ofReal (1 / 2048) := by
  rw [PMF.uniformOfFintype_apply, ZMod.card, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
theorem coarse : Coarse := fun h => by
  have a := le_bind (unif (Fin 1 × ZP)) (fun w => noisyMod 1 (0 + (gridPoint w.1 + w.2.val) / P)) (0, 0) 0
  have b := gauss_ge (s := 1) (c := 2 ^ 11 * (0 + (gridPoint (0 : Fin 1) + (0 : ZP).val) / P)) (t := 0) le_rfl 0
    (by simp [gridPoint])
  have c := le_wireMod 1 (0 + (gridPoint (0 : Fin 1) + (0 : ZP).val) / P) 0
  rw [Int.cast_zero] at c
  have e : unif (Fin 1 × ZP) (0, 0) = .ofReal (1 / 769) := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num [P]
  rw [h, unif_wire, e] at a
  have := (mul_le_mul_right (b.trans c) _).trans a
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
end Graupel.Lock.Witness
