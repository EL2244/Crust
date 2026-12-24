import Graupel.Proof.NoiseSlotWitOrder
import Graupel.Witness.Correct
open Common Graupel.Rejection
/-! # Graupel: eight elements whose read-out shows the seven nonces of a block -/
noncomputable section
namespace Graupel.Luck.Every
open Classical Finset Real Graupel.Proof.Rows Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel (RQ)
open Graupel (Within)
set_option maxRecDepth 100000

theorem nearest_near (z : ℤ) : |z - P4 * nearestP4 z| ≤ P4 := by
  have t : ((P4 : ℕ) : ℤ) = 349707832321 := by decide +kernel
  rw [nearestP4, t, abs_le]; omega
theorem inverse_maps : ∀ a l : Fin 4, ∑ i, zeta5Mul (fourthPower tp) (Pi.single a 1) i * zeta5Mul (fourthPower tpBar) (Pi.single i 1) l =
    if a = l then (P4 : ℤ) else 0 := by decide +kernel
theorem small_map : ∀ a : Fin 4, ∑ i, |zeta5Mul (fourthPower tp) (Pi.single a 1) i| ≤ 2 ^ 23 := by decide +kernel
/-- A vector reduced modulo the fourth power of the plaintext modulus is short. -/
theorem shortened (y : Zeta5) (a : Fin 4) :
    |(y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)) a| ≤ 2 ^ 23 := by
  have pos : (0 : ℤ) < P4 := by decide +kernel
  have back : P4 * y a = ∑ i, zeta5Mul (fourthPower tp) (Pi.single a 1) i * acrossMul (fourthPower tpBar) y i := by
    simp only [acrossMul, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, inverse_maps, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  refine le_of_mul_le_mul_left ?_ pos
  rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, Pi.sub_apply, mul_sub, back, acrossMul, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans
    ((mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (small_map a) pos.le)))
  rw [mul_left_comm, ← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (nearest_near _) (abs_nonneg _)
theorem weights_le (k j t a) : |xWeights k j t a| ≤ 2 ^ 23 := shortened _ a
theorem exists_plain (v : RingSk) : ∃ m, (P4 : RingSk) ∣ cof * v + Q * RingSk.element m := by
  obtain ⟨m, hm⟩ := elt_surjective (-(cof * v) * inverseMod Q P4)
  have one := inverse_spec (n := Q) (p := P4) (by decide +kernel) (by decide +kernel)
  have : (P4 : RingSk) ∣ 1 - Q * inverseMod Q P4 := (cut_zero_iff ..).1 (by rw [map_sub, one, map_one, sub_self])
  exact ⟨m, hm ▸ (this.mul_left (cof * v)).trans (dvd_of_eq (by ring))⟩
/-- The plaintext m, scaled to the modulus and rounded, shows its values within 2 ^ (-135). -/
theorem aims_rounded {W : Weights} (hW : ∀ t a, |W t a| ≤ 2 ^ 23) (m : Parts) (i : Fin 256) {x : ℤ}
    (h : weigh W m i ≡ x [ZMOD P4]) : ∃ e : ℝ, |e| ≤ 1 / 2 ^ 135 ∧
      EqModOne (weigh W (fun a k => nearestP4 (Q * m a k)) i : ℤ) (x / P4 + e) := by
  let ρ : Parts := fun a k => P4 * nearestP4 (Q * m a k) - Q * m a k
  have split : P4 * weigh W (fun a k => nearestP4 (Q * m a k)) i = Q * weigh W m i + weigh W ρ i := by
    simp only [weigh, mul_sum, ← sum_add_distrib, ρ]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have size : |weigh W ρ i| ≤ 240 * (2 ^ 23 * P4) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (60 * (2 ^ 23 * P4 : ℤ)) fun a _ => (abs_sum_le_sum_abs ..).trans
      ((sum_le_card_nsmul _ _ (2 ^ 23 * P4 : ℤ) fun t _ => (abs_mul ..).trans_le (mul_le_mul (hW t a)
        ((abs_sub_comm ..).trans_le (nearest_near _)) (abs_nonneg _) (by positivity))).trans_eq (by simp))).trans_eq ?_)
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
  obtain ⟨z, hz⟩ := h.dvd
  have t : (0 : ℝ) < P4 := by norm_num
  refine ⟨weigh W ρ i / (P4 * Q), ?_, (aims_int _).shift z ?_⟩
  · have big : (2 : ℝ) ^ 166 ≤ Q := by exact_mod_cast (by decide +kernel : 2 ^ 166 ≤ Q)
    have : |(weigh W ρ i : ℝ)| ≤ 240 * (2 ^ 23 * P4) := by
      have := (Int.cast_le (R := ℝ)).2 size
      rw [Int.cast_abs] at this
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using this
    rw [abs_div, abs_of_pos (mul_pos t q6_pos), div_le_div_iff₀ (mul_pos t q6_pos) (by positivity)]
    nlinarith
  · have e₁ : (x : ℝ) = weigh W m i + P4 * z := by rw [eq_add_of_sub_eq' hz, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have e₂ : (weigh W ρ i : ℝ) = P4 * weigh W (fun a k => nearestP4 (Q * m a k)) i - Q * weigh W m i := by
      have := congrArg (Int.cast (R := ℝ)) (eq_sub_of_add_eq' split.symm)
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
    rw [e₁, e₂]; field_simp [q6_pos.ne']; ring
theorem shows_nonces (x : SkSecret) (α : Streams) : ∃ Y : Fin 8 → RQ, ∀ k,
    let r := scaledNonce (nonce (generate (seedOf x) α) k)
    Within (readNonce k Y) (Fin.append r.1 r.2 · / q) (2 ^ (-121.5 : ℝ)) := by
  obtain ⟨C, fits⟩ : Slots.Chosen := Slots.chosen
  obtain ⟨vs, clear⟩ := (Slots.Wit.solved C α).2.2.2.2 x.2 0
  have yields := Evaluator.computes C fits _ lowBand bandDamping α x 0 vs
  choose m hm using fun g : ℕ => exists_plain (vs (outputs.x g))
  let y (g : Fin 8) : Coefficients := fun k => nearestP4 (Q * m (g / 4) (.ofNat 4 g) k)
  refine ⟨fun g => ringElement (y g), fun k => ?_⟩
  have parts (s : ℕ) (lt : s < 2) : (fun a : Fin 4 => y (.ofNat 8 (4 * s + a))) = fun a k => nearestP4 (Q * m s a k) := by
    funext a; interval_cases s <;> fin_cases a <;> rfl
  choose e small aims using fun (j : Fin 11) i => aims_rounded (weights_le k j) (m (nonceSource k j).1) i
    ((yields k clear).1 j _ (hm _) i trivial)
  refine Eq.mp (congrArg (Within _ · _) (lifted_eq (generate (seedOf x) α) k).symm)
    ⟨fun i => e ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩, ?_, fun i => ?_⟩
  · refine (sum_le_card_nsmul _ _ ((1 / 2 ^ 135) ^ 2) fun i _ => sq_le_sq' (abs_le.1 (small _ _)).1 (abs_le.1 (small _ _)).2).trans ?_
    rw [← rpow_natCast (2 ^ (-121.5 : ℝ)), ← rpow_mul zero_le_two, show (-121.5 : ℝ) * (2 : ℕ) = -(243 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]
    norm_num
  · rw [read_eq, parts _ (source_lt k _)]
    exact aims ..
end Graupel.Luck.Every
