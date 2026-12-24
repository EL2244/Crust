import Sylvanite.Spec.Math.Protocol.Closed
import Sylvanite.Proof.Math.Protocol.Final
/-! The client bounds in closed form. -/
open ENNReal
namespace Sylvanite

theorem wideMax_le {P : Params} (h : 2 ^ num(fpBits) ≤ P.p) : 67 * Consts.wideMax P ≤ (2 ^ num(digestBits))⁻¹ := by
  have h1 : (P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast h)
  have h2 : ((2 : ℝ≥0∞) ^ num(64 * wideWords))⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  calc 67 * Consts.wideMax P ≤ 67 * ((2 ^ num(fpBits))⁻¹ + (2 ^ num(fpBits))⁻¹) := by unfold Consts.wideMax; gcongr
    _ = 134 * (2 ^ num(fpBits))⁻¹ := by ring
    _ ≤ 2 ^ num(fpBits - digestBits) * (2 ^ num(fpBits - digestBits) * 2 ^ num(digestBits))⁻¹ := by rw [← pow_add]; gcongr; norm_num
    _ = _ := by
      rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_mul]

theorem nat_le_sq (T : ℕ) : (T : ℝ≥0∞) ≤ T ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero T

/-- The terms for `k + x = 0` and for collisions of key ids. -/
theorem collide_le {w : ℝ≥0∞} (hw : 67 * w ≤ (2 ^ num(digestBits))⁻¹) {T₃ T : ℕ} (h : T₃ ≤ T) :
    (T₃ : ℝ≥0∞) * (T₃ / 2 ^ num(digestBits) + 3 * w + T₃ * (64 * w)) ≤ 2 * T ^ 2 / 2 ^ num(digestBits) :=
  calc (T₃ : ℝ≥0∞) * (T₃ / 2 ^ num(digestBits) + 3 * w + T₃ * (64 * w))
      ≤ T * (T / 2 ^ num(digestBits) + 3 * w + T * (64 * w)) := by gcongr
    _ = T ^ 2 * (2 ^ num(digestBits))⁻¹ + (T * (3 * w) + T ^ 2 * (64 * w)) := by rw [div_eq_mul_inv]; ring
    _ ≤ T ^ 2 * (2 ^ num(digestBits))⁻¹ + (T ^ 2 * (3 * w) + T ^ 2 * (64 * w)) := by gcongr; exact nat_le_sq T
    _ = T ^ 2 * (2 ^ num(digestBits))⁻¹ + T ^ 2 * (67 * w) := by ring
    _ ≤ T ^ 2 * (2 ^ num(digestBits))⁻¹ + T ^ 2 * (2 ^ num(digestBits))⁻¹ := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem div_116 {b : ℕ} (hb : b ≤ 116) : (2 : ℝ≥0∞) ^ (116 - b) / 2 ^ 116 = (2 ^ b)⁻¹ := by
  conv_lhs => rw [show (2 : ℝ≥0∞) ^ 116 = 2 ^ (116 - b) * 2 ^ b by
    rw [← pow_add, Nat.sub_add_cancel hb]]
  rw [div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem div_384 (a : ℕ) : (a : ℝ≥0∞) / 2 ^ 116 = (a * 2 ^ num(digestBits - 116) : ℕ) / 2 ^ num(digestBits) := by
  rw [show (2 : ℝ≥0∞) ^ num(digestBits) = 2 ^ 116 * 2 ^ num(digestBits - 116) by rw [← pow_add], Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

set_option exponentiation.threshold 500 in
/-- The sessions' share of the error. -/
theorem Suite.Tries.le {S : Suite} {zk u u₂ b qS T' T : ℕ} (hu : S.Tries u b) (hz : 116 ≤ zk)
    (hb : b ≤ 116) (h₂ : u₂ + 1 ≤ u) (hT' : T' ≤ T) (t4 : qS * S.P.blindTries ≤ T)
    (t5 : 2 ^ 38 * qS ≤ T) :
    qS * (S.tries (epsZkCl zk) (u₂ / 2 ^ 116) T' * (u / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits)))
      ≤ qS * (2 ^ b)⁻¹ + 7 * T ^ 2 / 2 ^ num(digestBits) := by
  set κ := S.tries (epsZkCl zk) (u₂ / 2 ^ 116) T'
  have hκ : κ ≤ S.P.blindTries := geo_le _ _
  have tt := Nat.le_self_pow two_ne_zero T
  have fin : κ * (u / 2 ^ 116) ≤ (2 ^ b)⁻¹ → qS * (κ * (u / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits)))
      ≤ qS * (2 ^ b)⁻¹ + 7 * T ^ 2 / 2 ^ num(digestBits) := fun a => by
    rw [mul_add, mul_add]
    gcongr ?_ + ?_
    · gcongr
    calc _ ≤ (qS : ℝ≥0∞) * (S.P.blindTries * ((4 * T + 3 : ℕ) / 2 ^ num(digestBits))) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_div_assoc]; gcongr ?_ / _
        have : qS * S.P.blindTries * (4 * T + 3) ≤ 7 * T ^ 2 := by nlinarith
        exact_mod_cast this
  rcases hu with hu | ⟨f, k, hf, h1, h2, h3, h4⟩
  · refine fin ?_
    rw [← div_116 hb, ← mul_div_assoc]; gcongr
    exact (mul_le_mul_left hκ _).trans (by exact_mod_cast hu)
  have hk : 1000 ≤ k := by nlinarith [Nat.zero_le (f * k)]
  have hu : u ≤ 2 ^ 100 := by
    have : 2 ^ (116 - b) ≤ 2 ^ 100 := Nat.pow_le_pow_right two_pos (by omega)
    nlinarith
  by_cases hT : T ≤ 2 ^ num(digestBits - 24)
  · have e : epsZkCl zk T' + u₂ / 2 ^ 116 ≤ 1 / 1000 := by
      have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ (1 : ℕ) / 2 ^ 116 := by
        rw [Nat.cast_one, one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
      calc epsZkCl zk T' + u₂ / 2 ^ 116
          ≤ ((1 : ℕ) : ℝ≥0∞) / 2 ^ 116 + (4 * T' + 3 : ℕ) / 2 ^ num(digestBits) + u₂ / 2 ^ 116 := by
            unfold epsZkCl; gcongr
        _ = ((1 * 2 ^ num(digestBits - 116) + (4 * T' + 3) + u₂ * 2 ^ num(digestBits - 116) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) := by
            rw [div_384 1, div_384 u₂, ← ENNReal.add_div, ← ENNReal.add_div]; norm_cast
        _ ≤ _ := by
            rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
              ENNReal.le_div_iff_mul_le (by simp) (by simp)]
            have : (1 * 2 ^ num(digestBits - 116) + (4 * T' + 3) + u₂ * 2 ^ num(digestBits - 116)) * 1000 ≤ 2 ^ num(digestBits) := by omega
            exact_mod_cast this
    have hκ' : κ ≤ k / 1000 := by
      refine (geo_mono (add_le_add (failMax_le hf (hT'.trans hT)) e) _).trans (geo_le_of ?_ _)
      rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), add_mul, one_mul,
        mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), ← ENNReal.mul_le_mul_iff_right
        (a := 1000) (by simp) (by simp), mul_add, ← mul_assoc,
        ENNReal.mul_div_cancel (by simp) (by simp)]
      exact_mod_cast (by omega : 1000 * 1000 + (f + 1) * k ≤ 1000 * k)
    refine fin ?_
    rw [← div_116 hb, ← mul_div_assoc]; gcongr
    refine (mul_le_mul_left hκ' _).trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by simp) (by simp), mul_comm _ (1000 : ℝ≥0∞)]
    exact_mod_cast h2
  · refine le_add_left ?_
    calc _ ≤ (qS : ℝ≥0∞) * ((32 : ℕ) * (u / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits))) := by
          gcongr; exact hκ.trans (by exact_mod_cast h4)
      _ ≤ _ := by
        rw [div_384, ← ENNReal.add_div, ← mul_div_assoc, ← mul_div_assoc]; gcongr ?_ / _
        have a1 : qS * (32 * (u * 2 ^ num(digestBits - 116))) ≤ T * T := by
          calc _ ≤ qS * (32 * (2 ^ 100 * 2 ^ num(digestBits - 116))) := by gcongr
            _ = 2 ^ 38 * qS * 2 ^ num(digestBits - 49) := by ring
            _ ≤ T * T := Nat.mul_le_mul t5 (by omega)
        have a2 : qS * (32 * (4 * T + 3)) ≤ T * T := by
          calc _ ≤ qS * (2 ^ 38 * T) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ 38 * qS * T := by ring
            _ ≤ T * T := Nat.mul_le_mul_right _ t5
        have : qS * (32 * (u * 2 ^ num(digestBits - 116) + (4 * T + 3))) ≤ 7 * T ^ 2 := by nlinarith
        exact_mod_cast this

/-- With `T` at least the number of hash calls by all parties: a statistical term per session,
`T / 2 ^ level` and a collision term in `T²`. -/
theorem Suite.clientErr_le {S : Suite} {cp cvk zk u₁ u₂ b qH qS qF T : ℕ} {w : ℝ≥0∞}
    (hw : 67 * w ≤ (2 ^ num(digestBits))⁻¹) (hK : (Fintype.card S.H.Kid : ℝ≥0∞) = 2 ^ num(digestBits)) (hz : 116 ≤ zk)
    (hb : b ≤ 116) (hu : S.Tries (u₁ + u₂ + 1) b)
    (hs : S.P.blindTries * cp ≤ 2 ^ 38 ∧ S.P.blindTries ≤ 2 ^ 38 ∧ cvk ≤ 2 ^ 38 ∧
      2 + S.P.nMain ≤ 2 ^ 38 ∧ 1 + 2 * S.P.nMain ≤ 64)
    (hT : qH + 2 ^ 38 * qS + 64 * qF ≤ T) :
    S.clientErr cp cvk (epsZkCl zk) epsExt (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) w (64 * w) qH qS qF
      ≤ qS / 2 ^ b + T / 2 ^ num(level) + 12 * T ^ 2 / 2 ^ num(digestBits) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  have t1 : qH + S.P.blindTries * cp * qS ≤ T := by nlinarith [Nat.zero_le qF]
  have t2 : qH + qS * cvk ≤ T := by nlinarith [Nat.zero_le qF]
  have t3 : qH + qS * (2 + S.P.nMain) + qF * (1 + 2 * S.P.nMain) ≤ T := by nlinarith
  have t4 : qS * S.P.blindTries ≤ T := by nlinarith [Nat.zero_le qF, Nat.zero_le qH]
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ 1 / 2 ^ 116 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have a := hu.le hz hb (u₂ := u₂) (by omega) t1 t4 (by omega)
  have e : epsZkCl zk (qH + S.P.blindTries * cp * qS) + u₁ / 2 ^ 116 + u₂ / 2 ^ 116
      ≤ (u₁ + u₂ + 1 : ℕ) / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) := by
    calc epsZkCl zk (qH + S.P.blindTries * cp * qS) + u₁ / 2 ^ 116 + u₂ / 2 ^ 116
        ≤ 1 / 2 ^ 116 + ((4 * T + 3 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) + u₁ / 2 ^ 116 + u₂ / 2 ^ 116 := by
          unfold epsZkCl; gcongr
      _ = _ := by
          rw [Nat.cast_add (u₁ + u₂), Nat.cast_add u₁, Nat.cast_one, ENNReal.add_div, ENNReal.add_div]
          simp only [add_assoc, add_comm, add_left_comm]
  simp only [clientErr, epsExt, hK]
  calc _ ≤ qS * (2 ^ b)⁻¹ + 7 * T ^ 2 / 2 ^ num(digestBits)
        + (T * ((2 : ℝ≥0∞) ^ num(level))⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits)) + 2 * T ^ 2 / 2 ^ num(digestBits) := by
        gcongr ?_ + ?_ + ?_
        · exact le_trans (by gcongr) a
        · gcongr
        · exact collide_le hw t3
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Sylvanite
