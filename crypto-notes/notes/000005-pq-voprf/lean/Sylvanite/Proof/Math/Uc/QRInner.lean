import Sylvanite.Spec.Uc.QClaimsMixLite
import Sylvanite.Proof.Math.Uc.QRSim
import Sylvanite.Proof.Math.Uc.QRStrLazy
import Sylvanite.Proof.Math.Uc.QRStrWrap
import Sylvanite.Proof.Math.Uc.QRPrfPass
import Sylvanite.Proof.Math.Uc.QMixNum
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! The step for honest keys and the errors on the real side, in two counts. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite

/-- Simulation of the clients under honest keys. -/
noncomputable def simLite (b q G T : ℕ) : ℝ≥0∞ :=
  q * (2 ^ b)⁻¹ + (35 * G ^ 2 / 2 ^ num(level) + q * (q + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + (2 * T : ℕ) ^ 3 / 2 ^ num(digestBits - 14)) +
    2 * (T ^ 3 / 2 ^ num(digestBits - 14))

theorem tightErr_le {b m r qL qS qF G T : ℕ} (hm : m ≤ 31) (hG : r + 2 ^ 10 * qL + 2 ^ 10 ≤ G)
    (hT : r + 2 ^ 11 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ T) : tightErr b m r qL qS qF ≤ simLite b qS G T := by
  have : (32 + m * 3) * qF ≤ 125 * qF := by gcongr; omega
  exact add_le_add (tight_le (by unfold qsimH; omega) (by omega) (by unfold qsimU; omega)
    (by unfold qsimH; omega)) (mul_le_mul' le_rfl ((bind_le (by omega)).trans (half_le _)))

/-- All but the simulation of clients. -/
noncomputable def restLite (u q T : ℕ) : ℝ≥0∞ :=
  q / 2 ^ 126 + u * T / 2 ^ num(digestBits / 2 - 4) + T ^ 2 / 2 ^ num(digestBits - 25) + T ^ 3 / 2 ^ num(digestBits - 17)

theorem rest_le {u qS qE qL t z y T : ℕ} (ht : t + 2 ^ 10 * (qL + u) + 6 * z + 9 ≤ T) (h₁ : qS + qE ≤ T)
    {y₁ y₂} (hy : y = y₁ * y₂) (h₂ : y₁ ≤ T) (h₃ : y₂ ≤ T) {x : ℝ≥0∞} (hx : x ≤ 2 * (T ^ 3 / 2 ^ num(digestBits - 14))) :
    8 * u * T / 2 ^ num(digestBits / 2) + T ^ 3 / 2 ^ num(digestBits - 14) + x + (Claim.bindBound t (qL + u) + Claim.zeroBound t u z +
      (((8 * u * (t + u) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) + u ^ 2 * (1 / 2 ^ num(digestBits - 23))) +
      qS * ((qS + qE : ℕ) * (2 ^ num(digestBits - 5))⁻¹ + (2 ^ 126)⁻¹) + (y : ℕ) / (Fintype.card Digest : ℝ≥0∞)) ≤
      restLite u qS T := by
  have e₂ : Claim.bindBound t (qL + u) ≤ T ^ 3 / 2 ^ num(digestBits - 14) := (bind_le (by omega)).trans (half_le _)
  have e₃ : Claim.zeroBound t u z ≤ T ^ 3 / 2 ^ num(digestBits - 14) :=
    frac_le 14 rfl (by gcongr; exacts [by norm_num, by omega])
  have e₄ : ((8 * u * (t + u) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ 8 * u * T / 2 ^ num(digestBits / 2) := by
    push_cast; gcongr; exact_mod_cast (by omega : t + u ≤ T)
  have sq' : ∀ a b : ℕ, a ≤ T → b ≤ T → (a : ℝ≥0∞) * b ≤ T ^ 2 := fun a b ha hb => by rw [sq]; gcongr
  have up : ∀ j, (T : ℝ≥0∞) ^ 2 ≤ 2 ^ j * T ^ 2 := fun j => le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  have e₅ : (u : ℝ≥0∞) ^ 2 * (1 / 2 ^ num(digestBits - 23)) ≤ T ^ 2 / 2 ^ num(digestBits - 23) := by
    rw [mul_one_div]; gcongr; omega
  have e₆ : (qS : ℝ≥0∞) * ((qS + qE : ℕ) * (2 ^ num(digestBits - 5))⁻¹ + (2 ^ 126)⁻¹) ≤ T ^ 2 / 2 ^ num(digestBits - 23) + qS / 2 ^ 126 := by
    rw [mul_add, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact add_le_add (frac_le 18 rfl ((sq' _ _ (by omega) (by omega)).trans (up _))) le_rfl
  have e₇ : (y : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) ≤ T ^ 2 / 2 ^ num(digestBits - 23) := by
    rw [Nizk.KeyCfg.card_digest, hy, Nat.cast_mul]
    exact frac_le 23 rfl ((sq' _ _ h₂ h₃).trans (up _))
  grw [e₂, e₃, e₄, e₅, e₆, e₇, hx]
  simp only [restLite, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl, inv_two_pow num(digestBits - 17) 17 rfl,
    inv_two_pow num(digestBits - 23) 23 rfl, inv_two_pow num(digestBits - 25) 25 rfl, inv_two_pow num(digestBits / 2 - 4) num(digestBits / 2 + 4) rfl, inv_two_pow num(digestBits / 2) num(digestBits / 2) rfl]
  calc _ = qS * (2 ^ 126)⁻¹ + u * T * (2 ^ num(digestBits / 2 + 4) * kap) + T ^ 2 * (3 * 2 ^ 23 * kap) + T ^ 3 * (5 * 2 ^ 14 * kap) := by
        ring
    _ ≤ _ := by gcongr <;> norm_num

variable {n : Count} {g m h T : ℕ}

theorem mid_lite {b i j u r : ℕ} (hi : i ≤ 31) (hj : j ≤ 31) (hu : n.key = u) (wl : qmixLight n g m ≤ h)
    (w : qmixWork n g m + 2 ^ 43 ≤ T) (hr : r ≤ tMid j (2 ^ 41) (2 ^ 10) (2 ^ 11) 67
      (n.hash + g + (n.load * 2 ^ 10 + n.start * 2 ^ 38 + n.finish * 32)) u n.upkeep n.eval
      (n.value + n.check) n.load n.start n.finish + n.finish * (2 ^ 11 + 67)) :
    tightErr b i r n.load n.start n.finish ≤ simLite b n.start (withProvers n h) T := by
  have a : n.start * (j * 67) ≤ n.start * (31 * 67) := by gcongr
  have a' : n.finish * (2 * j * 67) ≤ n.finish * (2 * 31 * 67) := by gcongr
  simp only [qmixWork, qucWork, qmixLight, tMid, hu] at wl w hr
  exact tightErr_le hi (by simp only [withProvers, withKeys, hu]; omega) (by omega)

theorem front_lite (k : Numbers) {u₂ u : ℕ} (h₂ : 4 * u₂ * 2 ^ k.b ≤ 2 ^ 116) (wl : qmixLight n g m ≤ h)
    (w : qmixWork n g m + 2 ^ 43 ≤ T) (hu : u ≤ n.key) :
    2 * simLite k.b n.start (withProvers n h) T + restLite n.key n.start T +
      errFront u₂ (n.hash + g) u n.upkeep n.eval (n.value + n.check) n.load n.start n.finish ≤
      k.qouterLite n h T := by
  simp only [qmixWork, qucWork] at w
  simp only [errFront, errTwo, perSession]
  generalize hN : nTwo .. = N
  simp only [nTwo, tTwo] at hN
  have hG : N ≤ withProvers n h := by simp only [withProvers, withKeys, qmixLight] at *; omega
  have a : (32 : ℝ≥0∞) * (u₂ / 2 ^ 116) ≤ 8 / 2 ^ k.b := by
    rw [← mul_div_assoc, ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, mul_right_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (by linarith : 32 * u₂ * 2 ^ k.b ≤ 8 * 2 ^ 116)
  have r : rt ((N + 2 ^ 39 : ℕ) : ℝ≥0∞) ≤ (N + 2 ^ 39 : ℕ) :=
    rt_le_of_le_sq (by exact_mod_cast Nat.le_self_pow (by decide) _)
  have b₀ : (n.start : ℝ≥0∞) * (N + 2 ^ 39 : ℕ) ≤ 2 * (n.start * (withProvers n h : ℕ)) := by
    have : n.start * (N + 2 ^ 39) ≤ 2 * (n.start * withProvers n h) := by
      rcases Nat.eq_zero_or_pos n.start with e | e
      · simp [e]
      · rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by simp only [withProvers] at *; omega)
    exact_mod_cast this
  have b₃ : ((8 * u * (n.hash + g + (n.load * 2 ^ 30 + n.start * 2 ^ 38 + n.finish * 32) + u) : ℕ) : ℝ≥0∞) ≤
      8 * (n.key * T) := by
    exact_mod_cast (mul_assoc 8 ..).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (by omega)))
  have b₄ : ((u * n.load : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 13) ≤ n.key * T / 2 ^ num(digestBits / 2 - 3) := by
    rw [← ENNReal.mul_div_mul_left _ _ (c := 2 ^ 10) (by simp) (by simp), ← pow_add]
    refine ENNReal.div_le_div_right ?_ _
    exact_mod_cast (mul_left_comm (2 ^ 10) u n.load).le.trans (Nat.mul_le_mul hu (by omega))
  have c₁ : (N : ℝ≥0∞) ≤ T := by exact_mod_cast (by omega)
  have c₂ : ((N + (n.start + 1) * 32 : ℕ) : ℝ≥0∞) ≤ T := by exact_mod_cast (by omega)
  grw [a, r, mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, b₀, b₃, b₄, c₂, c₁]
  simp only [simLite, restLite, Numbers.qouterLite, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl, inv_two_pow num(digestBits - 17) 17 rfl,
    inv_two_pow num(digestBits - 22) 22 rfl, inv_two_pow num(digestBits / 2 - 4) num(digestBits / 2 + 4) rfl, inv_two_pow num(digestBits / 2 - 3) num(digestBits / 2 + 3) rfl, inv_two_pow num(digestBits / 2 - 6) num(digestBits / 2 + 6) rfl,
    inv_two_pow num(digestBits / 2) num(digestBits / 2) rfl, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits / 2 - 10) num(digestBits / 2 + 10) rfl, inv_two_pow num(digestBits / 2 - 26) num(digestBits / 2 + 26) rfl, inv_two_pow num(digestBits / 2 - 28) num(digestBits / 2 + 28) rfl,
    inv_two_pow num(digestBits / 2 - 17) num(digestBits / 2 + 17) rfl, inv_two_pow num(digestBits / 2 - 18) num(digestBits / 2 + 18) rfl, Nat.cast_mul, Nat.cast_ofNat]
  generalize ((withProvers n h : ℕ) : ℝ≥0∞) = G
  calc _ = 10 * n.start * (2 ^ k.b)⁻¹ + 70 * G ^ 2 * (2 ^ num(digestBits - level) * kap) + n.start * (n.start + 2 ^ num(digestBits / 2 - 128)) * (2 ^ num(digestBits / 2 + 18) * kap) +
      n.start * (2 ^ 126)⁻¹ + n.start * G * ((2 ^ num(digestBits / 2 + 11) + 2 ^ num(digestBits / 2 + 27)) * kap) + n.key * T * (2 ^ num(digestBits / 2 + 5) * kap) +
      T ^ 2 * (2 ^ num(digestBits - 25))⁻¹ + T ^ 3 * ((20 * 2 ^ 14 + 2 ^ 17 + 8) * kap) := by ring
    _ ≤ _ := by gcongr <;> norm_num

end Sylvanite.Final.Uc
