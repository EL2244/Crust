import Sylvanite.Proof.Math.Protocol.WireTheorems
import Sylvanite.Proof.Math.Protocol.ClosedRej
/-! Closed forms of the bounds over the wire. -/
open ENNReal
namespace Sylvanite
open Suite Seeding Bridge

/-- One over the number of digests. -/
noncomputable abbrev kap : ℝ≥0∞ := (2 ^ num(digestBits))⁻¹

theorem inv_two_pow (a b : ℕ) (h : a + b = num(digestBits)) : ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * kap := by
  rw [kap, ← h, pow_add, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

theorem factor_le {r c : ℚ} {K p e : ℕ} (hp : p ≤ 2 ^ 668) (he : e ≤ 1) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : r * c * (1 + 1 / 2 ^ 100) ^ 3 ≤ K) :
    ENNReal.ofReal r * ((1 + 1 / 2 ^ 104) * ENNReal.ofReal c) * (1 + (p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (e + 1) ≤ K := by
  have hx : (1 + 1 / 2 ^ 100 : ℝ≥0∞) = ENNReal.ofReal (1 + 1 / 2 ^ 100) := by
    rw [ofReal_add (by norm_num) (by positivity), ofReal_div_of_pos (by positivity),
      ofReal_pow (by norm_num)]; simp
  have h1 : (1 + 1 / 2 ^ 104 : ℝ≥0∞) ≤ 1 + 1 / 2 ^ 100 := by gcongr <;> norm_num
  have h2 : 1 + (p : ℝ≥0∞) / 2 ^ num(64 * wideWords) ≤ 1 + 1 / 2 ^ 100 := by
    gcongr 1 + ?_
    calc (p : ℝ≥0∞) / 2 ^ num(64 * wideWords) ≤ 2 ^ 668 / (2 ^ 668 * 2 ^ 100) := by
          rw [← pow_add]; gcongr
          calc (p : ℝ≥0∞) ≤ ((2 ^ 668 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hp
            _ = _ := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ = _ := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_div, one_mul]
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have h' : (r : ℝ) * ((1 + 1 / 2 ^ 100) * c) * (1 + 1 / 2 ^ 100) ^ 2 ≤ K := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this; linarith
  calc _ ≤ ENNReal.ofReal r * ((1 + 1 / 2 ^ 100) * ENNReal.ofReal c) * (1 + 1 / 2 ^ 100 : ℝ≥0∞) ^ 2 := by
        gcongr _ * (?_ * _) * ?_
        exact (pow_le_pow_left' h2 _).trans (pow_le_pow_right₀ le_self_add (by omega))
    _ = ENNReal.ofReal (r * ((1 + 1 / 2 ^ 100) * c) * (1 + 1 / 2 ^ 100) ^ 2) := by
        rw [hx, ofReal_mul (by positivity), ofReal_mul (by positivity), ofReal_mul (by positivity),
          ofReal_pow (by positivity)]
    _ ≤ K := by rw [← ofReal_natCast]; exact ofReal_le_ofReal h'

theorem wideMax_small {P : Params} (h : 2 ^ num(fpBits) ≤ P.p) : 2 ^ 20 * Consts.wideMax P ≤ kap := by
  have h1 : (P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast h)
  have h2 : ((2 : ℝ≥0∞) ^ num(64 * wideWords))⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  calc 2 ^ 20 * Consts.wideMax P ≤ 2 ^ 20 * ((2 ^ num(fpBits))⁻¹ + (2 ^ num(fpBits))⁻¹) := by
        unfold Consts.wideMax; gcongr
    _ = 2 ^ 21 * (2 ^ num(fpBits))⁻¹ := by ring
    _ ≤ 2 ^ num(fpBits - digestBits) * (2 ^ num(fpBits - digestBits) * 2 ^ num(digestBits))⁻¹ := by rw [← pow_add]; gcongr <;> norm_num
    _ = _ := by
      rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_mul]

/-- The numbers of a suite that the closed form of unforgeability uses. `r` is the factor lost to
KeyGen's restarts and `c` the loss of the key proof's mask. -/
structure Suite.OmuNums (S : Suite) (r c : ℚ) (K cv : ℕ) : Prop where
  tries : S.P.keyTries = 256
  p : 2 ^ num(fpBits) ≤ S.P.p ∧ S.P.p ≤ 2 ^ 668
  l : 2 ^ num(digestBits) ≤ S.P.l * (5 * 2 ^ num(digestBits - level - 3))
  e : S.P.e ≤ 1
  c0 : 0 ≤ c
  r0 : 0 ≤ r ∧ r ≤ 256
  cK : r * c * (1 + 1 / 2 ^ 100) ^ 3 ≤ K
  K : 3 ≤ K ∧ K ≤ 2 ^ 13
  cv : cv ≤ 512
  slots : 2 * S.P.nMain + S.P.nChk ≤ 511

theorem omu_num {K cv qH qE qV T : ℕ} (K3 : 3 ≤ K) (K13 : K ≤ 2 ^ 13) (hcv : cv ≤ 512)
    (hT : qH + 2 ^ 9 * qE + qV + 1 ≤ T) :
    (qH + qE * cv) * 2 ^ num(digestBits - level) + 3 * (qH + qE * cv) ^ 2
      + 256 * (4 * (2 ^ 41 + qH) + 3 + 2 ^ 41)
      + (T ^ 2 + K * (qH * (5 * 2 ^ num(digestBits - level - 3)) + T) + K * 2 ^ num(digestBits - level) + 2 ^ num(digestBits - 208))
      + (2 * ((qH + 768) * (2 * (qH + 768))) + (257 * (256 + qH) + 2 ^ num(digestBits - 232)))
      ≤ K * T * 2 ^ num(digestBits - level) + T ^ 2 * 2 ^ 4 + 2 ^ num(digestBits - 200) := by
  have t4 : qH + qE * cv ≤ T := by nlinarith
  have tt : 2 ^ 14 * T ≤ 8 * T ^ 2 + 2 ^ 24 := by
    rcases le_total T (2 ^ 11) with h | h <;> nlinarith
  have a1 : (qH + qE * cv) ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left t4 2
  have a2 : qH ≤ T := by omega
  have a3 : qH * qH ≤ T ^ 2 := by nlinarith
  have a4 : K * T ≤ 2 ^ 13 * T := Nat.mul_le_mul_right _ K13
  have a5 : 8 * (qH + qE * cv) + 5 * (K * qH) + 8 * K ≤ 8 * (K * T) := by
    have b1 : K * (qH + 2 ^ 9 * qE + qV + 1) ≤ K * T := Nat.mul_le_mul_left _ hT
    have b2 : 3 * qH ≤ K * qH := Nat.mul_le_mul_right _ K3
    have b3 : qE * cv ≤ K * (2 ^ 9 * qE) := by nlinarith
    nlinarith [Nat.zero_le (K * qV)]
  nlinarith

theorem omu_tight_of {S : Suite} (Z : Seeding S) {X X₁ : ℝ≥0∞}
    (hd : X ≤ (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * X₁) {r c : ℚ}
    {K cv qH qE qV T : ℕ} (h : S.OmuNums r c K cv)
    (hO : (Fintype.card S.H.Out : ℝ≥0∞) = 2 ^ num(digestBits)) (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
    (hT : qH + 2 ^ 9 * qE + qV + 1 ≤ T) :
    epsExt (qH + qE * cv) + ENNReal.ofReal r * (epsZkPk (2 ^ 41 + qH) + (2 ^ 41 : ℕ) / Fintype.card Digest
        + maskLoss c (X + S.statTerms
          (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (Consts.wideMax S.P) (64 * Consts.wideMax S.P) qH qE qV))
      + Z.keyErr Suites.epsCoins qH
    ≤ K * X₁ + K * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200 := by
  obtain ⟨hk, ⟨p1, p2⟩, hl, he, c0, ⟨r0, r1⟩, cK, ⟨K3, K13⟩, hcv, hn⟩ := h
  have hK := factor_le p2 he r0 c0 cK
  have hρ : ENNReal.ofReal r ≤ 256 := by
    rw [← ENNReal.ofReal_ofNat]; exact ofReal_le_ofReal (by exact_mod_cast r1)
  generalize ENNReal.ofReal r = ρ at *
  have hw := wideMax_small p1
  set w := Consts.wideMax S.P
  set κ := (1 + 1 / 2 ^ 104) * ENNReal.ofReal c
  set k := (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) with hkdef
  have k1 : 1 ≤ k := one_le_pow₀ le_self_add
  have hκ : ρ * κ ≤ K := le_trans (le_mul_of_one_le_right' k1) hK
  have hp : (2 * (S.P.p : ℝ≥0∞))⁻¹ ≤ w :=
    le_trans (ENNReal.inv_le_inv.2 (by rw [two_mul]; exact le_self_add)) le_self_add
  have hl' : (S.P.l : ℝ≥0∞)⁻¹ ≤ 5 * 2 ^ num(digestBits - level - 3) * kap := by
    have l0 : (S.P.l : ℝ≥0∞) ≠ 0 := by
      have : S.P.l ≠ 0 := by rintro e; rw [e] at hl; omega
      exact_mod_cast this
    calc (S.P.l : ℝ≥0∞)⁻¹ = (S.P.l : ℝ≥0∞)⁻¹ * (2 ^ num(digestBits) * kap) := by
          rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ ≤ (S.P.l : ℝ≥0∞)⁻¹ * (S.P.l * (5 * 2 ^ num(digestBits - level - 3)) * kap) := by gcongr; exact_mod_cast hl
      _ = _ := by rw [mul_assoc (S.P.l : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel l0 (by simp), one_mul]
  clear p1 p2 hl cK c0 r0 r1
  have t1 : S.symQueries qE qV ≤ T := by unfold symQueries; nlinarith
  have t2 : qH + qE + qV + (qE * S.P.nMain + 1) ≤ T := by nlinarith
  have t3 : qV + (qE * S.P.nMain + 1) ≤ T := by nlinarith
  -- the terms that need no assumption
  have st : S.statTerms (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) w (64 * w) qH qE qV
      ≤ k * (T ^ 2 * (66 * w) + (qH * (5 * 2 ^ num(digestBits - level - 3)) + T) * kap) := by
    rw [statTerms, ← hkdef]
    simp only [idealBound, hO, div_eq_mul_inv]
    gcongr k * ?_
    calc _ ≤ (T : ℝ≥0∞) ^ 2 * w + (qH * (5 * 2 ^ num(digestBits - level - 3) * kap) + T * kap + T ^ 2 * (w + 64 * w)) := by
          gcongr
      _ = _ := by ring
  have w66 : (K : ℝ≥0∞) * (66 * w) ≤ kap := by
    refine le_trans ?_ hw
    rw [← mul_assoc]; gcongr
    exact_mod_cast (by omega : K * 66 ≤ 2 ^ 20)
  have ml : ρ * maskLoss c (X + S.statTerms
        (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) w (64 * w) qH qE qV)
      ≤ K * X₁ + (T ^ 2 + K * (qH * (5 * 2 ^ num(digestBits - level - 3)) + T) + K * 2 ^ num(digestBits - level) + 2 ^ num(digestBits - 208)) * kap := by
    rw [maskLoss, ← mul_assoc, one_div (2 ^ 216), inv_two_pow 216 num(digestBits - 216) rfl, inv_two_pow num(level) num(digestBits - level) rfl]
    calc _ ≤ ρ * (κ * ((k * X₁ + k * (T ^ 2 * (66 * w) + (qH * (5 * 2 ^ num(digestBits - level - 3)) + T) * kap))
            + 2 ^ num(digestBits - level) * kap) + 2 ^ num(digestBits - 216) * kap) := by
          gcongr
          exact max_le ((add_le_add hd st).trans le_self_add) le_add_self
      _ = ρ * κ * k * X₁ + (T ^ 2 * (ρ * κ * k * (66 * w))
            + ρ * κ * k * ((qH * (5 * 2 ^ num(digestBits - level - 3)) + T) * kap) + ρ * κ * (2 ^ num(digestBits - level) * kap)
            + ρ * (2 ^ num(digestBits - 216) * kap)) := by ring
      _ ≤ K * X₁ + (T ^ 2 * kap + K * ((qH * (5 * 2 ^ num(digestBits - level - 3)) + T) * kap) + K * (2 ^ num(digestBits - level) * kap)
            + 256 * (2 ^ num(digestBits - 216) * kap)) := by
          gcongr ?_ * _ + (_ * ?_ + ?_ * _ + ?_ * _ + ?_ * _)
          exact le_trans (by gcongr) w66
      _ = _ := by ring
  have num := omu_num K3 K13 hcv hT
  have e256 : ((2 : ℝ≥0∞) ^ 256)⁻¹ = 2 ^ num(digestBits - 256) * kap := inv_two_pow 256 num(digestBits - 256) rfl
  rw [mul_add]
  grw [ml, hρ]
  simp only [epsExt, epsZkPk, keyErr, kidErr, hS, hk, Nizk.KeyCfg.card_digest, div_eq_mul_inv,
    Suites.epsCoins, e256, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits - 4) 4 rfl, inv_two_pow 200 num(digestBits - 200) rfl]
  have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
  push_cast at this ⊢
  calc _ = K * X₁ + _ := ?_
    _ ≤ K * X₁ + _ := add_le_add le_rfl this
    _ = _ := ?_
  all_goals simp only [kap]; ring

theorem omu_tight {S : Suite} (Z : Seeding S) [Nonempty (Fin S.P.m)] (C : S.Setup) {r c : ℚ}
    {K cv qH qE qV T : ℕ} (h : S.OmuNums r c K cv)
    (hO : (Fintype.card S.H.Out : ℝ≥0∞) = 2 ^ num(digestBits)) (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
    (hT : qH + 2 ^ 9 * qE + qV + 1 ≤ T) :
    epsExt (qH + qE * cv) + ENNReal.ofReal r * (epsZkPk (2 ^ 41 + qH) + (2 ^ 41 : ℕ) / Fintype.card Digest
        + maskLoss c (C.hard (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) + S.statTerms
          (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (Consts.wideMax S.P) (64 * Consts.wideMax S.P) qH qE qV))
      + Z.keyErr Suites.epsCoins qH
    ≤ K * C.hard 1 + K * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200 := by
  refine omu_tight_of Z ?_ h hO hS hT
  have k1 : 1 ≤ (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) := one_le_pow₀ le_self_add
  simp only [Setup.hard, one_pow, one_mul, mul_add (_ ^ (S.P.e + 1))]
  gcongr ?_ + ?_ + _ <;> exact le_mul_of_one_le_left' k1

section
variable {S : Suite} (Z : Seeding S) (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
  (hb : S.P.blindTries = 32) {qH n T : ℕ}
include hS

theorem kidErr_le (h : n ≤ T) : Z.kidErr n ≤ 2 * T ^ 2 * kap := by
  rw [kidErr, hS, div_eq_mul_inv]
  calc _ ≤ (T : ℝ≥0∞) * ((2 * T : ℕ) * kap) := by gcongr
    _ = _ := by push_cast; ring

include hb

theorem blindErr_le (h : qH + 2 ^ 38 * n ≤ T) :
    Z.blindErr Suites.epsCoins qH n ≤ (T * 2 ^ num(digestBits - level - 1) + T ^ 2) * kap := by
  have num : n * (34 * (2 * (qH + 65 * n) + 64) + 2 ^ num(digestBits - 235)) ≤ T * 2 ^ num(digestBits - level - 1) + T ^ 2 := by
    have a : n * (qH + 65 * n) * 68 ≤ T ^ 2 := by
      calc n * (qH + 65 * n) * 68 = (68 * n) * (qH + 65 * n) := by ring
        _ ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have b : n ≤ T := by omega
    nlinarith
  have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
  simp only [blindErr, hS, hb, div_eq_mul_inv, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl]
  push_cast at this ⊢
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp only [kap] <;> ring

end

end Sylvanite
