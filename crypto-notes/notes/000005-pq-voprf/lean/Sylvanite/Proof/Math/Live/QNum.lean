import Sylvanite.Proof.Math.Live.QEnd
import Sylvanite.Proof.Math.Quantum.ClientSuites
/-! The bounds of QEnd.lean in closed form. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Quantum Model Bridge Nizk Consts
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}

/-- What the closed forms need: the failure rate `f / 1000` of an attempt, `b` bits for all
attempts, `t` bits for a tag. -/
structure Setting.QLive (f b t : ℕ) : Prop where
  fails : ∃ zk u : ℕ, 116 ≤ zk ∧ u ≤ 2000000 ∧ (C.suite N).QFails fun n => (f : ℕ) / 1000 +
    ((epsZkCl zk 0 + u / 2 ^ 116) + ((2 ^ zk)⁻¹ + epsQzk n + u / 2 ^ 116))
  tag : (C.suite N).TagFails (2 ^ t)⁻¹
  coins : T.ε = Suites.epsCoins
  num : f ≤ 1000 ∧ (f ^ 32 * 2 ^ 89 + 1000 ^ 32) * 2 ^ b ≤ 1000 ^ 32 * 2 ^ 89 ∧ t ≤ num(digestBits) ∧
    P.blindTries = 32 ∧ P.keyTries = 256 ∧ 32 * T.cp ≤ 2 ^ 38 ∧ T.cvk ≤ 500 ∧ P.nMain ≤ 31 ∧
    2 ^ num(fpBits) ≤ P.p

theorem qfails_of {S : Suite} {X : S.cl.Sim} {code Good cp cvk zk εpk ε₁ ε₂ x y T₀ f}
    (h : S.ClientHyp X Good cp cvk (epsZkCl zk) εpk ε₁ ε₂ x y)
    (hZ : X.QZK code (fun _ _ _ => True) cp fun n => (2 ^ zk)⁻¹ + epsQzk n) (hst : X.Steady code)
    (hf : S.BlindFails T₀ f) : S.QFails fun n =>
      f + ((epsZkCl zk 0 + ε₂) + ((2 ^ zk)⁻¹ + epsQzk n + ε₂)) :=
  fun _ _ _ _ xs _ _ hh hx L ψ hψ => blind_fails hZ h.zk hst h.short hf hh xs hx L ψ hψ

variable {T} {f b t : ℕ}

theorem qblindErr_le {zk u q m n U : ℕ} (hz : 116 ≤ zk) (hu : u ≤ 2000000) (h : T.QLive f b t)
    (hm : m + 100 ≤ q + 2 ^ 11) (hU : n + 2 ^ 40 + 2 ^ 10 ≤ U) :
    qblindErr C N (fun n => (f : ℕ) / 1000 + ((epsZkCl zk 0 + u / 2 ^ 116) +
      ((2 ^ zk)⁻¹ + epsQzk n + u / 2 ^ 116))) T.cp T.ε (2 ^ t)⁻¹ (wideMax P) m n ≤
      1 / 2 ^ b + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ t + 305 * (U / 2 ^ num(digestBits / 2)) := by
  obtain ⟨h1, h2, h3, h4, -, h6, -, h8, hp⟩ := h.num
  have h4' : (C.suite N).P.blindTries = 32 := h4
  have one : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hw : 8 * wideMax P ≤ ((2 : ℝ≥0∞) ^ t)⁻¹ :=
    (mul_le_mul_left (by norm_num) _).trans ((wideMax_le hp).trans
      (ENNReal.inv_le_inv.2 (by gcongr; norm_num)))
  have a : (8 : ℝ≥0∞) * (m + 3 * P.nMain + 1 : ℕ) ^ 2 * ((2 ^ t)⁻¹ + wideMax P) ≤
      9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ t :=
    calc _ ≤ (8 : ℝ≥0∞) * (q + 2 ^ 11 : ℕ) ^ 2 * ((2 ^ t)⁻¹ + wideMax P) := by
          gcongr 8 * (?_ : ℕ) ^ 2 * _; omega
      _ = (q + 2 ^ 11 : ℕ) ^ 2 * (8 * (2 ^ t)⁻¹ + 8 * wideMax P) := by ring
      _ ≤ (q + 2 ^ 11 : ℕ) ^ 2 * (8 * (2 ^ t)⁻¹ + (2 ^ t)⁻¹) := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ 1 / 2 ^ 116 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have z' : ((4 * 0 + 3 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ 3 / 2 ^ 116 := by gcongr <;> norm_num
  have hu' : (u : ℝ≥0∞) ≤ 2000000 := by exact_mod_cast hu
  have c : (32 : ℝ≥0∞) * (1 / 2 ^ 116 + 3 / 2 ^ 116 + 2000000 / 2 ^ 116 + (1 / 2 ^ 116 + 2000000 / 2 ^ 116))
      ≤ 1 / 2 ^ 89 := by
    calc _ = ((32 * (4000000 + 5) : ℕ) : ℝ≥0∞) * (2 ^ 116)⁻¹ := by
          simp only [div_eq_mul_inv]; push_cast; ring
      _ ≤ _ := by rw [one_div]; exact two_pow_inv_le _ 27 (by exact_mod_cast (by norm_num)) rfl
  have d : ((f : ℕ) / 1000 : ℝ≥0∞) ^ 32 + 1 / 2 ^ 89 ≤ 1 / 2 ^ b := by
    have e : ((f : ℕ) / 1000 : ℝ≥0∞) ^ 32 + 1 / 2 ^ 89 =
        (f ^ 32 * 2 ^ 89 + 1000 ^ 32 : ℕ) / (1000 ^ 32 * 2 ^ 89 : ℕ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ (by simp) (by simp), div_eq_mul_inv,
        mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
        ← ENNReal.mul_div_mul_left 1 (2 ^ 89) (c := 1000 ^ 32) (by simp) (by simp), mul_one]
    rw [e, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast h2
  have g : Suites.epsCoins * 32 ≤ U / 2 ^ num(digestBits / 2) := by
    refine le_trans ?_ (ENNReal.div_le_div_right one _)
    rw [Suites.epsCoins, one_div, mul_right_comm]
    exact two_pow_inv_le _ num(256 - digestBits / 2) (by norm_num) rfl
  rw [qblindErr, qBlindErr, h4', h4, h.coins]
  grw [a, min_pow_le (ENNReal.div_le_of_le_mul (by exact_mod_cast (by omega))),
    seedErr_le (n := U) (by omega) (by omega), epsQzk_le (U := U) (by omega) (by omega), ← d, ← c]
  unfold epsZkCl
  grw [z, z', hu']
  rw [Nat.cast_ofNat, mul_comm 32 Suites.epsCoins]
  grw [g]
  simp only [div_eq_mul_inv]
  push_cast
  exact le_of_eq (by ring)

theorem shift_le {c : ℝ≥0∞} (hc : c ≤ 2 ^ 9) (U : ℕ) : c * (U / 2 ^ num(digestBits / 2)) ≤ U / 2 ^ num(digestBits / 2 - 9) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  gcongr; exact two_pow_inv_le _ 9 hc rfl

theorem Setting.QLive.blinds (h : T.QLive f b t) {A : (Qrom M).Prog _} {q U : ℕ} (hq : Asks A q)
    (hU : q + 2 ^ 41 ≤ U) :
    (Qrom M).run ((scheme T.W (attempts T.W) T.Good T.β).blindsIn (Allowed P.nMain (P.e != 0)) A)
      false ≤ 1 / 2 ^ b + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ t + U / 2 ^ num(digestBits / 2 - 9) := by
  obtain ⟨zk, u, hz, hu, hf⟩ := h.fails
  have := h.num.2.2.2.2.2.2.1
  exact (T.qblinds_le hf h.tag C.spread hq).trans ((qblindErr_le hz hu h (by omega) (by omega)).trans
    (add_le_add le_rfl (shift_le (by norm_num) _)))

theorem Setting.QLive.honest (h : T.QLive f b t) (u : T.Uncut) (hW : T.W.Inj)
    (hY : (C.seeding N).Yields) {a c : ℕ} (ha : (C.suite N).KeyRate (2 ^ 41) ((a : ℕ) / 1000))
    (h₀ : P.keyTries * (T.cpk + 1) ≤ 2 ^ 41) (hc : a ≤ 1000 ∧ (1000 - a) ^ 256 * 2 ^ c ≤ 1000 ^ 256)
    (hK : ∀ s, (T.sch.keyGen s).QBound (2 ^ 41)) {A : _ → _ → (Qrom M).Prog _} {q U : ℕ}
    (hq : ∀ s pk, Asks (A s pk) q) (hU : q + 2 ^ 42 ≤ U) :
    (Qrom M).run ((scheme T.W (attempts T.W) T.Good T.β).honestIn (Allowed P.nMain (P.e != 0)) A)
      false ≤ 1 / 2 ^ c + 1 / 2 ^ b + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ t + U / 2 ^ num(digestBits / 2 - 9) + U ^ 3 / 2 ^ num(digestBits - 4) := by
  obtain ⟨zk, v, hz, hv, hf⟩ := h.fails
  obtain ⟨-, -, -, -, hk, -, -, h8, hp⟩ := h.num
  have hk' : (C.suite N).P.keyTries = 256 := hk
  have one : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have k : (C.seeding N).keyErr Suites.epsCoins 0 ≤ U / 2 ^ num(digestBits / 2) := by
    refine le_trans ?_ (ENNReal.div_le_div_right one _)
    have num : 2 * (768 * (2 * 768)) + (257 * 256 + 2 ^ num(digestBits - 232)) ≤ 2 ^ num(digestBits / 2) := by norm_num
    have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
    have hS : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := KeyCfg.card_digest
    simp only [keyErr, kidErr, hS, hk', div_eq_mul_inv, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl,
      inv_two_pow num(digestBits / 2) num(digestBits / 2) rfl]
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp only [kap] <;> ring
  have z : (9 : ℝ≥0∞) * (2 ^ 41 + q + 6 * P.nMain + 3 + 4 : ℕ) ^ 3 / 2 ^ num(digestBits) ≤ U ^ 3 / 2 ^ num(digestBits - 4) :=
    calc _ ≤ (9 : ℝ≥0∞) * U ^ 3 / 2 ^ num(digestBits) := by gcongr; omega
      _ = U ^ 3 * (9 * (2 ^ num(digestBits))⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact two_pow_inv_le _ 4 (by norm_num) rfl
  refine (T.qhonest_le u hW hY ha h₀ hf h.tag C.spread hK hq).trans ?_
  grw [qblindErr_le (q := q) (U := U) hz hv h (by omega) (by omega), Claim.badErr_le hp, z]
  rw [h.coins, hk, one_sub_div (b := 1000 - a) (by omega)]
  grw [k, pow_le_inv_two_pow hc.2, ← shift_le (c := 306) (by norm_num)]
  exact le_of_eq (by ring)

end Sylvanite.Final
