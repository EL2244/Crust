import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ClaimCore
import Sylvanite.Proof.Math.Quantum.ChainSound
import Sylvanite.Proof.Math.Final.ZeroSuites
/-! The claim bounds in closed form, for each suite. -/
open ENNReal
namespace Sylvanite.Quantum.Claim
open Final Suite Seeding Nizk Consts
variable {P : Params} {C : Consts P}

theorem badErr_le (hp : 2 ^ num(fpBits) ≤ P.p) (T : ℕ) :
    badErr (Fintype.card Digest : ℝ≥0∞)⁻¹ (wideMax P) (64 * wideMax P) T ≤ 9 * T ^ 3 / 2 ^ num(digestBits) := by
  have h1 : (P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast hp)
  have h2 : ((2 : ℝ≥0∞) ^ num(64 * wideWords))⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  have hw : 536 * wideMax P ≤ ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ :=
    calc _ ≤ 536 * (((2 : ℝ≥0∞) ^ num(fpBits))⁻¹ + (2 ^ num(fpBits))⁻¹) := by unfold wideMax; gcongr
      _ = 1072 * (2 ^ num(fpBits))⁻¹ := by ring
      _ ≤ 2 ^ num(fpBits - digestBits) * (2 ^ num(fpBits - digestBits) * 2 ^ num(digestBits))⁻¹ := by rw [← pow_add]; gcongr; norm_num
      _ = _ := by
        rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h3 : (T : ℝ≥0∞) ^ 2 ≤ T ^ 3 := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · simp
    · exact_mod_cast Nat.pow_le_pow_right h (by norm_num)
  rw [badErr, KeyCfg.card_digest, div_eq_mul_inv]
  calc _ = 8 * T ^ 3 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + (24 * T ^ 2 + 512 * T ^ 3) * wideMax P := by ring
    _ ≤ 8 * T ^ 3 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + (24 * T ^ 3 + 512 * T ^ 3) * wideMax P := by gcongr
    _ = 8 * T ^ 3 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + T ^ 3 * (536 * wideMax P) := by ring
    _ ≤ 8 * T ^ 3 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + T ^ 3 * (2 ^ num(digestBits))⁻¹ := by gcongr
    _ = _ := by ring

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- The soundness error of a key proof whose verifier makes `cv` calls. -/
noncomputable def keyErr (cv T : ℕ) : ℝ≥0∞ := dl192 7 cv T 1 ^ 2

theorem hyp {a} (hk : k.Ok num(level) a) {Fit} (hG : k.C.Good (P := P) = Fit) :
    Hyp (C.seeding (proofs C.hashes c k)) Fit (keyErr k.cv) (Fintype.card Digest : ℝ≥0∞)⁻¹
      (wideMax P) (64 * wideMax P) :=
  ⟨hG ▸ KeyCfg.qsound hk C.hashes, (KeyCfg.sys_costs hk C.hashes).det, C.spread, le_rfl, le_rfl⟩

/-- The bound on a claim after `T` queries. -/
noncomputable def claimBound (cv n T : ℕ) : ℝ≥0∞ := keyErr cv T + 9 * (T + 6 + n : ℕ) ^ 3 / 2 ^ num(digestBits)

theorem claimCore_closed {a} (hk : k.Ok num(level) a) {Fit} (hG : k.C.Good (P := P) = Fit)
    (hp : 2 ^ num(fpBits) ≤ P.p) : ClaimCore C (proofs C.hashes c k) Fit (claimBound k.cv P.nMain) :=
  fun M B T hB => (claimCore (hyp hk hG) M B T hB).trans (add_le_add le_rfl
    ((badErr_le hp _).trans_eq (by rw [show T + 3 + (3 + P.nMain) = T + 6 + P.nMain by omega])))

theorem claimCore₂_closed {a} (hk : k.Ok num(level) a) {Fit} (hG : k.C.Good (P := P) = Fit)
    (hp : 2 ^ num(fpBits) ≤ P.p) : ClaimCore₂ C (proofs C.hashes c k) Fit
      fun h T => keyErr k.cv h + 9 * (T + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits) :=
  fun M B h T hB' hB => (claimCore₂ (hyp hk hG) M B h T hB' hB).trans (add_le_add le_rfl
    ((badErr_le hp _).trans_eq (by rw [show T + 3 + (3 + P.nMain) = T + 6 + P.nMain by omega])))

/-- The bound after `qH` queries and `n` points. -/
noncomputable def zeroBound (qH _u n : ℕ) : ℝ≥0∞ := 9 * (qH + 6 * n + 7 : ℕ) ^ 3 / 2 ^ num(digestBits)

open Suites

protected theorem _root_.Sylvanite.SuiteId.claimCore (s : SuiteId) : ClaimCore s.C (proofs s.C.hashes s.cl s.key)
    s.priv.Good (claimBound s.key.cv s.P.nMain) :=
  claimCore_closed s.keyOk s.good (by cases s <;> decide +kernel)

end Sylvanite.Quantum.Claim
