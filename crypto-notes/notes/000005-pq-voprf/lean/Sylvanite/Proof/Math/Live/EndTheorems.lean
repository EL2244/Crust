import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Live.EndNum
import Sylvanite.Proof.Math.Live.Rates
import Sylvanite.Proof.Math.Live.TagRates
/-! Liveness and correctness for each suite, on byte strings with one random oracle. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding Bridge

protected theorem _root_.Sylvanite.SuiteId.codec_inj (s : SuiteId) : s.codec.Inj :=
  codec_inj s.fits.q s.fits.p (cl_words_inj s.fits s.proofFits)
    (proofBytes s.fits s.proofFits).hw

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.honest_of (s : SuiteId) {a f e : ℝ≥0∞} (ha : s.suite.KeyRate (2 ^ 41) a) (hf : s.suite.BlindFails (2 ^ num(digestBits / 2 + 8)) f)
    (he : s.suite.TagFails e) {A : Digest → s.suite.ServerKey → Comp Bytes (RB Bytes Block) (Bytes × List Bytes)} {q T : ℕ}
    (hq : ∀ s' sk, (A s' sk).QBound q) (hT : q + 2 ^ 42 ≤ T) :
    failProb (wireHonestGame s.codec s.bridge A)
      ≤ (1 - a) ^ 256 + f ^ 32 + (q + 128 : ℕ) * e + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 :=
  have h : honestCost s.suite s.cl.cp s.key.cp ≤ 2 ^ 42 := by cases s <;> decide +kernel
  le_of_small (Privacy.Pr_le_one ..) (le_add_right le_add_self) fun hT' =>
    (honest_le _ s.codec_inj s.faithful
      (.of_faithful s.faithful (full_supported ..) (mem_coinsCl _ _ _))
      (.of_faithful s.faithful (mem_coinsPk _ _ _)) s.noWrap s.bounded s.clOk.complete
      (KeyCfg.sys_complete s.keyOk _) s.clOk.costs
      (KeyCfg.sys_costs s.keyOk _) ha (by cases s <;> decide +kernel) hf he s.C.spread hq
      (le_trans (Nat.add_le_add_left h _) hT) hT').trans
    ((honest_closed s.seeded KeyCfg.card_digest s.blindTries32 (by cases s <;> decide +kernel) (Nat.add_le_add_left (by cases s <;> decide +kernel) q)
      ((Nat.add_le_add_left (by cases s <;> decide +kernel) q).trans hT) s.keyTries256).trans_eq
      (by rw [show s.suite.P.keyTries = _ from s.keyTries256, show s.suite.P.blindTries = _ from s.blindTries32]))

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.blinds_of (s : SuiteId) {f e : ℝ≥0∞} (hf : s.suite.BlindFails (2 ^ num(digestBits / 2 + 8)) f) (he : s.suite.TagFails e)
    {A : Comp (Bytes ⊕ s.seeded.Q) (SumR (RB Bytes Block) s.seeded.R) (s.suite.ClientKey × Bytes × List Bytes)}
    {q T : ℕ} (hq : A.QBound q) (hT : q + 2 ^ 39 ≤ T) :
    failProb (wireBlindGame s.codec s.bridge (A.subst s.bridge.lower))
      ≤ f ^ 32 + (q + 128 : ℕ) * e + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 :=
  have h : 3 * (1 + s.suite.P.nMain + s.suite.P.blindTries * s.cl.cp) ≤ 2 ^ 39 := by cases s <;> decide +kernel
  le_of_small (Privacy.Pr_le_one ..) (le_add_right le_add_self) fun hT' =>
    (blind_le _ s.codec_inj s.faithful s.clOk.costs hf he s.C.spread
      hq (le_trans (Nat.add_le_add_left h _) hT) hT').trans ((add_assoc ..).trans_le
      ((add_le_add le_rfl (blind_closed s.seeded KeyCfg.card_digest (by cases s <;> rfl) (by cases s <;> decide +kernel) (Nat.add_le_add_left (by cases s <;> decide +kernel) q)
        ((Nat.add_le_add_left (by cases s <;> decide +kernel) q).trans hT))).trans_eq
      (by simp only [← add_assoc, show s.suite.P.blindTries = _ from s.blindTries32])))

protected theorem _root_.Sylvanite.SuiteId.blinds' (s : SuiteId) {A : Comp (Bytes ⊕ s.seeded.Q) (SumR (RB Bytes Block) s.seeded.R) (s.suite.ClientKey × Bytes × List Bytes)}
    {q T : ℕ} (hq : A.QBound q) (hT : q + 2 ^ 39 ≤ T) :
    failProb (wireBlindGame s.codec s.bridge (A.subst s.bridge.lower))
      ≤ 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 :=
  (s.blinds_of s.blindRate_le s.tagFails hq hT).trans (by
    gcongr; exact pow_le_inv_two_pow (by cases s <;> decide +kernel))

/-- **Correctness.** KeyGen and an honest session succeed, and Finalize returns Evaluate's outputs,
except with this probability. The terms: KeyGen, Blind, the tag hash, collisions and zeros, the coin samplers. -/
protected theorem _root_.Sylvanite.SuiteId.honest (s : SuiteId) {A : Digest → s.suite.ServerKey → Comp Bytes (RB Bytes Block) (Bytes × List Bytes)} {q T : ℕ}
    (hq : ∀ s' sk, (A s' sk).QBound q) (hT : q + 2 ^ 42 ≤ T) :
    failProb (wireHonestGame s.codec s.bridge A)
      ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 :=
  (s.honest_of s.keyRate_le s.blindRate_le s.tagFails hq hT).trans (by
    rw [one_sub_div (b := (1000 - s.keyRate)) (by cases s <;> rfl)]
    gcongr <;> exact pow_le_inv_two_pow (by cases s <;> decide +kernel))

end Sylvanite.Suites
