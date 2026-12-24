import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Cost.SuiteGauss
import Sylvanite.Spec.Math.Cost.Suites
import Sylvanite.Proof.Math.Cost.Closed
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Math.Cost.Strict
import Sylvanite.Proof.Math.Cost.SampGaussSuites
import Sylvanite.Proof.Math.Protocol.WireTheorems
/-! One-more unforgeability from the programs on strings, for each suite. -/
open ENNReal
namespace Sylvanite.Cost
open Nizk Suite Suites Consts Seeding Bridge

theorem strict_le {n qH qE qV T : ℕ} (hn : n ≤ 512) (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    (qE : ℝ≥0∞) * ((n * (2 * qH + 1) : ℕ) / 2 ^ num(digestBits)) ≤ 3 * T ^ 2 * kap := by
  have : qE * (n * (2 * qH + 1)) ≤ 3 * T ^ 2 := by
    calc _ = (n * qE) * (2 * qH + 1) := by ring
      _ ≤ T * (3 * T) := Nat.mul_le_mul (by nlinarith) (by omega)
      _ = _ := by ring
  rw [div_eq_mul_inv, ← mul_assoc]
  gcongr ?_ * _; exact_mod_cast this

theorem pubErr_le {P : Params} {k : KeyCfg P} (h : k.nCoins * P.q ≤ 2 ^ 80) :
    pubErr k (2 ^ 41) ≤ 2 ^ num(digestBits - 234) * kap := by
  rw [pubErr, div_eq_mul_inv, div_eq_mul_inv, inv_two_pow 320 num(digestBits - 320) rfl, ← mul_assoc, ← mul_assoc,
    ← add_mul]
  gcongr
  exact_mod_cast (by omega : 2 * 2 ^ 41 + k.nCoins * P.q * 2 ^ num(digestBits - 320) ≤ 2 ^ num(digestBits - 234))

set_option maxRecDepth 8000 in
/-- The game of the reductions for the forger `A`; `c` is the code's KeyGen attempt. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.midSteps (s : SuiteId) (c : List Word → Comp Bytes (RB Bytes Block) Bool) (A : Adv s.suite) :
    Play s.suite.P := midPlay (S := s.suite) (Z := s.seeded) s.codec s.bridge s.parts c A

section
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem omu_parts {th : ℕ} {hc : c.Ok} {hn : c.Norms num(level)} {hk : k.Ok num(level) th} {r cR : ℚ} {n b : ℕ}
    {g : List ℕ} (h : C.Fits) (f : ProofFits c k) {W : (C.full c k).Codec} (hW : W.Ok)
    (h₀ : ∀ F DL, OmuHyp (C.setup hc hn hk F DL) c.cp c.cv k.cp k.cv epsExt epsZkPk (maskLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax P) (64 * wideMax P))
    (hx : (c.sys C.hashes).Extracts (fun st K w => w.Short K st.h st.ct) c.extFirst epsExt)
    (hp : (C.full c k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR) →
      (C.full c k).PkHides (KeyCfg.sim hk C.hashes) (gaussZ P.q k.J g b).dist (execLoss cR))
    (hZ : (C.seeded c k).Faithful (C.coinsCl c k) (C.coinsPk c k) epsCoins)
    (hN : (C.full c k).OmuNums r (cR * (1 + 1 / 2 ^ 20)) n (c.cv + (2 * (c.μ + 3) + 3 + 1)))
    (num : 0 ≤ cR ∧ P.q ≤ 2 ^ C.qb ∧ C.qb ≤ 64 ∧ P.N * 256 ≤ 17 * C.B ∧ c.logN < 32 ∧ c.μ ≤ 27 ∧
      256 * (k.cp + 1) ≤ 2 ^ 41 ∧ k.nCoins * P.q ≤ 2 ^ 80 ∧ nAll P * P.N ≤ 2 ^ 20 ∧ P.q ≤ 2 ^ 50 ∧
      (P.e + 2) * P.m ≤ 30 ∧ c.l * (c.logN + 1) ≤ 512)
    {a : ℝ≥0∞} (ha : (C.full c k).KeyRate (2 ^ 41) a) (har : 1 ≤ ENNReal.ofReal r * a)
    {d sd a₀ c₀} (hd : CodeLaw (Consts.bridge h (proofBytes h f)) d sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33)
    {A : Adv (C.full c k)} {qH qE qV T : ℕ} (hA : (eraseW A).Bounded qH qE qV)
    (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    let B := midPlay W (Consts.bridge h (proofBytes h f)) (gaussParts C c k g b) d A
    wireOmuAdv W (Consts.bridge h (proofBytes h f)) (eraseW A) ≤
      n * (∑ i, mlweAdv P (cbdElt P) (Fin P.n) (redB B i)
        + ∑ j, mlweAdv P (cbdElt P) (Fin P.n ⊕ Fin P.m) (redUV B j) + prfAdv P (redPrf B))
      + n * T / 2 ^ num(level) + n * T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := num
  have a1 : ∀ F DL, OmuHyp (S := C.full c k) ⟨F, c.extFirst, KeyCfg.sim hk C.hashes, (gaussZ P.q k.J g b).dist, resample C, DL⟩ c.cp c.cv k.cp k.cv epsExt epsZkPk (execLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax P) (64 * wideMax P) := fun F DL => have h := h₀ F DL
      ⟨h.noWrap, h.fold, h.clCosts, h.pkCosts, hx, h.zk, execLoss_mono _, hp h.hides,
        Cost.full_expands n1 n2 n3 _ _, h.key, h.spread⟩
  have a2 : StrictHyp (gaussParts C c k g b).X _ _ _ _ := C.strictHyp k hc n4
  have a3 : PubHyp (gaussParts C c k g b) (KeyCfg.sim hk C.hashes) (gaussZ P.q k.J g b).dist (resample C) (pubErr k) :=
    pubHyp (zS := gaussZ P.q k.J g b) hk (reads_gaussZ ..)
  have a4 : Fits (Consts.bridge h (proofBytes h f)) (gaussParts C c k g b) := fits ..
  have a5 : hardErr P ≤ 1 / 2 ^ 244 := hardErr_le n8 n9 n10 (hN.p.2.trans (Nat.pow_le_pow_right two_pos (by decide)))
  have a6 : (C.full c k).η = cbdElt P := C.eta_law _ (by omega)
  intro B
  exact omu_mid a1 a6 rfl a2 a3 a4 hW hZ (public_after _ _ _) hN n0 (by clear hN; omega) n6 (pubErr_le n7) a5
    KeyCfg.card_digest KeyCfg.card_digest KeyCfg.card_digest ha har hd hc₀ hA hT (strict_le n11 hT)
end

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.mid (s : SuiteId) {a : ℝ≥0∞} (ha : s.suite.KeyRate (2 ^ 41) a)
    (har : 1 ≤ ENNReal.ofReal s.factor * a) {c sd a₀ c₀} (hc : CodeLaw s.bridge c sd a₀ c₀)
    (hc₀ : c₀ ≤ 2 ^ 33) {A : Adv s.suite} {qH qE qV T : ℕ} (hA : (eraseW A).Bounded qH qE qV)
    (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    wireOmuAdv s.codec s.bridge (eraseW A) ≤
      (s.K : ℕ) * (∑ i, mlweAdv s.suite.P (cbdElt _) (Fin s.suite.P.n) (redB (s.midSteps c A) i)
        + ∑ j, mlweAdv s.suite.P (cbdElt _) (Fin s.suite.P.n ⊕ Fin s.suite.P.m)
          (redUV (s.midSteps c A) j)
        + prfAdv s.suite.P (redPrf (s.midSteps c A)))
      + (s.K : ℕ) * T / 2 ^ num(level) + (s.K : ℕ) * T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 :=
  omu_parts s.fits s.proofFits s.codec_ok s.omuHyp
    (s.clOk.extracts_first_num s.clNorms s.numA) s.pkHides s.faithful
    (by cases s <;> (constructor <;> decide +kernel)) (by cases s <;> decide +kernel) ha har hc hc₀ hA hT

end Sylvanite.Cost
