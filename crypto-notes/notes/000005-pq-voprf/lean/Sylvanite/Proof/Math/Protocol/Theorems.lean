import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.Math.Protocol.Theorems
import Sylvanite.Proof.Math.Protocol.Closed
import Sylvanite.Proof.Math.Protocol.Client.Popriv1
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Math.Privacy.Suites
import Sylvanite.Proof.Math.Live.Rates
/-!
The security theorems for each suite, in the random-oracle model with typed oracles and uniform
coins. Module-LWE and the power-residue PRF enter only through `Setup.hard`.
-/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts

protected theorem _root_.Sylvanite.SuiteId.keyTries256 (s : SuiteId) : s.P.keyTries = 256 := by cases s <;> rfl

protected theorem _root_.Sylvanite.SuiteId.blindTries32 (s : SuiteId) : s.P.blindTries = 32 := by cases s <;> rfl

protected theorem _root_.Sylvanite.SuiteId.tagged_eq (s : SuiteId) : s.tagged = (s.P.e != 0) := by cases s <;> rfl

protected theorem _root_.Sylvanite.SuiteId.points_eq (s : SuiteId) : s.points = s.P.nMain + s.P.nChk := by cases s <;> rfl

protected theorem _root_.Sylvanite.SuiteId.client (s : SuiteId) : s.suite.ClientHyp (s.clOk.sim (H := s.C.hashes)) s.priv.Good
    s.cl.cp s.key.cv (epsZkCl s.zk) epsExt ((s.viewUnits : ℕ) / 2 ^ 116) ((s.encUnits : ℕ) / 2 ^ 116)
    (wideMax s.P) (64 * wideMax s.P) :=
  s.C.clientHyp s.clOk s.keyOk (s.clZk _) s.privFits
    ⟨s.blindFits, s.maskFits.1, s.maskFits.2.1, by cases s <;> decide +kernel, by cases s <;> rfl, by cases s <;> exact ⟨rfl, rfl⟩⟩
    (by cases s <;> rfl) (by cases s <;> rfl) s.good (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.omuHyp (s : SuiteId) (A : s.suite.OmuAdv) (DL) : OmuHyp (s.setup A DL) s.cl.cp s.cl.cv s.key.cp s.key.cv
    epsExt epsZkPk (maskLoss (s.mask / 1000)) (1 + (s.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax s.P) (64 * wideMax s.P) :=
  s.C.omuHyp _ _ _ s.noWrap (fun _ => s.fold) (s.clExtracts _)
    s.maskHides
    s.expands A DL

/-- The terms that KeyGen's restarts multiply. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.omuCore (s : SuiteId) (A : s.suite.OmuAdv) (DL : PMF s.suite.Logs) (qH qE qV : ℕ) : ℝ≥0∞ :=
  epsZkPk (2 ^ 41 + qH) + (2 ^ 41 : ℕ) / Fintype.card Digest
    + maskLoss (s.mask / 1000) ((s.setup A DL).hard (1 + (s.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords))
      + s.suite.statTerms (1 + (s.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax s.P) (64 * wideMax s.P) qH qE qV)

/-- One-more unforgeability when one KeyGen attempt succeeds with probability at least `a`. -/
protected theorem _root_.Sylvanite.SuiteId.omu_rate (s : SuiteId) (A : s.suite.OmuAdv) {qH qE qV : ℕ} (hA : A.Bounded qH qE qV) {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (ha : ∀ L, s.suite.Leftover (2 ^ 41) L →
      a ≤ Pr (s.suite.keyAttempt.run s.suite.rom L) fun o => o.1.isSome = true) :
    s.suite.omuAdv A ≤ epsExt (qH + qE * s.cl.cv)
      + s.omuCore A (s.suite.startLogs s.P.keyTries s.suite.noLogs) qH qE qV / a :=
  omu_le_rate (s.omuHyp A _) rfl hA (by cases s <;> decide +kernel) ha0 ha

/-- **One-more unforgeability.** -/
protected theorem _root_.Sylvanite.SuiteId.omu (s : SuiteId) (A : s.suite.OmuAdv) {qH qE qV : ℕ} (hA : A.Bounded qH qE qV) :
    s.suite.omuAdv A ≤ epsExt (qH + qE * s.cl.cv)
      + ENNReal.ofReal s.factor * s.omuCore A s.start qH qE qV :=
  (s.omu_rate A hA (by cases s <;> simp) s.keyRate_le).trans_eq (by rw [div_rate _ (by cases s <;> decide)])

protected theorem _root_.Sylvanite.SuiteId.viewTries (s : SuiteId) : s.suite.Tries (s.viewUnits + s.encUnits + 1) s.viewBits := .inr ⟨s.dummyRate, s.tries, s.dummyRate_le, by cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.simTries (s : SuiteId) : s.suite.Tries (s.viewUnits + s.encUnits + 1 + s.encUnits + 1) s.simBits := .inr ⟨s.dummyRate, s.tries, s.dummyRate_le, by cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.sel (s : SuiteId) (hv : s.verifiable) : s.suite.SelSound (2 ^ s.e)⁻¹ := by
  cases s
  · exact absurd hv (by decide)
  iterate 2 exact Consts.selSound_single _ _ rfl (by decide +kernel) rfl fun _ a b => (SuiteId.fold _ a b).le
  exact consts_B192.selSound_B192 _ rfl (by decide +kernel) rfl rfl rfl

end Sylvanite.Suites
