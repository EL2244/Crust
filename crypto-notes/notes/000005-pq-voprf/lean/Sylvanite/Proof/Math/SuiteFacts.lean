import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Cost.StrictIopInst
import Sylvanite.Proof.Math.Live.Rates
import Sylvanite.Proof.Math.Live.TagRates
import Sylvanite.Proof.Math.Nizk.ClientSuites
import Sylvanite.Proof.Math.Privacy.Final
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Math.Protocol.Suites
import Sylvanite.Proof.Math.Renyi.Suites
import Sylvanite.Proof.Math.Protocol.Final
/-! The certificates of each suite, under one name. -/
open ENNReal
namespace Sylvanite.SuiteId
open Suites Nizk
set_option maxRecDepth 8000
variable (s : SuiteId)

protected theorem blind {T : ℕ} (hT : T ≤ 2 ^ num(digestBits - 24)) :
    s.suite.BlindFails T ((s.blindRate : ℕ) / 1000) ∧ s.suite.DummyFails T ((s.dummyRate : ℕ) / 1000) := by
  cases s; exacts [P192T_blind hT, V192_blind hT, V192T_blind hT, B192_blind hT]
protected theorem blindRate_le : s.suite.BlindFails (2 ^ num(digestBits / 2 + 8)) ((s.blindRate : ℕ) / 1000) := by
  cases s; exacts [P192T_blindFails, V192_blindFails, V192T_blindFails, B192_blindFails]
protected theorem dummyRate_le : s.suite.DummyFails (2 ^ num(digestBits - 24)) ((s.dummyRate : ℕ) / 1000) := (s.blind le_rfl).2
protected theorem keyRate_le : s.suite.KeyRate (2 ^ 41) ((s.keyRate : ℕ) / 1000) := by
  cases s; exacts [P192T_keyRate, V192_keyRate, V192T_keyRate, B192_keyRate]
protected theorem keyRateFar : s.suite.KeyRate (2 ^ 45) ((s.keyRate : ℕ) / 1000) := by
  cases s; exacts [P192T_keyRateFar, V192_keyRateFar, V192T_keyRateFar, B192_keyRateFar]
protected theorem tagFails : s.suite.TagFails (2 ^ s.tagBits)⁻¹ := by
  cases s; exacts [P192T_tagFails, V192_tagFails, V192T_tagFails, B192_tagFails]
protected theorem clExtracts (H : Hashes s.P) : (s.cl.sys H).Extracts (fun st K w => w.Short K st.h st.ct) s.cl.extFirst
    fun T => T * ((2 : ℝ≥0∞) ^ num(level))⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits) := s.clOk.extracts_first_num s.clNorms s.numA
protected theorem clZk (H : Hashes s.P) : (s.clOk.sim (H := H)).ZK (fun _ _ _ => True) s.cl.cp
    fun T => ((2 : ℝ≥0∞) ^ s.zk)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) := s.clOk.zk_num s.numA
protected theorem privMatches : Privacy.Matches s.C s.priv := by
  cases s; exacts [Privacy.matches_P192T, Privacy.matches_V192, Privacy.matches_V192T, Privacy.matches_B192]
protected theorem privFits : s.priv.Fits s.P := by
  cases s; exacts [Privacy.fits_P192T, Privacy.fits_V192, Privacy.fits_V192T, Privacy.fits_B192]
protected theorem maskFits : s.C.GaussFits s.C.ladY0 s.C.J0 ∧ s.C.GaussFits s.C.ladY1 s.C.J1 ∧ s.C.GaussFits s.C.ladG s.C.Jg := by
  cases s; exacts [P192T_maskFits, V192_maskFits, V192T_maskFits, B192_maskFits]
protected theorem expands : s.suite.ExpandsUniformly (s.C.fullResample s.cl s.key) := by
  cases s; exacts [P192T_expands, V192_expands, V192T_expands, B192_expands]
protected theorem fold {r : ℕ} (hr : r.Prime) (h : r ∣ s.P.l) : 2 ^ s.P.f < r := by
  cases s; exacts [P192T_fold hr h, V192_fold hr h, V192T_fold hr h, B192_fold hr h]
protected theorem maskHides : s.suite.PkHides (KeyCfg.sim s.keyOk s.C.hashes) (s.C.simZ s.keyOk) (maskLoss (s.mask / 1000)) := by
  cases s
  · exact consts_P192T.pkHides keyCfg_P192T_ok rfl P192T_maskFits.2.2 (by decide +kernel) Math.Renyi.lossOk_P192T (by decide +kernel)
  · exact consts_V192.pkHides keyCfg_V192_ok rfl V192_maskFits.2.2 (by decide +kernel) Math.Renyi.lossOk_V192 (by decide +kernel)
  · exact consts_V192T.pkHides keyCfg_V192T_ok rfl V192T_maskFits.2.2 (by decide +kernel) Math.Renyi.lossOk_V192T (by decide +kernel)
  · exact consts_B192.pkHides keyCfg_B192_ok rfl B192_maskFits.2.2 (by decide +kernel) Math.Renyi.lossOk_B192 (by decide +kernel)

end Sylvanite.SuiteId
