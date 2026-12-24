import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.QServers
import Sylvanite.Proof.Math.Quantum.QLeak
import Sylvanite.Proof.Math.Quantum.QBundle
import Sylvanite.Proof.Math.Quantum.QTight
import Sylvanite.Proof.Math.Quantum.DevSylv
import Sylvanite.Proof.Math.Final.SecureSuites
/-! The quantum claims for the suites. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum
set_option maxRecDepth 8000

theorem qsimErr_le (b qH qL qS qF U : ℕ)
    (h : qH + 2 ^ 10 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ U) :
    qsimErr b qH qL qS qF ≤ qS * (2 ^ b)⁻¹ + qsimRest U := by
  have a : qsimU qH qL qS qF ≤ U := by unfold qsimU; omega
  have c : (U : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits / 2 + 29) ≤ U ^ 2 / 2 ^ num(level) := by gcongr <;> norm_num
  rw [qsimErr, qsimRest]
  grw [a, c]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} (setup) {k : Numbers}
  {Leak : Type} (f : ℕ → Leak) (M : Reg Bytes)

theorem data_qprivate (c : T.QTightCores k.b) :
    Data.QPrivate ((T.data setup).qplay f M) k 12 (T.data setup) f :=
  QPrivate.mapLeak f ((c.bundle M).qprivate (w := 10) (by norm_num))

theorem data_qverifiable (c : T.QTightCores k.b) (d : T.QDevBits k.e) :
    Data.QVerifiable ((T.data setup).qplay f M) k 12 (T.data setup) f :=
  QVerifiable.mapLeak f ((c.bundle M).qverifiable (w := 10) (devCore_apart T.W T.Good T.β (d _)) _)

end

protected theorem _root_.Sylvanite.SuiteId.data (s : SuiteId) : s.setting.data (s.setup ·) = s.D := rfl

protected theorem _root_.Sylvanite.SuiteId.qClientCores (s : SuiteId) : s.setting.QClientCores s.simBits :=
  ⟨s.lens, s.clientCores.costs, s.clientCores.main, show s.key.cv ≤ 500 by cases s <;> decide +kernel,
    ⟨_, s.q_simCore, qsimErr_le _⟩,
    s.q_bindCore (loads_attempts s.setting.costPk.verify)
      (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel),
    s.q_keyCore (loads_attempts s.setting.costPk.verify)
      (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel)⟩

protected theorem _root_.Sylvanite.SuiteId.qTightCores (s : SuiteId) : s.setting.QTightCores s.simBits :=
  ⟨s.qClientCores, s.q_simTight, s.q_simFit, fun hc => s.q_keyAll
    ((loads_attempts s.setting.costPk.verify).mono (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel))
    (keyFree_attempts _) hc le_rfl⟩

protected theorem _root_.Sylvanite.SuiteId.qprivate (s : SuiteId) {Leak} (f : ℕ → Leak) (M) :
    s.D.QPrivate (s.D.qplay f M) s.plain 12 f :=
  s.data ▸ data_qprivate (T := s.setting) (k := s.plain) (s.setup ·) f M s.qTightCores

protected theorem _root_.Sylvanite.SuiteId.qverifiable (s : SuiteId) (hv : s.verifiable) {Leak} (f : ℕ → Leak) (M) :
    s.D.QVerifiable (s.D.qplay f M) s.plain 12 f :=
  s.data ▸ data_qverifiable (T := s.setting) (k := s.plain) (s.setup ·) f M s.qTightCores ((s.q_devCore hv) _ _)

end Sylvanite.Suites
