import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Math.Live.QNum
import Sylvanite.Proof.Math.Live.EndSuites
import Sylvanite.Proof.Math.Final.SecureSuites
import Sylvanite.Proof.Math.Final.DefinedSuites
import Sylvanite.Proof.Math.Quantum.QDefined
import Sylvanite.Proof.Math.Quantum.PrfSuites
import Sylvanite.Proof.Impl.Final.QLive
/-! Steps towards the claims of Challenge/Live.lean, which states their limits. -/
open ENNReal sylvanite_core
namespace Sylvanite.Headline
open Final Final.Model Suites Impl Quantum Nizk Consts
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.qliveRates (s : SuiteId) : s.setting.QLive s.blindRate s.qblindBits s.tagBits :=
  ⟨⟨s.zk, s.encUnits, by cases s <;> norm_num, by cases s <;> norm_num,
    qfails_of s.client (s.cl_qzk _) (Hvzk.sysSim_steady _ _) s.blindRate_le⟩,
    s.tagFails, rfl, by cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.q_correctness (s : SuiteId) {M} {A : _ → _ → (Qrom M).Prog _} {q T : ℕ} (hq : ∀ s' pk, Asks (A s' pk) q) (hT : q + 2 ^ 42 ≤ T) :
    (Qrom M).run (s.D.spec.honestIn (Allowed s.P.nMain s.tagged) A) false ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.qblindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ s.tagBits + T / 2 ^ num(digestBits / 2 - 9) + T ^ 3 / 2 ^ num(digestBits - 4) :=
  s.tagged_eq ▸ s.qliveRates.honest (Setting.uncut_of s.small) s.codec_inj
    (.of_faithful s.faithful (full_supported ..) (mem_coinsCl _ _ _)) s.keyRate_le s.rateNums.1
    (by clear * -; cases s <;> decide +kernel) s.costs.keyGen hq hT

protected theorem _root_.Sylvanite.SuiteId.q_liveness (s : SuiteId) {M} {A : (Qrom M).Prog _} {q T : ℕ} (hq : Asks A q) (hT : q + 2 ^ 41 ≤ T) :
    (Qrom M).run (s.D.spec.blindsIn (Allowed s.P.nMain s.tagged) A) false ≤ 1 / 2 ^ s.qblindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ s.tagBits + T / 2 ^ num(digestBits / 2 - 9) :=
  s.tagged_eq ▸ s.qliveRates.blinds hq hT

protected theorem _root_.Sylvanite.SuiteId.q_correctness_code (s : SuiteId) (twice) (h : ∀ O, Hashing O) {M} {A : _ → _ → (Qrom M).Prog _} {q T : ℕ} (hq : ∀ s' pk, Asks (A s' pk) q) (hT : q + 2 ^ 42 ≤ T) :
    mean (fun O => (qfixed O M).run ((Code.api s.D s.rust.id twice (h O)).honestIn (M := qfixed O M) (Allowed s.P.nMain s.tagged) A) false)
      ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.qblindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ s.tagBits + T / 2 ^ num(digestBits / 2 - 9) + T ^ 3 / 2 ^ num(digestBits - 4) :=
  (Code.qhonest_mean (D := s.D) (fun O h => @SuiteId.code O h s _) twice h _ A).trans_le (s.q_correctness hq hT)

protected theorem _root_.Sylvanite.SuiteId.q_liveness_code (s : SuiteId) (twice) (h : ∀ O, Hashing O) {M} {A : (Qrom M).Prog _} {q T : ℕ} (hq : Asks A q) (hT : q + 2 ^ 41 ≤ T) :
    mean (fun O => (qfixed O M).run ((Code.api s.D s.rust.id twice (h O)).blindsIn (M := qfixed O M) (Allowed s.P.nMain s.tagged) A) false)
      ≤ 1 / 2 ^ s.qblindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ s.tagBits + T / 2 ^ num(digestBits / 2 - 9) :=
  (Code.qblinds_mean (D := s.D) (fun O h => @SuiteId.code O h s _) twice h _ A).trans_le (s.q_liveness hq hT)

protected theorem _root_.Sylvanite.SuiteId.q_defined (s : SuiteId) (M) : Code.QHolds s.D s.rust.id fun Γ =>
    s.D.QDefined Γ Code.noAttempt s.plain 12 s.qblindBits s.tagBits (M := M) :=
  Code.qholds (D := s.D) (fun O h => @SuiteId.code O h s _)
    (Setting.qdefined (T := s.setting) (setup := (s.setup ·)) (s.qprivate _ M) s.clientCores s.rates s.qliveRates (s.q_kdfCore M))

end Sylvanite.Headline
