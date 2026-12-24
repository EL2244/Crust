import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Math.Final.DefinedSuites
import Sylvanite.Proof.Math.Live.EndSuites
import Sylvanite.Proof.Impl.Final.Defined
/-! Steps towards the claims of Challenge/Rom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Bridge Suites Impl sylvanite_core ENNReal
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.apiSecure (s : SuiteId) : Code.Secure s.D s.rust.id s.plain :=
  Code.secure (fun O h => @SuiteId.code O h s _) (s.secure _)

protected theorem _root_.Sylvanite.SuiteId.apiVerifiable (s : SuiteId) (hv : s.verifiable) : Code.Verifiable s.D s.rust.id s.plain :=
  Code.verifiable (fun O h => @SuiteId.code O h s _) (s.verifiable' hv _)

protected theorem _root_.Sylvanite.SuiteId.apiDefined (s : SuiteId) : s.D.Defined id ((s.D.spec.mapLeak id).play s.D.good Rom)
      s.plain s.blindBits s.tagBits ∧
    Code.Defined s.D s.rust.id s.plain s.blindBits s.tagBits :=
  ⟨s.specDefined id, Code.defined (fun O h => @SuiteId.code O h s _) (s.specDefined _)⟩

/-- **Correctness**, with a random oracle and `q` hash queries by `A`. -/
protected theorem _root_.Sylvanite.SuiteId.apiLive (s : SuiteId) {A} {q T : ℕ} (hq : ∀ s' pk, (A s' pk).QBound q) (hT : q + 2 ^ 42 ≤ T) :
    Rom.run (Model.hon (s.D.spec.honest (Allowed s.P.nMain s.tagged) A)) false
      ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 :=
  s.correctness hq hT

/-- **Blind returns** under every key that loads, with its proof or in short form. -/
protected theorem _root_.Sylvanite.SuiteId.returns (s : SuiteId) {A} {q T : ℕ} (hq : A.QBound q) (hT : q + 2 ^ 40 ≤ T) :
    Rom.run (Model.hon (s.D.spec.blinds (Allowed s.P.nMain s.tagged) A)) false
      ≤ 1 / 2 ^ s.blindBits + (q + 2 ^ 12 + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 :=
  s.liveness hq hT

protected theorem _root_.Sylvanite.SuiteId.shipped (s : SuiteId) (twice : Bool) :
    (Code.api s.D s.rust.id twice Hashing.shake).play s.D.good (fixed Hash.shakeBlock) =
      (s.D.spec.mapLeak Code.noAttempt).play s.D.good (fixed Hash.shakeBlock) :=
  (s.apiSecure.1 twice _ _).1

end Sylvanite.Headline
