import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Math.Sponge.Suites
import Sylvanite.Proof.Math.Sponge.Live
import Sylvanite.Proof.Math.Live.EndSuites
import Sylvanite.Proof.Math.Final.Recall
import Sylvanite.Proof.Math.Sponge.Defined
import Sylvanite.Proof.Impl.Final.Perm
/-! Steps towards the claims of Challenge/Keccak.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Bridge Suites Impl sylvanite_core ENNReal
set_option maxRecDepth 8000

/-- At Keccak-f the sponge of the statements is SHAKE256. At a random permutation it is indifferentiable from a
random oracle on messages of up to `l` blocks, with advantage at most `slack`. -/
theorem sponge (l : ℕ) : Shake.sponge.hash Shake.keccakPerm = Hash.shakeBlock ∧
    Shake.sponge.Indiff l slack :=
  ⟨Shake.hash_keccak, slack_eq ▸ Shake.sponge.indiff l⟩

protected theorem _root_.Sylvanite.SuiteId.perm_code (s : SuiteId) (twice : Bool) (l : ℕ) (hl : 2 ^ 15 ≤ l) :
    Code.ShipsKeccak s.D s.rust.id twice ∧
    s.D.SecureP l Code.noAttempt (Code.permPlay s.D s.rust.id twice) s.plain :=
  ⟨Code.shipsKeccak twice fun O h => @SuiteId.code O h s _,
    s.secureP _ hl fun π => @SuiteId.code _ (Hashing.perm π) s _ twice⟩

protected theorem _root_.Sylvanite.SuiteId.perm_code_verifiable (s : SuiteId) (hv : s.verifiable) (twice : Bool) (l : ℕ) (hl : 2 ^ 15 ≤ l) :
    s.D.VerifiableP l Code.noAttempt (Code.permPlay s.D s.rust.id twice) s.plain :=
  s.verifiableP _ hl hv fun π => @SuiteId.code _ (Hashing.perm π) s _ twice

protected theorem _root_.Sylvanite.SuiteId.perm_defined (s : SuiteId) (twice : Bool) (l : ℕ) (hl : 2 ^ 15 ≤ l) :
    DefinedP l (Code.permPlay s.D s.rust.id twice) (s.D.spec.mapLeak Code.noAttempt)
      s.plain (Allowed s.P.nMain s.tagged) s.blindBits s.tagBits :=
  s.tagged_eq ▸ (s.specDefined _).perm (carries s.fits s.proofFits s.small s.lazyFits s.lazySizes
    (by cases s <;> decide) _ _ hl fun π => @SuiteId.code _ (Hashing.perm π) s _ twice) (exactPrice_le' l)

protected theorem _root_.Sylvanite.SuiteId.perm_live_code (s : SuiteId) (twice : Bool) (l : ℕ) (hl : 2 ^ 15 ≤ l) (q T : ℕ) (hT : q + 2 ^ 42 ≤ T) :
    (∀ A, (∀ s' pk, Shake.sponge.Bounded l (A s' pk) q) →
      Shake.sponge.honestFails (fun π => Code.api s.D s.rust.id twice (Hashing.perm π))
        (Allowed s.P.nMain s.tagged) A ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 + slack (q + 2 ^ 57)) ∧
    ∀ A, Shake.sponge.Bounded l A q →
      Shake.sponge.blindFails (fun π => Code.api s.D s.rust.id twice (Hashing.perm π))
        (Allowed s.P.nMain s.tagged) A ≤ 1 / 2 ^ s.blindBits + (q + 2 ^ 12 + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 + slack (q + 2 ^ 57) :=
  ⟨fun _ h => honestFails_le s.fits s.proofFits s.small s.lazyFits s.lazySizes _ _ hl (fun π => @SuiteId.code _ (Hashing.perm π) s _ twice)
      (fun _ _ a => a.2.2.1.le.trans (by cases s <;> decide)) h fun _ hq => s.correctness hq hT,
    fun _ h => blindFails_le s.fits s.proofFits s.small s.lazyFits s.lazySizes _ _ hl (fun π => @SuiteId.code _ (Hashing.perm π) s _ twice)
      h fun _ hq => s.liveness hq (le_trans (by gcongr <;> norm_num) hT)⟩

end Sylvanite.Headline
