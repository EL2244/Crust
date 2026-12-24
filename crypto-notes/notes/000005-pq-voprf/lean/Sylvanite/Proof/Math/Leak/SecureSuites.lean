import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.Secure
import Sylvanite.Proof.Math.Leak.CoreSuites
import Sylvanite.Proof.Math.Leak.KeyOne
import Sylvanite.Proof.Math.Final.LazySuites
/-! The claims of Spec/Leak/Data.lean for the suites. -/
namespace Sylvanite.Suites
open Final Nizk
set_option maxRecDepth 8000

protected noncomputable def _root_.Sylvanite.SuiteId.numbersL (s : SuiteId) : Numbers := ⟨(s.nums.loss + 1 : ℕ), s.simBits - 1, s.e⟩

protected theorem _root_.Sylvanite.SuiteId.oneBoundL (s : SuiteId) : s.setting.OneBoundL (s.setup ·) s.shows
      (Leak.keptShown _ s.cl s.key) s.numbersL.K := fun A qH qE qV U b h => by
  have x := s.leak_one s.tenth b h Data.emptyTag
  have z := (s.setting.one_le Data.emptyTag (s.redKey_bounded b)).2
  have := Nat.mul_le_mul_right qE s.serverCores.cv
  exact ⟨x.1, fun pk π => ⟨(z pk π).1.mono (by omega), (z pk π).2⟩,
    x.2.mono (le_of_eq (by rw [s.points_eq]; ring))⟩

protected theorem _root_.Sylvanite.SuiteId.secureL (s : SuiteId) :
    s.D.SecureL (s.D.specL.play s.D.good Rom) s.numbersL ∧
      s.D.LazySecureL s.numbersL :=
  s.D.secureL (T := s.setting) (setup := (s.setup ·)) rfl (n := s.numbersL) s.leakCores
    (lazierL s.fits s.proofFits s.small s.lazyFits _) (n₀ := s.numbers)
    s.clientCores s.serverCores (by cases s <;> decide +kernel) s.oneBoundL

protected theorem _root_.Sylvanite.SuiteId.verifiableL (s : SuiteId) (hv : s.verifiable) :
    s.D.VerifiableL (s.D.specL.play s.D.good Rom) s.numbersL ∧
      s.D.LazyVerifiableL s.numbersL :=
  s.D.verifiableL (T := s.setting) (setup := (s.setup ·)) rfl (n := s.numbersL)
    s.leakCores (lazierL s.fits s.proofFits s.small s.lazyFits _) (s.devBitsL hv)

end Sylvanite.Suites
