import Sylvanite.Spec.Suite
import Sylvanite.Witness.ClientPlain
import Sylvanite.Witness.ClientPlainNum
import Sylvanite.Witness.ClientSuites
/-! P192T: clients that skip the key proof lose request privacy. -/
open ENNReal
namespace Sylvanite.Suites
open Witness Final Final.Scheme
set_option maxRecDepth 8000

theorem P192T_plain_of {e α δ} (hA : Alive seeded_P192T SuiteId.P192T.codec e α δ) (he : e ≤ 1 / 100) (t : suite_P192T.H.Tag)
    {x₀ x₁ : suite_P192T.Inputs} (hx : SameLengths (SuiteId.P192T.codec.inputs x₀) (SuiteId.P192T.codec.inputs x₁)) (hne : x₀ ≠ x₁) :
    ∃ A, Few A ∧ 7 / 10 ≤ (scheme SuiteId.P192T.codec (changed SuiteId.P192T.codec (checkNothing (S := suite_P192T))
      suite_P192T.finalize id) Privacy.cP192T.Good SuiteId.P192T.bridge).privAdv (M := Final.rom _ _) A :=
  have ⟨i, hi⟩ := Function.ne_iff.1 hne
  plain_lost SuiteId.P192T.facts SuiteId.P192T.small_clientsuites hA he P192T_faithful rfl (by decide +kernel) P192T_typically i
    (Δ := num(plainD_P192T)) (E := num(plainE_P192T)) (by rw [P192T_t_l1]; decide +kernel) (by decide) (by decide +kernel) t hx hi

end Sylvanite.Suites
