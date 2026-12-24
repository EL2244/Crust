import Sylvanite.Spec.Suite
import Sylvanite.Witness.Pop1
import Sylvanite.Witness.LiveSuites
/-! POPRIV1 is lost in every suite if requests carry their inputs. -/
open ENNReal
namespace Sylvanite.Witness.Pop1
open Final Final.Model Suites Bridge Witness.Live
set_option maxRecDepth 8000
set_option exponentiation.threshold 500

protected theorem _root_.Sylvanite.SuiteId.pop1Err_le (s : SuiteId) : s.err ≤ 1 / 2 ^ 75 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  cases s <;> norm_num

protected theorem _root_.Sylvanite.SuiteId.carry (s : SuiteId) {t x₀ x₁} (h : Allowed s.P.nMain s.tagged t x₀) (hl : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) :
    1 - 1 / 2 ^ 75 ≤ (carry (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β)).popriv1Adv
      (M := rom _ _) (looker t x₀ x₁ (carries x₀)) :=
  carry_broken _ hl ne ((s.once h).trans s.pop1Err_le)

end Sylvanite.Witness.Pop1
