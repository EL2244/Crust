import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.OmuByte
/-! The one-key core for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding Final

/-- The reductions for the one-key forger `A`. `t` is any tag. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.oneRed (s : SuiteId) (t : s.suite.H.Tag) (A : Scheme.OneAdv s.setting.model ℕ) : s.suite.Setup :=
  s.setup (s.setting.forger t A)

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.one (s : SuiteId) {A : Scheme.OneAdv s.setting.model ℕ} {qH qE qV T : ℕ} (h : A.Bounded qH qE qV)
    (hT : qH + 2 ^ 10 * qE + qV + 5 ≤ T) (t) :
    (typed s.setting.W (attempts s.setting.W) s.setting.Good).fresh.omuAdv (Scheme.one A)
      ≤ s.nums.loss * s.assumed (s.oneRed t A) + s.nums.loss * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 4)
        + 1 / 2 ^ 200 ∧
    (s.oneRed t A).redPrf.QBound ((s.points + s.P.nMain) * qE + qV + 1) := by
  obtain ⟨a, b⟩ := s.setting.one_le t h
  have cv : s.setting.cv + 1 ≤ 2 ^ 9 := show s.cl.cv + 1 ≤ 2 ^ 9 by cases s <;> decide +kernel
  have := Nat.mul_le_mul_right qE cv
  rw [← s.hard]
  exact ⟨(a.trans (add_le_add (s.omu _ b) le_rfl)).trans (omu_tight s.seeded (s.oneRed t A)
    s.nums KeyCfg.card_digest KeyCfg.card_digest (by omega)),
    (Setup.redPrf_qbound _ b).mono (le_of_eq (by rw [s.points_eq]; show qE * (s.P.nMain + s.P.nChk) + qV + (qE * s.P.nMain + 1) = _; ring))⟩

end Sylvanite.Suites
