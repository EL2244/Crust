import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.Live
import Sylvanite.Proof.Math.Live.EndSuites
/-! The reference experiments of the witnesses fail with probability at most `err` for each honest session. -/
open ENNReal
namespace Sylvanite.Witness.Live
open Final Final.Model Suites Bridge
set_option maxRecDepth 8000

protected noncomputable abbrev _root_.Sylvanite.SuiteId.err (s : SuiteId) : ℝ≥0∞ := (1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (0 + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + (2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231)

protected theorem _root_.Sylvanite.SuiteId.once (s : SuiteId) {t xs} (h : Allowed s.P.nMain s.tagged t xs) :
    Pr (out (unif _) (once (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) t xs) []) (· = false) ≤ s.err := by
  rw [once_eq _ h, pr_false_eq, ← rom_hon]
  exact s.correctness (q := 0) (fun _ _ => .pure ..) le_rfl

protected theorem _root_.Sylvanite.SuiteId.witCorrect (s : SuiteId) {t xss} (hx : xss ≠ []) (h : ∀ xs ∈ xss, Allowed s.P.nMain s.tagged t xs) :
    1 - xss.length * s.err ≤ (rom _ _).run (hon (Omu.correct (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) t xss)) true :=
  correct_ge (laws _ s.lens) hx fun xs m => s.once (h xs m)

protected theorem _root_.Sylvanite.SuiteId.witDefined (s : SuiteId) {t x xs} (hx : x ∈ xs) (h : Allowed s.P.nMain s.tagged t xs) :
    1 - s.err ≤ (rom _ _).run (hon (Omu.defined (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) t x)) true :=
  defined_ge (laws _ s.lens) hx (s.once h)

protected theorem _root_.Sylvanite.SuiteId.usable (s : SuiteId) {t xs} (h : Allowed s.P.nMain s.tagged t xs) :
    1 - s.err ≤ (rom _ _).run (hon (Prober.usable (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) t xs)) true :=
  usable_ge (laws _ s.lens) (s.once h)

protected theorem _root_.Sylvanite.SuiteId.works (s : SuiteId) {t x xs} (h : Allowed s.P.nMain s.tagged t (x :: xs)) : 1 - s.err ≤ works (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) t x xs :=
  works_ge (laws _ s.lens) (s.once h)

end Sylvanite.Witness.Live
