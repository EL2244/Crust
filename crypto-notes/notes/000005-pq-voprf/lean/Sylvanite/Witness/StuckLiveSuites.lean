import Sylvanite.Spec.Suite
import Sylvanite.Witness.StuckLiveTyped
import Sylvanite.Witness.LiveSuites
import Sylvanite.Witness.ClientLost
/-! In every suite, a client with a stuck generator loses POPRIV1, and its password if the dictionary is small: the bound is
empty from 32 passwords on. -/
open ENNReal
namespace Sylvanite.Witness.Pop1
open Final Final.Model Suites Bridge Privacy
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

theorem apart_of {S : Suite} {Z : Seeding S} {ε : ℝ≥0∞} (h : ∀ r t x₀ x₁, x₀ ≠ x₁ →
    fails (Witness.keyed fun sk => Witness.differ (Z := Z) r t x₀ x₁ ⟨sk.kid, sk.full⟩) ≤ ε) :
    Apart Z ε := fun r t x₀ x₁ ne => by
  refine le_trans (fails_mono fun T => ?_) (h r t x₀ x₁ ne)
  simp only [failsAt, apart, Witness.keyed, fullKey, bind_assoc, bind_map_left, eval_bind, pr_bind_ex]
  refine ex_mono _ fun s _ => ex_mono _ ?_
  rintro (_ | ⟨_, sk⟩) -
  · exact le_rfl
  simp only [Witness.differ, Option.map_some, Option.elim, eval_bind, pr_bind_ex]
  refine ex_mono _ fun a _ => ex_mono _ fun b _ => ?_
  by_cases e : a.map Prod.fst = b.map Prod.fst
  · have : a.map (·.1.ct) = b.map (·.1.ct) := by
      simpa [Option.map_map, Function.comp_def] using congrArg (Option.map (·.ct)) e
    simp [e, this]
  · simp [e]

theorem apart_num : (2 ^ 65 + 16) * unit76 + 8 * unit76 ≤ 1 / 2 ^ 10 := by
  refine le_trans (le_of_eq ?_) (units_le (n := 2 ^ 65 + 24) (by norm_num))
  push_cast; ring

theorem twice_num : (1 : ℝ≥0∞) - 1 / 2 ^ 9 = 1 - 2 * (1 / 2 ^ 10) := by
  rw [pow_succ' 2 9, one_div (2 * _), ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]

protected theorem _root_.Sylvanite.SuiteId.pop1Apart (s : SuiteId) : Apart s.seeded (1 / 2 ^ 10) := apart_of fun r t _ _ ne =>
  (differ_fails s.facts s.small_clientsuites s.alive t ne r).trans apart_num

protected theorem _root_.Sylvanite.SuiteId.stuckPop1 (s : SuiteId) {t x₀ x₁} (h₀ : Allowed s.P.nMain s.tagged t x₀) (h₁ : Allowed s.P.nMain s.tagged t x₁)
    (hl : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) :
    let S := stuckRnd (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β)
    1 - 1 / 2 ^ 9 ≤ S.popriv1Adv (M := rom _ _) (looker t x₀ x₁ (replays S t x₀)) :=
  twice_num ▸ syl_stuck_popriv1 s.lens s.pop1Apart (s.tagged_eq ▸ h₀) (s.tagged_eq ▸ h₁) hl ne

protected theorem _root_.Sylvanite.SuiteId.stuckPw (s : SuiteId) {t} {l : List Bytes} {len} (hn : l.Nodup) (h2 : 2 ≤ l.length)
    (hl : ∀ x ∈ l, x.length = len) (h : ∀ x ∈ l, Allowed s.P.nMain s.tagged t (List.replicate s.P.nMain x)) :
    let S := stuckRnd (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β)
    1 - l.length ^ 2 * (1 / 2 ^ 10) ≤
      S.pwAdv (M := rom _ _) 0 (1 / l.length) (watcher S (dict l h2) t l) :=
  syl_stuck_dict s.lens s.pop1Apart hn h2 hl (s.tagged_eq ▸ h)

end Sylvanite.Witness.Pop1
