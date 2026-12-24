import Refine.Ogive.Witness.Worked.Key
import Refine.Ogive.Witness.Worked.Open
/-! # What the worked key shows on its matrix -/
namespace Refine.Ogive.Witness.Worked
open Common RimeTwin
open Fips204 (ml65 real toMat expandA)
open Refine.Mldsa (used)

/-- The pieces give the key and μ, both attempts open to their phases, and Combine gives a signature in the second attempt. -/
theorem finished : ∃ B, expandA ml65 real used dealt.rho = some B ∧ Keyed (toMat B) dealt [] (Rime.ascii "m1") ∧
    Opens (toMat B) dealt try0 ∧ Opens (toMat B) dealt try1 ∧
    ∃ z s, Rime.combine (toMat B) (rests q 6 23 dealt.sum) (rests 16 6 4 try1.high) try1.ct (ballOf try1.ball) z = some s := by
  obtain ⟨B, f, e, hf, h⟩ := matrixT_spec key_check
  obtain ⟨B', g, e', hg, k⟩ := matrixT_spec open_check
  obtain rfl := Option.some.inj (e.symm.trans e')
  rw [Bool.and_eq_true, Bool.and_eq_true] at k
  obtain ⟨s, hs, -⟩ := RimeReal.combines_spec hg k.2
  exact ⟨B, e, keys_spec hf h, opens_spec hg k.1.1, opens_spec hg k.1.2, _, s, hs⟩
end Refine.Ogive.Witness.Worked
