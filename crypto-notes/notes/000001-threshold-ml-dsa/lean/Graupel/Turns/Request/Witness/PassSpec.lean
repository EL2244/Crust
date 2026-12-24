import Graupel.Turns.Request.Statement.Release
import Graupel.Turns.Request.Witness.Spec
import Graupel.Witness.Release.Spec
/-! # Graupel with the response on request: controls for the count at a pass

The count at a pass is never earlier than the count at the locks, it can be met while no share of z leaves, and under the
premise on the evaluator it is strictly later after a false value and after true reports, for one attempt and at most four
signers. A record that stays empty meets PassFalse and PassGap too, so they test the value and the bit only together with
PassOften. The forger has unbounded time, as in Graupel/Witness/Release, and asks for no share. No statement here tests the pad inputs or that an entry belongs
to its request. PassConverse carries those controls of Graupel/Witness/Release to this game, for a forger that asks for each
share at once. No statement plays the game in the clear, where each chance moves by ε at most (InClear). -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Graupel.Control

/-- The forger, after a run in which all signers are asked for their locks on the value lie v in place of each sum v. -/
def afterLocks {E : Evaluator} (F : Primitives E) (T N : ℕ) (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Fin P4 → Fin P4) :
    Player F T N (Forgery types) := silent F T N fun i => do
  let _ ← stopped F T N lie i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
/-- Each forgery at the locks is one at a pass. -/
def PassLater : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C A, forge F T N .answered C A ≤ forgePass F T N C A
/-- If all blocks pass, there is a value such that the forger's signature nearly always counts after it is reported. -/
def PassFalse : Prop := Honestly fun E F T N C t I msg => (∀ b, E.passes b) → ∃ v' : Fin P4,
  1 - 56 / P4 ≤ forgePass F T N C (afterLocks F T N t I msg fun _ => v')
/-- For some evaluator inside the premise, which is no program, and each hash and honest setting, some PRF lets a run with
true reports pass with chance 1 / 50,001 or more. The message then counts as signed, although no share of z was asked for.
The PRF is chosen by averaging and is not secure. -/
def PassOften : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧ ∀ hash T N C t I msg,
  #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    ∃ prf, forgePass (E := E) ⟨hash, prf⟩ T N C (afterLocks _ T N t I msg id) ≤ 1 - 1 / 50001
/-- Take one attempt, at most four signers and alike builds that pass all blocks, under each hash and PRF. At the locks the
forger fails with chance near 0.18 or more, whatever is reported, so PassFalse tells the two counts apart. With true reports
it wins more often at a pass than at the locks by near 0.18. The proof finds these runs among those with
a rejected attempt (Graupel/Witness/Release/BitSpec). -/
def PassGap : Prop := Honestly fun E F T N C t I msg => ∀ ε, #I = 1 → #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  (∀ b, E.passes b) → let δ := ε + 2 ^ (-193 : ℝ)
  (∀ lie, forge F T N .answered C (afterLocks F T N t I msg lie) ≤ 1 - (0.18 - δ)) ∧
  forge F T N .answered C (afterLocks F T N t I msg id) + (0.18 - 2 * δ) ≤ forgePass F T N C (afterLocks F T N t I msg id)
end Graupel.OnRequest
