import Graupel.Statement.Delivery.Rows
/-! # Graupel: witnesses and controls for the bounds on delivery

The hypotheses can be met, a positive chance of a signature is reached in the model, the two forms differ, and both can
be empty. No claim bounds the advantage of the reduction to the PRF for any PRF, so none shows that a form's left side is
positive at a given PRF. -/
noncomputable section
namespace Graupel.Luck
open Finset Common Graupel.Live Graupel.Control

/-- Some evaluator passes every block, and is right for all keys but a set of chance 2 ^ (-990). So it meets the
hypotheses of both forms with no refusal. It is no program: it finds the key of a table by choice. With it, for each hash
and each honest setting, some PRF gives a valid signature with chance 1 / 50,000 or more, as a plain number. That
PRF ignores its key. It is chosen by averaging for the setting and the message, has no short description, and is not
secure. -/
def Reached : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ Passing E (fun _ => True) 1 0 ∧ ReadsRows E ∧
  (∀ t, batchPasses E t = 1) ∧
  ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → ∃ prf, 1 / 50000 ≤ delivery (E := E) ⟨hash, prf⟩ T N C t I msg
/-- For each set S of halves c1 under sk, some evaluator passes exactly the blocks of tables with halves in S. It is no
program. In the first form its factor is the chance c of S, and both terms on the table are 0. In the second form
η ≥ p (1 - c), so that form says nothing once 1 - c reaches the rate. -/
def ByHalves : Prop := ∀ S : Set rowsSk.R, ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ ReadsRows E ∧
  (∀ T α, E.passes (E.eval T α) ↔ T.halvesSk ∈ S) ∧
  let c := ((unif rowsSk.R).toOuterMeasure S).toReal
  (∀ t a, batchPasses E t = c ∧ advTable (attemptTrial (ownTest E) t a) = 0 ∧ advTable (batchTrial (ownTest E) t) = 0) ∧
    ∀ P p η, Passing E P p η → p * (1 - c) ≤ η
/-- Control: for an evaluator that passes no block, the factor of the first form is 0, and the hypothesis of the second
holds only at p ≤ η. Both bounds then say nothing. -/
def Refusing : Prop := ∀ E : Evaluator, (∀ b, ¬ E.passes b) → (∀ t, batchPasses E t = 0) ∧ ∀ P p η, Passing E P p η → p ≤ η
def Witnesses : Prop := Reached ∧ ByHalves ∧ Refusing
end Graupel.Luck
