import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Statement.Circuit.Replay
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

set_option linter.unusedSectionVars false

variable {S : Type} [AddCommGroup S] [Module Fq S] {α : Type} (H : Bytes → Out) (sup : ℕ → S)

theorem opens_append : ∀ (c : Circ S α) (u : ℕ) (X Y : List (List Fq)) (i : ℕ), i ≤ X.length →
    (opens H sup c u (X ++ Y))[i]? = (opens H sup c u X)[i]? := by
  intro c
  induction c with
  | ret a => intro u X Y i _; cases X <;> cases Y <;> simp [opens]
  | coin n k _ => intro u X Y i _; simp [opens]
  | ask x k ih =>
    intro u X Y i hi
    cases x with
    | fresh n => exact ih _ (u + n) X Y i hi
    | hash x => exact ih _ u X Y i hi
    | reveal n v =>
      cases X with
      | nil =>
        obtain rfl : i = 0 := by simpa using hi
        cases Y <;> rfl
      | cons a X =>
        cases i with
        | zero => rfl
        | succ i => exact ih _ u X Y i (by simpa using hi)
    | multiply n x y l =>
      cases X with
      | nil =>
        obtain rfl : i = 0 := by simpa using hi
        cases Y <;> rfl
      | cons a X =>
        cases i with
        | zero => rfl
        | succ i => exact ih _ u X Y i (by simpa using hi)

end Forms
end Gyre.Async.Arith
