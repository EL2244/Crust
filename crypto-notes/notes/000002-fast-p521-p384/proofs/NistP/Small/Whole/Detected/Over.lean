import NistP.Small.Init.SavedBy
import NistP.Kernel.All
/-! # Listed cases over the functions that the calls of the assembly perform, with the routines in place -/
namespace NistP.Small.Text
open Isa Isa.Core Isa.X86

/-- As `JoinedAt`, for the texts of l, each with its function and length: nothing is asked of routines any more.  Run i on the words x finds the return address and the saved registers e i x. -/
def EndsAt (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) (l : List (Edge.Program × ℕ × ℕ)) : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ (J e : ℕ → List W → List W) control, (∀ i x, (J i x).length = memoryWords) → ∀ x ∈ l,
      AnswersWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i (trailed (D.runOf i).all (e i x) x)).getD · 0)) J control) C D X x.1 x.2.1 x.2.2

theorem JoinedAny.endsAt [Routines] {env p A call C D D₀ R X wide paces l} (j : JoinedAny env p A call C D D₀ R X wide paces) (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) (b : below D₀)
    (h : ∀ x ∈ l, AnswersOver C D R X x.1 x.2.1 x.2.2) : EndsAt env p A call C D X wide paces l :=
  let ⟨g, a, o⟩ := j.behind d b
  ⟨j.1, g, a, fun J e control k x m => (o J e control k).2.1 _ _ _ (h x m)⟩

open Lean Elab in
/-- The text, function and length of a theorem that ends in `AnswersOver` -/
elab "listed% " n:ident : term => do
  let some t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type.find? (·.isAppOf ``AnswersOver) | throwError "no case"
  let a := t.getAppArgs
  Meta.mkAppM ``Prod.mk #[a[5]!, ← Meta.mkAppM ``Prod.mk #[a[6]!, a[7]!]]

end NistP.Small.Text
