import Gyre.Async.Proof.Runs.RunAttemptDef

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

theorem chainPre_eq (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) :
    ∀ k, chainPre c s D k = (List.range k).map fun j => (Step.pre j, preVal c s D j)
  | 0 => rfl
  | k + 1 => by rw [chainPre_succ, chainPre_eq c s D k, List.range_succ, List.map_append]; rfl

end JoinRun
end Gyre.Async
