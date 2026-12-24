import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunOpen

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

def chainPre (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) : ℕ → List (Step × List A)
  | 0 => []
  | k + 1 => chainPre c s D k ++
      [(.pre k, padded s.f (trueVals c s ⟨[D], [], none, chainPre c s D k⟩ (.pre k) 0))]

def preVal (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (k : ℕ) : List A :=
  padded s.f (trueVals c s ⟨[D], [], none, chainPre c s D k⟩ (.pre k) 0)

theorem chainPre_succ (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (k : ℕ) :
    chainPre c s D (k + 1) = chainPre c s D k ++ [(.pre k, preVal c s D k)] := rfl

end JoinRun
end Gyre.Async
