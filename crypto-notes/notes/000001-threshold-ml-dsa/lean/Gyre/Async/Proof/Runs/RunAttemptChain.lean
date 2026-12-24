import Gyre.Async.Proof.Runs.RunAttemptDef

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

theorem openedAll_chain {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ}
    {s : Sid ℕ A} {D : Stmts ℕ A} {y : Proc ℕ A} :
    ∀ n, (∀ k < n, y.openedAt s (.pre k) = some (preVal c s D k)) →
      y.openedAll s ((List.range n).map Step.pre) = some (chainPre c s D n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := openedAll_chain n fun k hk => h k (by omega)
    unfold Proc.openedAll at ih ⊢
    rw [List.range_succ, List.map_append, List.mapM_append, ih]
    simp [h n (by omega), chainPre_succ]

end JoinRun
end Gyre.Async
