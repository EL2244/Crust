import Common.Ladder.Witness.Problems
/-! # The signer's log keeps each request, LWE compares with a uniform value, and a random oracle keeps its answers

Three clauses that the plays of `Witness/Problems` leave open, since these make one request, test one known secret and call no oracle twice. -/
noncomputable section
namespace Common.Ladder.Problems

/-- After any log the signing oracle gives the signer's answer, notes it and keeps each earlier entry. So a replay of the first of two
requests wins neither game. -/
def LogKeeps : Prop :=
  (∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) sk m log, Prod.fst <$> Γ.oracle sk (.inr m) log = Γ.sign sk m ∧
    Leaves (fun r => (m, r.1) ∈ r.2 ∧ ∀ e ∈ log, e ∈ r.2) (Γ.oracle sk (.inr m) log)) ∧
  let B : either.Forger (Bytes × Bool) := fun _ => .ask (.inr []) fun _ => .ask (.inr [0]) fun _ => pure ([], false)
  either.euf .closed B = 0 ∧ either.suf .closed B = 0
/-- On one bit, a map with the constant value `b` is told by the test for `b` with advantage 1/2, for both values of `b`. -/
def UniformSide : Prop := ∀ b : Bool, lwe .closed (pure ()) (fun _ _ => b) (pure ()) (fun _ t => pure (t = b)) = 1 / 2
/-- A random oracle gives its first answer again. -/
def OracleKeeps : Prop := ∀ (Q : Type) (R : Q → Type) (ν : (x : Q) → PMF (R x)) (x : Q),
  (Env.random ν).Pr (do let a ← call x; let b ← call x; pure (a = b)) = 1

theorem logKeeps : LogKeeps := by
  refine ⟨fun Q R Γ sk m log => ?_, (pr_pure _).trans (if_neg (by simp)), (pr_pure _).trans (if_neg fun h => h.2 (.tail _ (.head _)))⟩
  simp only [SigScheme.oracle]
  induction Γ.sign sk m with
  | ret s => exact ⟨rfl, by simp, fun e h => by simp [h]⟩
  | draw p k ih => exact ⟨congrArg (Prog.draw p) (funext fun b => (ih b).1), fun b => (ih b).2⟩
  | ask x k ih => exact ⟨congrArg (Prog.ask x) (funext fun b => (ih b).1), fun b => (ih b).2⟩
theorem uniformSide : UniformSide := fun b => by
  have one : Env.closed.Pr (sample (pure ()) >>= fun _ => pure True) = 1 := pr_eq_one _ fun s r hr => by
    obtain ⟨a, -, hr⟩ := mem_bind.1 hr
    obtain rfl := mem_pure.1 hr
    trivial
  simp only [lwe, pure_bind]
  rw [one, coin_half (· = b) (by cases b <;> simp)]
  norm_num
theorem oracleKeeps : OracleKeeps := fun Q R ν x => by
  show ((Env.random ν).law (.ask x fun a => .ask x fun b => .ret (a = b)) True).toReal = 1
  simp [Env.law, Env.random, lawWith, PMF.map, PMF.bind_bind, Function.comp_def]
end Common.Ladder.Problems
