import Aggregate.Statement
import Common.Laws

/-!
# An honest prover on the hash

A plan asks cells and reads their values, and searches for a nonce: it asks the cells of nonces 0, 1, ... until a value
is good. Each of its cells is fresh, so each answer is uniform, and the plan fails only if some search finds no good
value. The proof that it ends with is accepted if the check's calls are those of the plan.
-/

noncomputable section
namespace Aggregate.Hashed
open Classical Common

variable {C V O : Type}

/-- A prover's plan. A search has at most `n` tries, and each value is good with chance at least `δ`. -/
inductive Plan (C V O : Type) : Type 1
  | done (o : Option O)
  | ask (c : C) (k : V → Plan C V O)
  | seek (n : ℕ) (δ : ℝ) (cell : ℕ → C) (good : V → Prop) (k : ℕ → V → Plan C V O)

/-- Tries the cells from `i` on. -/
def tries (n : ℕ) (cell : ℕ → C) (good : V → Prop) (k : ℕ → V → Prog C (fun _ => V) (Option O)) (i : ℕ) :
    Prog C (fun _ => V) (Option O) :=
  if i < n then .ask (cell i) fun v => if good v then k i v else tries n cell good k (i + 1) else .ret none
termination_by n - i

/-- The plan as a program. -/
def Plan.run : Plan C V O → Prog C (fun _ => V) (Option O)
  | .done o => .ret o
  | .ask c k => .ask c fun v => (k v).run
  | .seek n _ cell good k => tries n cell good (fun i v => (k i v).run) 0

/-- The plan ends with `o` on the values of `D`, with one good try at each search. -/
def Plan.Reaches (D : C → Option V) : Plan C V O → O → Prop
  | .done o, a => o = some a
  | .ask c k, a => ∃ v, D c = some v ∧ (k v).Reaches D a
  | .seek n _ cell good k, a => ∃ i < n, ∃ v, D (cell i) = some v ∧ good v ∧ (k i v).Reaches D a

/-- No path asks a cell twice, or a cell of `used`. -/
def Plan.Fresh : Plan C V O → Set C → Prop
  | .done _, _ => True
  | .ask c k, used => c ∉ used ∧ ∀ v, (k v).Fresh (insert c used)
  | .seek n _ cell _ k, used => (∀ i < n, cell i ∉ used) ∧ Set.InjOn cell (Set.Iio n) ∧
      ∀ i < n, ∀ v, (k i v).Fresh (used ∪ cell '' Set.Iic i)

variable [Fintype V] [Nonempty V]
/-- The chance of failure is at most `ε`: a search fails with `(1 - δ)^n` at most, where a uniform value is good with
chance `δ` at least, and each path ends with some proof. -/
def Plan.Risk : Plan C V O → ℝ → Prop
  | .done o, ε => o.isSome ∧ 0 ≤ ε
  | .ask _ k, ε => ∀ v, (k v).Risk ε
  | .seek n δ _ good k, ε => 0 ≤ δ ∧ δ ≤ chance (do let v ← sample (unif V); pure (good v)) ∧
      ∃ ε', 0 ≤ ε' ∧ (1 - δ) ^ n + ε' ≤ ε ∧ ∀ i < n, ∀ v, good v → (k i v).Risk ε'

/-- **Completeness on the hash.** Some prover makes at most `n` calls, and its proof is accepted with chance at least
`1 - ε`. The claim names no prover: it may restart within its calls, need not read a witness, and has no bound on its
other work. So `ε` bounds no single run of a specified prover. The statement is fixed before the hash, and the log starts
empty. Plans serve the proofs alone. -/
def Completes {Stmt : Type} (S : ProofSystem Stmt) (x : Stmt) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ P : Prog S.In (fun _ => S.Out) S.Pf, P.Calls (fun _ => true) n ∧ 1 - ε ≤ chance (do
    let (π, log) ← P.serve S.oracle fun _ => none
    let (ok, _) ← (S.verify x π).serve S.oracle log
    pure ok)

end Aggregate.Hashed
