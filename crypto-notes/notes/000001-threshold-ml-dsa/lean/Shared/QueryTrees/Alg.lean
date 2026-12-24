import Shared.QueryTrees.Mean
/-! # Oracle algorithms

An adversary with its coins fixed is a tree of queries. `Alg I O α` is such a tree: it asks queries of type `I`, goes on
with answers of type `O`, and ends with a value. A randomized adversary is a distribution on trees, so a bound that holds
for every tree holds for it too (`Shared.QueryTrees.Prog` proves this for the programs of `Common.Prog`). Running time is no
part of a tree, and `Alg.Bound` counts queries. -/
open scoped ENNReal
namespace Shared.QueryTrees

/-- A deterministic oracle algorithm: it returns a value, or asks a query and goes on with the answer. -/
inductive Alg (I O α : Type) : Type
  | ret (a : α) : Alg I O α
  | ask (i : I) (k : O → Alg I O α) : Alg I O α

/-- The table of a lazily sampled oracle, newest entry first. -/
abbrev Table (I O : Type) := List (I × O)

namespace Alg
variable {I O α β : Type}

/-- Runs one algorithm, and then a second one on its result. -/
def bind : Alg I O α → (α → Alg I O β) → Alg I O β
  | ret a, f => f a
  | ask i k, f => ask i fun o => (k o).bind f

/-- The result when the oracle is the fixed function `G`. -/
def run (G : I → O) : Alg I O α → α
  | ret a => a
  | ask i k => run G (k (G i))

/-- The queries asked, in order, when the oracle is the fixed function `G`. -/
def asked (G : I → O) : Alg I O α → List I
  | ret _ => []
  | ask i k => i :: asked G (k (G i))

/-- On every path the algorithm asks at most `n` queries that meet `p`. Repeated queries count. -/
def Bound (p : I → Prop) : ℕ → Alg I O α → Prop
  | _, ret _ => True
  | n, ask i k => (p i → ∃ m, n = m + 1 ∧ ∀ o, Bound p m (k o)) ∧ (¬ p i → ∀ o, Bound p n (k o))

variable [DecidableEq I] [Fintype O] [Nonempty O]

/-- Lazy sampling: a known query is answered from the table, and a new one gets a uniform value. -/
noncomputable def lazy : Alg I O α → Table I O → PMF (α × Table I O)
  | ret a, D => PMF.pure (a, D)
  | ask i k, D =>
    match D.lookup i with
    | some o => lazy (k o) D
    | none => (PMF.uniformOfFintype O).bind fun o => lazy (k o) ((i, o) :: D)
end Alg

/-- The result when a host with a state answers the queries: `h s i` is the answer to `i` in state `s` and the next state. -/
def runWith {I A S α : Type} (h : S → I → A × S) : Alg I A α → S → α
  | .ret a, _ => a
  | .ask i k, s => runWith h (k (h s i).1) (h s i).2

section Tables
variable {I O : Type} [DecidableEq I]
/-- No query occurs twice in the table. -/
def Table.NodupKeys (D : Table I O) : Prop := (D.map Prod.fst).Nodup
/-- Every entry of `D` is an entry of `D'`. -/
def Table.Sub (D D' : Table I O) : Prop := ∀ i o, D.lookup i = some o → D'.lookup i = some o
/-- The function `G` agrees with the table. -/
def Table.Extends (G : I → O) (D : Table I O) : Prop := ∀ i o, D.lookup i = some o → G i = o
/-- The function `G`, overwritten by the table. -/
def Table.ovr (D : Table I O) (G : I → O) : I → O := fun i => (D.lookup i).getD (G i)
end Tables

end Shared.QueryTrees
