import Sylvanite.Spec.QuantumRed
/-!
`Thin.playWith`, the game of the reductions of `Thin` with any experiment `Run` on the published key, and
`Thin.Starts`, the bound on the start before it.
-/
namespace Sylvanite.Final
open Cost Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N)

variable (C N) in
/-- An experiment on the published key and the table of strings, with calls for symbols. -/
abbrev Run := (C.suite N).Pub → Log Bytes (RB Bytes Block) → (C.suite N).Sym Bool

/-- `Thin.play` with `run` as the experiment. -/
noncomputable def Thin.playWith (run : Run C N) : Cost.Play P := fun k₁ A mat =>
  Comp.coin ((U.start A mat).run (semG fun _ => 0) {}) >>= fun o => o.1.elim (pure false) fun k =>
    (run k o.2.pub).subst fun q => Comp.ask (q.2 + q.1 ⬝ᵥ k₁)

/-- At most `size` operations that can add an entry to a table, and no symbol call, before the experiment starts. -/
def Thin.Starts (size : ℕ) : Prop := ∀ A mat, (U.start A mat).Cost wEntry size ∧
  (U.start A mat).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0

end Sylvanite.Final
