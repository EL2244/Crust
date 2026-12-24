import Aggregate.Callers.Statement.Built
import Aggregate.Built.Statement.OnCalls
/-! # The rules for callers at the built circuit of two layers -/
noncomputable section
namespace Aggregate.Callers
open Classical Common Finset Form Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Built
open Aggregate.Iop.Mod.Fidelity.End
open Fips204 (real)

/-- **`OnLayers` at the built circuit.** The last term for each key is the event among calls of the inner hash that start at the
list's salt (`Built.Struck`). It has no reduction on the fixed hash. -/
def OnCalls (X : Texts Bytes) : Prop := X.Lawful → ∀ F₀ file P sol, SolverOk sol → Premises F₀ file P →
  ∀ b S U kept (A : Caller (form (fixed F₀ file P sol) b S) U) n, (∀ pk T s, (A pk T s).Calls (·.isRight) n) →
  let M := (reduce X kept A).machine
  let aim (u : Fin U) (pk : Fin U → Bytes) := KeyLists.addr (pk u)
  let rest := ∑ u, (mlwe (tester M (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))) +
    (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + (player M (aim u) (· = u)).wins (Struck F₀ file P sol b S)) +
    ends X kept A (End.Clashes X)
  ends X kept A (End.Wins X kept) ≤ Outer.error n + rest ∧
    ends X kept A (End.Misled X kept (reading _ b S)) ≤ 2 * Outer.error n + rest
end Aggregate.Callers
