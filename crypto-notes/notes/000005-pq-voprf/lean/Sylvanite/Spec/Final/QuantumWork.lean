import Sylvanite.Spec.Final.QuantumSim
import Sylvanite.Spec.Final.Lazy
import Sylvanite.Spec.Math.Protocol.Omu.Queries
/-! The work of a quantum simulator, counted in operations and classical reads, not in time:
every operation weighs one, and coins and classical work weigh nothing (see QClaimsRedPrf.lean). -/
namespace Sylvanite.Final
open Quantum Bridge
variable {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} {M : Reg Q} (X : QSim R R' M Leak)

/-- At the weights `w`: `boot` once, until the state is `ready`, then `a` for a superposition
query, `h q` for a classical one and `c` for any other call. -/
structure QSim.Works (w : Op (SimR R') X.reg ⊕ (Q' ⊕ Triple) → ℕ) (ready : X.σ → Bool)
    (boot a : ℕ) (h : Q → ℕ) (c : ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost w (bif ready s then 0 else boot) ∧ (X.wake s).Ends (ready ·)
  query : ∀ q s, (X.query q s).Cost w ((bif ready s then 0 else boot) + a) ∧ (X.query q s).Ends (ready ·)
  call : ∀ q s, (X.call q s).Cost w ((bif ready s then 0 else boot) + q.elim h fun _ => c) ∧
    (X.call q s).Ends (ready ·.2)

/-- A simulator on strings for `u` keys: its queries, all its operations and reads, and its
classical reads of long or spare strings at any prices `v`, which are those that the adversary asks for. -/
def QSim.Cheap {M : Reg Bytes} (X : QSim (RB Bytes Block) (RB Bytes Block) M Leak) (u : ℕ) : Prop :=
  X.Spends num(nonceBlocks + 2) (2 ^ 39) ∧ ∃ ready, X.Works (fun _ => 1) ready (u * 2 ^ 42) num(nonceBlocks + 11) (fun _ => 68) (2 ^ 47) ∧
    ∀ v : Bytes → ℕ, let odd b := if Used b then 0 else v b
    X.Works (Sum.elim (fun _ => 0) (Sum.elim odd fun _ => 0)) ready 0 0 odd 0

end Sylvanite.Final
