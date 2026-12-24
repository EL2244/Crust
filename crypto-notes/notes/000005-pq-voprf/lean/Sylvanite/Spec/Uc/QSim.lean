import Sylvanite.Spec.Uc.Quantum
import Sylvanite.Spec.Final.QuantumSim
/-!
Simulators for quantum environments. Such a simulator is a quantum program on the environment's
register joined with one of its own. It forwards the environment's instruments unchanged. While it
answers a query it acts on the environment's register only through the algebra that the query's
permutations and input measurement generate, and in other calls not at all. It sees which query is
made, and through `wake` how many instruments are applied and when. Locality protects a private
register only as far as the queries leave it alone, as the standard query does; for a query whose
commutant is trivial it says nothing. Only queries are counted here, not coins, instruments, memory
or time; each theorem names its simulator.
-/
namespace Sylvanite.Final.Uc
open Quantum Model
variable {Q : Type} (R : Q → Type) (O : Type)

/-- The ideal oracle's answers. -/
abbrev XR : Q ⊕ Point → Type := SumR R fun _ => O
/-- A simulator's classical calls: the oracle, and purchases. -/
abbrev YR : (Q ⊕ Point) ⊕ Triple → Type := SumR (XR R O) fun _ => Option O

/-- A simulator for environments with register `M`. -/
structure QSim (M : Reg Q) (Leak : Type) where
  /-- The joint register is the environment's times `Z`, and starts in a product state. -/
  Z : Type
  [finZ : Fintype Z] [decZ : DecidableEq Z]
  reg : Reg (Q ⊕ Point)
  e : reg.W ≃ M.W × Z
  z₀ : Z
  init_eq : ∀ w, reg.init.1 w = if (e w).2 = z₀ then M.init.1 (e w).1 else 0
  σ : Type
  init : σ
  /-- Work on its own register before an instrument of the environment. -/
  wake : σ → Prog (XR R O) reg ((Q ⊕ Point) ⊕ Triple) (YR R O) σ
  query : Query R M → σ → Prog (XR R O) reg ((Q ⊕ Point) ⊕ Triple) (YR R O) σ
  call : ∀ q : Q ⊕ SimQ, σ →
    Prog (XR R O) reg ((Q ⊕ Point) ⊕ Triple) (YR R O) (SumR R (SimQ.Ans Leak) q × σ)
  wake_local : ∀ s K, (wake s).Commutes (onLeft e K)
  query_local : ∀ q s K, (Op.query q).Commutes K → (query q s).Commutes (onLeft e K)
  call_local : ∀ q s K, (call q s).Commutes (onLeft e K)
attribute [instance] QSim.finZ QSim.decZ

variable {R O} {M : Reg Q} {Leak : Type} (X : QSim R O M Leak)

/-- Counts oracle queries, classical or in superposition, and purchases. -/
def wOracle {M' : Reg (Q ⊕ Point)} : Op (XR R O) M' ⊕ (Q ⊕ Point) ⊕ Triple → ℕ :=
  weight 1 fun _ => 1

/-- At most `a` of them for each hash query and `c q` for the call `q`. -/
structure QSim.Costs (a : ℕ) (c : SimQ → ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost wOracle 0
  query : ∀ q s, (X.query q s).Cost wOracle a
  hash : ∀ q s, (X.call (.inl q) s).Cost wOracle a
  call : ∀ q s, (X.call (.inr q) s).Cost wOracle (c q)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O] [Nonempty O]
  (bytes : O → Bytes) (blank : O)

/-- A call of the simulator's program in the ideal world. -/
noncomputable def QSim.emit : ∀ x : Op (XR R O) X.reg ⊕ (Q ⊕ Point) ⊕ Triple,
    (World.qrom R X.reg bytes blank).M.Adv Triple (fun _ => Option O) (SumR OpR (YR R O) x)
  | .inl o => alone (Comp.ask (Q := Op (XR R O) X.reg ⊕ _) (R := SumR OpR (XR R O)) (.inl o))
  | .inr (.inl q) => alone (hon (Comp.ask q))
  | .inr (.inr p) => Model.call (RG := fun _ => Option O) p

noncomputable def QSim.simulator : Simulator (qrom R M) (World.qrom R X.reg bytes blank) Leak where
  σ := X.σ
  init := X.init
  step
    | .inl (.inl (.act I)), s => (X.wake s).subst (X.emit bytes blank) >>= fun s =>
      (·, s) <$> X.emit bytes blank (.inl (.act (I.onLeft X.e)))
    | .inl (.inl (.query q)), s => ((), ·) <$> (X.query q s).subst (X.emit bytes blank)
    | .inl (.inr q), s => (X.call (.inl q) s).subst (X.emit bytes blank)
    | .inr q, s => (X.call (.inr q) s).subst (X.emit bytes blank)

end Sylvanite.Final.Uc
