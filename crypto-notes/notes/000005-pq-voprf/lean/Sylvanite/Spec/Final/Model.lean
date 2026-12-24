import Sylvanite.Spec.Hash
import Sylvanite.Spec.Oracle
/-!
What a game runs in. Honest parties ask a hash oracle `Q`. The adversary asks it too, and may have
a further effect `E` of its own that the games pass through untouched: nothing for a classical
adversary, operations on a quantum register for a quantum one.
-/
open ENNReal
namespace Sylvanite.Final

abbrev Bytes := List Byte

/-- The meaning of hash queries and of the adversary's own effect. -/
structure Model (Q : Type) (R : Q → Type) where
  E : Type
  RE : E → Type
  σ : Type
  init : PMF σ
  step : ∀ q : E ⊕ Q, σ → PMF (SumR RE R q × σ)
  /-- The number of hash queries that an operation of `E` counts for. -/
  cost : E → ℕ

namespace Model
variable {Q : Type} {R : Q → Type} (M : Model Q R)

/-- A whole game: it asks the hash oracle and passes on the adversary's effect. -/
abbrev Prog := Comp (M.E ⊕ Q) (SumR M.RE R)
/-- A program that also asks the oracles `G` of a game. -/
abbrev Adv (G : Type) (RG : G → Type) := Comp ((M.E ⊕ Q) ⊕ G) (SumR (SumR M.RE R) RG)

/-- The outcome of a game. -/
noncomputable def run {α} (c : M.Prog α) : PMF α := M.init.bind fun s => (c.run M.step s).map Prod.fst

variable {M} {G G' σ α : Type} {RG : G → Type} {RG' : G' → Type}

/-- An honest party's program inside a game. -/
def hon (c : Comp Q R α) : M.Prog α :=
  c.subst fun q => Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inr q)

/-- One call of a game oracle. -/
def call (q : G) : M.Adv G RG (RG q) :=
  Comp.ask (Q := (M.E ⊕ Q) ⊕ G) (R := SumR (SumR M.RE R) RG) (.inr q)

/-- A program that calls no game oracle. -/
def alone (c : M.Prog α) : M.Adv G RG α :=
  c.subst fun q => Comp.ask (Q := (M.E ⊕ Q) ⊕ G) (R := SumR (SumR M.RE R) RG) (.inl q)

/-- Answers the game oracles of `A` with the honest parties `h`. -/
def serve (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) : M.Prog (α × σ) :=
  A.sim (fun
    | .inl q, s => (·, s) <$> Comp.ask q
    | .inr q, s => hon (h q s)) s

/-- Answers the game oracles of `A` by calling those of another game. -/
def wrap (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (A : M.Adv G RG α) (s : σ) : M.Adv G' RG' (α × σ) :=
  A.sim (fun
    | .inl q, s => (·, s) <$> alone (Comp.ask q)
    | .inr q, s => k q s) s

/-- At most `n` hash queries on every path. -/
def Hashes (A : M.Adv G RG α) (n : ℕ) : Prop :=
  A.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 0) n

/-- The weights `w` of the game calls add up to at most `n` on every path. -/
def Calls (A : M.Adv G RG α) (w : G → ℕ) (n : ℕ) : Prop := A.Cost (Sum.elim (fun _ => 0) w) n

end Model

/-- The classical random-oracle model. -/
noncomputable def rom (Q : Type) (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] : Model Q R where
  E := Empty
  RE := Empty.elim
  σ := Log Q R
  init := PMF.pure []
  step
    | .inl e, _ => e.elim
    | .inr q, L => ro (unif R) q L
  cost := Empty.elim

/-- A classical adversary and one fixed function. This model serves to compare code with its
specification; bounds on hash queries mean nothing in it. -/
noncomputable def fixed {Q : Type} {R : Q → Type} (H : ∀ q, R q) : Model Q R where
  E := Empty
  RE := Empty.elim
  σ := Unit
  init := PMF.pure ()
  step
    | .inl e, _ => e.elim
    | .inr q, u => PMF.pure (H q, u)
  cost := Empty.elim

/-- Gives the adversary the effect `E`, whose operations act on a state of their own and may read
the hash function. -/
noncomputable def Model.extend {Q : Type} {R : Q → Type} (M : Model Q R) {E τ : Type} {RE : E → Type}
    (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ : τ) (cost : E → ℕ) : Model Q R where
  E := E
  RE := RE
  σ := τ × M.σ
  init := M.init.map (t₀, ·)
  step
    | .inl e, s => ((h e s.1).run (fun q => M.step (.inr q)) s.2).map fun o => (o.1.1, o.1.2, o.2)
    | .inr q, s => (M.step (.inr q) s.2).map fun o => (o.1, s.1, o.2)
  cost := cost

end Sylvanite.Final
