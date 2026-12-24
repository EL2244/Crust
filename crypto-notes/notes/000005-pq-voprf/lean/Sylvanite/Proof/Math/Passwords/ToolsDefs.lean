import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Proof.Math.Passwords.Laws
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Math.Oracle.Eager
/-! Definitions for the tools: programs without their effect, fixed functions, and handlers. -/
open ENNReal
namespace Sylvanite

namespace Pw
open Final Final.Model Final.Uc
variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) (blank : O)
  {G G' P P' J α σ : Type} {RG : G → Type} {RG' : G' → Type} {RP : P → Type} {RP' : P' → Type}

/-- One call, with the effect carried out by reads of the oracle. -/
noncomputable def Effect.lower : ∀ q : ((ef.model blank).E ⊕ X) ⊕ G, ef.τ →
    Comp (X ⊕ G) (SumR (RX O) RG) (SumR (SumR (ef.model blank).RE (RX O)) RG q × ef.τ)
  | .inl (.inl e), t => ((ef.impl e.1 t).subst (masked blank e.2)).subst fun x =>
      Comp.ask (Q := X ⊕ G) (R := SumR (RX O) RG) (.inl x)
  | .inl (.inr x), t => (·, t) <$> Comp.ask (Q := X ⊕ G) (R := SumR (RX O) RG) (.inl x)
  | .inr g, t => (·, t) <$> Comp.ask (Q := X ⊕ G) (R := SumR (RX O) RG) (.inr g)

/-- The program as a classical one. -/
noncomputable def Effect.flat (c : (ef.model blank).Adv G RG α) : Comp (X ⊕ G) (SumR (RX O) RG) α :=
  Prod.fst <$> c.sim (ef.lower blank) ef.t₀

/-- An oracle and a private function. -/
abbrev Fns (O : Type) (RP : P → Type) := ∀ q : X ⊕ P, SumR (RX O) RP q

/-- One call under fixed functions. -/
noncomputable def Effect.stepAt (ω : Fns O RP) (q : ((ef.model blank).E ⊕ X) ⊕ P) (t : ef.τ) :
    PMF (SumR (SumR (ef.model blank).RE (RX O)) RP q × ef.τ) := (ef.lower blank q t).eval ω

/-- The outcome under fixed functions. -/
noncomputable def Effect.ev (ω : Fns O RP) (c : (ef.model blank).Adv P RP α) : PMF α :=
  (c.run (ef.stepAt blank ω) ef.t₀).map Prod.fst

section
variable {Q : Type} {R : Q → Type} {M : Model Q R}

/-- Replaces the game calls, without a state. -/
def via (g : ∀ q, M.Adv G' RG' (RG q)) (c : M.Adv G RG α) : M.Adv G' RG' α :=
  c.subst fun
    | .inl q => alone (Comp.ask q)
    | .inr q => g q

/-- The left calls are answered by `F`. -/
def fixP (F : ∀ p, RP p) : ∀ q : P ⊕ P', M.Adv P' RP' (SumR RP RP' q)
  | .inl p => pure (F p)
  | .inr p => Model.call p

/-- A cell with a permutation of its values. -/
abbrev Twist (RP : P → Type) := Σ p, Equiv.Perm (RP p)

/-- The answer goes through the permutation given at the first call on the cell. -/
def twist [DecidableEq P] : ∀ q : Twist RP ⊕ P', Log P (fun p => Equiv.Perm (RP p)) →
    M.Adv (P ⊕ P') (SumR RP RP') (SumR (fun q : Twist RP => RP q.1) RP' q × Log P fun p => Equiv.Perm (RP p))
  | .inl q, L => (fun a => ((L.get q.1).getD q.2 a, if (L.get q.1).isSome then L else q :: L)) <$>
      Model.call (RG := SumR RP RP') (.inl q.1)
  | .inr p, L => (·, L) <$> Model.call (RG := SumR RP RP') (.inr p)

def untwist : ∀ q : Twist RP ⊕ P', M.Adv (P ⊕ P') (SumR RP RP') (SumR (fun q : Twist RP => RP q.1) RP' q)
  | .inl q => Model.call (RG := SumR RP RP') (.inl q.1)
  | .inr p => Model.call (RG := SumR RP RP') (.inr p)

/-- A test of the value of a cell. -/
abbrev Test (RP : P → Type) := Σ p, RP p → Bool

def testReal : ∀ q : Test RP ⊕ P, M.Adv P RP (SumR (fun _ => Bool) RP q)
  | .inl q => q.2 <$> Model.call q.1
  | .inr p => Model.call p

/-- A test of a cell that was not read fails. The state lists the cells read. -/
def testIdeal [DecidableEq P] : ∀ q : Test RP ⊕ P, List P →
    M.Adv P RP (SumR (fun _ => Bool) RP q × List P)
  | .inl q, l => if q.1 ∈ l then (fun a => (q.2 a, l)) <$> Model.call q.1 else pure (false, l)
  | .inr p, l => (·, p :: l) <$> Model.call p

end

/-- A hidden read `inl j` of the point `pt j`. -/
noncomputable def hidden (pt : J → Point) : ∀ q : J ⊕ P, (ef.model blank).Adv P RP (SumR (fun _ => O) RP q)
  | .inl j => alone (hon (Comp.ask (R := RX O) (.inr (pt j))))
  | .inr p => Model.call p

/-- The hidden reads so far, and the points that were read in the open or were open to an effect. -/
def note : ((ef.model blank).E ⊕ X) ⊕ (J ⊕ P) → List J × (Point → Prop) → List J × (Point → Prop)
  | .inl (.inl e), s => (s.1, fun p => s.2 p ∨ ¬ e.2 p)
  | .inl (.inr (.inr p)), s => (s.1, fun p' => s.2 p' ∨ p' = p)
  | .inr (.inl j), s => (j :: s.1, s.2)
  | _, s => s

/-- The program with that record. -/
noncomputable def track {RJ : J ⊕ P → Type} (c : (ef.model blank).Adv (J ⊕ P) RJ α) (s : List J × (Point → Prop)) :
    (ef.model blank).Adv (J ⊕ P) RJ (α × (List J × (Point → Prop))) :=
  c.sim (fun q s => (·, note ef blank q s) <$> Comp.ask q) s

end Pw
end Sylvanite
