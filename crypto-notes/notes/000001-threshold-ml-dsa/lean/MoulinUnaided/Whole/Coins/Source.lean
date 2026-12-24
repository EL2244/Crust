import MoulinUnaided.Whole.Coins.Marking
/-! # Counting messages and keying draws by a naming

This module extends a game with a count of its messages. A message is a call
that a given predicate does not mark. The module defines how a naming treats
draw number j of a step. From the state, the count and the message, the
naming either gives that draw a key or leaves it fresh. A marking follows a
naming when the draws of the first and the last step stay fresh and each
other step keys its draws by the naming. The module states two propositions
without proofs. First, each naming gives a marking that follows it. Second,
adding the count changes no chance. The bound for a game whose draws are
keyed twice lies in `Both`. There a first marking keys the draws of the
game, and a second marking keys the draws of the counted new game. No claim
states that, for any finite set of distributions and any δ above 0, there
are readings within δ that are defined for every distribution in the set. -/
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common
variable {ι L I Q α β Z : Type} {R : Q → Type} {V : Z → Type}

/-- The game `Γ` with a count of its messages added to its state. The count starts at 0 and grows by one at each call that
`o` does not mark. The final step ignores the count. -/
def counted (Γ : Game I R α) (o : Q → Bool) : Game I R α :=
  ⟨Γ.σ × ℕ, Γ.Z, Γ.V, Γ.ν, fun i => (fun y => (y.1, y.2, 0)) <$> Γ.first i,
    fun x s => (fun r => (r.1, r.2, if o x then s.2 else s.2 + 1)) <$> Γ.host x s.1, fun a s => Γ.last a s.1⟩
def keyBy (name : ℕ → Option ι) : ℕ → Prog (Empty ⊕ Z) (Two Nothing V) β → Keyed ι Unit V β
  | _, .ret b => .ret b
  | j, .draw p k => match name j with
    | some c => .ask (.inl (c, (), p.map (code p))) fun n : ℕ => keyBy name (j + 1) (k (value p n))
    | none => .draw p fun b => keyBy name (j + 1) (k b)
  | j, .ask (.inr z) k => .ask (.inr z) fun v => keyBy name j (k v)
  | _, .ask (.inl e) _ => e.elim
def Named {Γ : Game I R α} {o : Q → Bool} (name : Γ.σ × ℕ → Q → ℕ → Option ι) (m : Marking ι Unit (counted Γ o)) : Prop :=
  m.first = keyBy (fun _ => none) 0 ((counted Γ o).first ()) ∧ (∀ a s, m.last a s = keyBy (fun _ => none) 0 ((counted Γ o).last a s)) ∧
  ∀ x s, m.host x s = keyBy (name s x) 0 ((counted Γ o).host x s)
def Counts : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o,
  (∀ (ι : Type) name, ∃ m : Marking ι Unit (counted Γ o), Named name m) ∧ ∀ A, (counted Γ o).chance A = Γ.chance A
end MoulinUnaided.Whole.Draws
