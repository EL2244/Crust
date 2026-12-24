import Common.Layer
/-! # Games, and counts of a layer's calls

A game is a layer with nothing below it: it runs an adversary once, answers its calls from private random oracles, and
returns a verdict. -/
noncomputable section
namespace Common
open Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V₀ : Z₀ → Type}

abbrev Nothing : Empty → Type := fun _ => Unit
/-- A program with no calls. -/
abbrev Closed := Prog Empty Nothing
/-- A game runs an adversary and returns its verdict. Its random oracles are its private ones. -/
abbrev Game (I : Type) {Q : Type} (R : Q → Type) (α : Type) := Layer I R α Unit Nothing Bool
/-- The probability that a program with no calls returns true. -/
def odds (p : Prog Empty Nothing Bool) : ℝ := (fixed (fun _ => ()) p true).toReal
/-- The probability that `A` wins the game. -/
def Game.chance (Γ : Game I R α) (A : I → Prog Q R α) : ℝ := odds (Γ.run A ())
/-- On each path `A` sends at most `N` messages, which are the calls that `o` does not mark. -/
def Sends (o : Q → Bool) (A : I → Prog Q R α) (N : ℕ) : Prop := ∀ i, Law.Calls (!o ·) (A i) N

namespace Hop
/-- A program on oracles, as code of a game. -/
def lower {Z : Type} {V : Z → Type} (p : Prog Z V α) : Prog (Empty ⊕ Z) (Two Nothing V) α := p.via fun z => call (Sum.inr z)
/-- Code of a game, as a program on its oracles. -/
def raise (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : Prog Z V β := p.via fun | .inl e => e.elim | .inr z => call z
/-- The run of a first step, a host and a last step around an adversary. -/
def play (first : Prog Z V (I × σ)) (host : (x : Q) → σ → Prog Z V (R x × σ)) (last : α → σ → Prog Z V β)
    (A : I → Prog Q R α) : Prog Z V β := first >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2
/-- The routine draws nothing, its calls below are marked by `o'`, and it weighs at most `m` if such a call weighs `k` and a
private call 1. -/
def Weigh (o' : Q' → Bool) (k : ℕ) : Prog (Q' ⊕ Z) (Two R' V) β → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask (.inl x) f, m => o' x ∧ k ≤ m ∧ ∀ r, Weigh o' k (f r) (m - k)
  | .ask (.inr _) f, m => 1 ≤ m ∧ ∀ r, Weigh o' k (f r) (m - 1)
/-- A caller of a box has no input and returns its own verdict. -/
abbrev Caller {Q : Type} (R : Q → Type) := Unit → Prog Q R Bool
end Hop
open Hop
/-- A game from code on its oracles. -/
def Game.on (ν : (z : Z) → PMF (V z)) (first : Prog Z V (I × σ)) (host : (x : Q) → σ → Prog Z V (R x × σ))
    (last : α → σ → Prog Z V Bool) : Game I R α :=
  ⟨σ, Z, V, ν, fun _ => lower first, fun x s => lower (host x s), fun a s => lower (last a s)⟩
def Game.play (Γ : Game I R α) : (I → Prog Q R α) → Prog Γ.Z Γ.V Bool :=
  Hop.play (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)

/-! ## Counts of a layer's calls -/
section Counts
variable (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool)
/-- An oracle call keeps the state and weighs at most `c k`. A layer that forwards a call or makes `k₀` private calls has
`c k = max k k₀`. -/
def Layer.Profile (c : ℕ → ℕ) : Prop := ∀ x s, o x → ∃ f, L.host x s = (·, s) <$> f ∧ ∀ k, Weigh o' k f (c k)
def Layer.Mine (c : Q' ⊕ L.Z → Bool) : Prog Q R α → L.σ → ℕ → Prop
  | .ret a, s, n => Law.Calls c (L.last a s) n
  | .draw p k, s, n => ∀ b ∈ p.support, Layer.Mine c (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Layer.Mine c (k r) s n else Law.Spends c (L.host x s) n fun r m => Layer.Mine c (k r.1) r.2 m
/-- In its first step, its answers to messages and its last step, the layer makes at most `n` calls that `c` marks. Here an oracle call gets any answer and
leaves the state as it was, so the count holds for a run if the layer keeps its state at such calls, as `Profile` asks. -/
def Layer.Own (c : Q' ⊕ L.Z → Bool) (A : I → Prog Q R α) (n : ℕ) : Prop :=
  ∀ i, Law.Spends c (L.first i) n fun y m => L.Mine o c (A y.1) y.2 m
/-- Marks on the calls below alone, and on private calls alone. -/
abbrev onBelow (c : Q' → Bool) : Q' ⊕ Z → Bool := Sum.elim c fun _ => false
abbrev onSide (c : Z → Bool) : Q' ⊕ Z → Bool := Sum.elim (fun _ => false) c
/-- Each step makes at most `w` calls that `c` marks, on states that meet `Inv`, which the steps keep. -/
structure Layer.Steps (c : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (w : ℕ) : Prop where
  first : ∀ i, Law.Spends c (L.first i) w fun y _ => Inv y.2
  host : ∀ x s, ¬ o x → Inv s → Law.Spends c (L.host x s) w fun y _ => Inv y.2
  last : ∀ a s, Inv s → Law.Calls c (L.last a s) w
/-- `left s m` calls are enough from the state `s` with `m` messages to come. -/
structure Layer.Budget (c : Q' ⊕ L.Z → Bool) (left : L.σ → ℕ → ℕ) (N n : ℕ) : Prop where
  first : ∀ i, Law.Spends c (L.first i) n fun y r => left y.2 N ≤ r
  host : ∀ x s m, ¬ o x → Law.Spends c (L.host x s) (left s (m + 1)) fun y r => left y.2 m ≤ r
  last : ∀ a s m, Law.Calls c (L.last a s) (left s m)
end Counts
end Common
