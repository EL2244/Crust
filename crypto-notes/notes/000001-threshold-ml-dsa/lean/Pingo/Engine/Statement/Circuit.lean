import Pingo.Coin.Statement.Masks

/-! # Pingo's engine: circuits on shared bits

The engine computes the masked coin `d = E + Σ ρ_i mod 2¹³` of an attempt by a circuit on shared bits. A circuit is a list of
*places*. Each place has a round and a *form*, a sum of products of wires plus a linear part. In its round the signers open
the form plus a mask, and the reply plus the mask is a new wire, the *shown* value of the place. The thirteen *open* places
have no mask, and their replies are the bits of `d`.

This file defines a general circuit for one attempt and the three properties that the theorem on the engine reads: a place
reads earlier rounds only (`Reads`), the true replies hide behind matched values (`Ordered`, Lemma C3 (a) for the places of
the circuit), and the open places give `d` (`Computes`, Lemma C1). The circuit for the coin is in `Statement.Coin`.

**Model.** A form is evaluated over any commutative ring of characteristic 2, on any assignment of the drawn values and the
masks. A signer evaluates it on its points, in a field. The *value* of a form is its evaluation on the shared bits. The
properties speak of values. Nothing here is a premise. -/
noncomputable section
namespace Pingo.Engine
open Finset Function Classical

/-- A bit, with addition modulo 2. -/
abbrev Bit := ZMod 2

/-- A bit as an element of a ring of characteristic 2. -/
def up (R : Type) [CommRing R] [CharP R 2] : Bit →+* R := ZMod.castHom (dvd_refl 2) R

/-- Bit `l` of a score. -/
def digit (d : Coin.Score) (l : Fin 13) : Bit := if d.val.testBit l then 1 else 0

/-- The score with the given bits, lowest first. -/
def number (b : Fin 13 → Bit) : Coin.Score := ∑ l : Fin 13, 2 ^ l.val * ((b l).val : Coin.Score)

/-- A term of a wire: the constant 1, a drawn bit, or the shown value of a place. -/
inductive Src (I P : Type)
  | one
  | drawn (i : I)
  | shown (p : P)

/-- A wire is a sum of terms. -/
abbrev Wire (I P : Type) := List (Src I P)

/-- The drawn bits of an attempt: the fair bits, and the bit `β_{a,l}` of the mask of the active signer in slot `a`. -/
abbrev In (Fair : Type) (T' : ℕ) := Fair ⊕ Fin T' × Fin 13

/-- A circuit for one attempt with `T'` active signers. -/
structure Circuit (T' : ℕ) where
  /-- The names of the fair bits. -/
  Fair : Type
  /-- The names of the places. -/
  P : Type
  [fair : Fintype Fair]
  [places : Fintype P]
  /-- The places in the order of sending. -/
  order : List P
  round : P → ℕ
  /-- The last round of the circuit. -/
  depth : ℕ
  /-- The open places, from the lowest bit of `d` on. -/
  out : Fin 13 → P
  /-- The products of a form, with the factors in order. -/
  prods : P → List (Wire (In Fair T') P × Wire (In Fair T') P)
  /-- The linear part of a form is this wire plus the wires of `scaled`. -/
  lin : P → Wire (In Fair T') P
  /-- Wires whose coefficient is the reply at a place, which is public. -/
  scaled : P → List (P × Wire (In Fair T') P)
  /-- The coin as a function of the fair bits. -/
  coin : (Fair → Bit) → ℕ

attribute [instance] Circuit.fair Circuit.places

namespace Circuit
variable {T' : ℕ} (C : Circuit T')

/-- The place is open. -/
def Open (p : C.P) : Prop := ∃ l, C.out l = p

section Eval
variable {R : Type} [CommRing R] [CharP R 2] (x : In C.Fair T' → R) (μ : C.P → R) (e : C.P → Bit)

/-- The mask of a place, which is zero at an open place. -/
def mask (p : C.P) : R := if C.Open p then 0 else μ p

/-- A term, for the drawn values `x`, the masks `μ` and the replies `e`. The shown value is the reply plus the mask. -/
def src : Src (In C.Fair T') C.P → R
  | .one => 1
  | .drawn i => x i
  | .shown p => up R (e p) + C.mask μ p

/-- A wire. -/
def wire (w : Wire (In C.Fair T') C.P) : R := (w.map (C.src x μ e)).sum

/-- The linear part `ℓ_p` of the form of a place. -/
def linear (p : C.P) : R :=
  C.wire x μ e (C.lin p) + ((C.scaled p).map fun s => up R (e s.1) * C.wire x μ e s.2).sum

/-- The form `φ_p` of a place. -/
def form (p : C.P) : R := ((C.prods p).map fun t => C.wire x μ e t.1 * C.wire x μ e t.2).sum + C.linear x μ e p

/-- `φ_p + μ_p`, which the round of the place opens. On values it is the *true reply* of the place. -/
def opened (p : C.P) : R := C.form x μ e p + C.mask μ p
end Eval

/-- All products of the circuit with their places, by place in the order of sending and then by product. -/
def products : List (C.P × Wire (In C.Fair T') C.P × Wire (In C.Fair T') C.P) :=
  C.order.flatMap fun p => (C.prods p).map fun t => (p, t)

/-- The form of `p` reads the reply at `q`: in a wire, or as a coefficient. -/
def Uses (p q : C.P) : Prop :=
  (∃ t ∈ C.prods p, .shown q ∈ t.1 ∨ .shown q ∈ t.2) ∨ .shown q ∈ C.lin p ∨ ∃ s ∈ C.scaled p, s.1 = q ∨ .shown q ∈ s.2

/-- `d = E + Σ_a Σ_l 2^l β_{a,l}` modulo `2¹³`, from the drawn bits of an attempt. -/
def target (x : In C.Fair T' → Bit) : Coin.Score :=
  (C.coin fun i => x (.inl i)) + ∑ a : Fin T', number fun l => x (.inr (a, l))

/-- The order lists each place once, the thirteen open places differ, each round lies between 1 and the last one, and each
place reads replies of earlier rounds only. -/
def Reads : Prop :=
  C.order.Nodup ∧ (∀ p, p ∈ C.order) ∧ Injective C.out ∧ (∀ p, 1 ≤ C.round p ∧ C.round p ≤ C.depth) ∧
    ∀ p q, C.Uses p q → C.round q < C.round p

/-- Lemma C3 (a) for the places of the circuit. Take a slot `a`, and *match* each masked place to its mask and the open place
`l` to the bit `β_{a,l}`. Fix a round `r`, any replies, true or false, and all values but those matched to places of rounds up
to `r`. Then the true replies of these places fix these values. -/
def Ordered : Prop :=
  ∀ (a : Fin T') (r : ℕ) (e : C.P → Bit) (x x' : In C.Fair T' → Bit) (μ μ' : C.P → Bit),
    (∀ i, x (.inl i) = x' (.inl i)) →
    (∀ b l, b ≠ a ∨ r < C.round (C.out l) → x (.inr (b, l)) = x' (.inr (b, l))) →
    (∀ p, r < C.round p → μ p = μ' p) →
    (∀ p, C.round p ≤ r → C.opened x μ e p = C.opened x' μ' e p) →
    x = x' ∧ ∀ p, ¬ C.Open p → μ p = μ' p

/-- Lemma C1, on values. If the replies at all masked places are true, the replies at the open places are all true exactly
if they are the bits of `d`. -/
def Computes : Prop :=
  ∀ (x : In C.Fair T' → Bit) (μ e : C.P → Bit), (∀ p, ¬ C.Open p → e p = C.opened x μ e p) →
    ((∀ l, e (C.out l) = C.opened x μ e (C.out l)) ↔ ∀ l, e (C.out l) = digit (C.target x) l)

/-- The distribution of the coin on fair bits. -/
def law : PMF ℤ := (Common.unif (C.Fair → Bit)).map fun r => (C.coin r : ℤ)

/-- The three properties that the theorem on the engine reads. -/
def Good : Prop := C.Reads ∧ C.Ordered ∧ C.Computes

end Circuit
end Pingo.Engine
