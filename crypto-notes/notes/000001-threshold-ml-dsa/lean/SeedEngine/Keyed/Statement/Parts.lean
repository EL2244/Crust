import SeedEngine.Keyed.Statement.Worlds

/-! # The engine on seeds: several streams under one label

One label of `Statement.Keys` stands for all streams of a seed under a name. `proofs/seed-engine.md` and `specs/seed-engine.md` give these streams
labels of their own, three in the specification: sources, masks and blinds. This file takes the terms to a function `F₀` on such
*base* labels. With long streams, `F₀` gives one key of a generator at each long base label. -/
noncomputable section
namespace SeedEngine.Keyed
open Finset Function Classical Common Setting

/-- Base labels with their streams. The stream of a label is the tuple of the streams of its parts, and no base label is a part twice. -/
structure Parts (L : Type) (Y : L → Type) where
  B : Type
  [base : Fintype B]
  Z : B → Type
  [fin : ∀ b, Fintype (Z b)] [some : ∀ b, Nonempty (Z b)]
  count : L → ℕ
  part : (l : L) → Fin (count l) → B
  apart : Injective fun x : Σ l, Fin (count l) => part x.1 x.2
  join : (l : L) → ((i : Fin (count l)) → Z (part l i)) ≃ Y l

attribute [instance] Parts.base Parts.fin Parts.some

/-- Runs `n` programs in order and collects their values, each of its own type. -/
def every {Q : Type} {R : Q → Type} : (n : ℕ) → {β : Fin n → Type} → ((i : Fin n) → Prog Q R (β i)) → Prog Q R ((i : Fin n) → β i)
  | 0, _, _ => pure finZeroElim
  | n + 1, _, f => do
    let a ← f 0
    let v ← every n fun i => f i.succ
    pure (Fin.cons a v)

namespace Parts
variable {O L Key : Type} {RO : O → Type} {Y : L → Type} (π : Parts L Y)

/-- The function on labels that a function on base labels gives. -/
def joined (F₀ : Key → (b : π.B) → π.Z b) (k : Key) (l : L) : Y l := π.join l fun i => F₀ k (π.part l i)

/-- Asks for each part of a label and joins the streams. -/
def asking : (c : O ⊕ L) → Prog (O ⊕ π.B) (Two RO π.Z) (Two RO Y c)
  | .inl y => call (R := Two RO π.Z) (.inl y)
  | .inr l => π.join l <$> every (π.count l) fun i => call (R := Two RO π.Z) (.inr (π.part l i))
end Parts

/-- **From labels to base labels.** The term for the joined function is exactly a term for `F₀`. -/
def InParts : Prop := ∀ (O L Key : Type) (RO : O → Type) (Y : L → Type) [Fintype L] [Fintype Key] [Nonempty Key] [∀ l, Fintype (Y l)]
  [∀ l, Nonempty (Y l)] (π : Parts L Y) (E : Env O RO) (F₀ : Key → (b : π.B) → π.Z b) (D : Prog (O ⊕ L) (Two RO Y) Prop),
  prf E (π.joined F₀) D = prf E F₀ (D.via π.asking)

/-- **The calls of this solver.** With at most `c` parts for each label it asks at most `c` times as often as `D`, and it calls the other
oracles as often. If long base labels are parts of long labels only, each with at most `c` parts, it asks for at most `c` times as many
distinct ones. -/
def PartCalls : Prop := ∀ (O L : Type) (RO : O → Type) (Y : L → Type) (π : Parts L Y) (D : Prog (O ⊕ L) (Two RO Y) Prop) (c n : ℕ),
  ((∀ l, π.count l ≤ c) → D.Calls Sum.isRight n → (D.via π.asking).Calls Sum.isRight (c * n)) ∧
  (D.Calls Sum.isLeft n → (D.via π.asking).Calls Sum.isLeft n) ∧
  ∀ (long : L → Prop) (long' : π.B → Prop), (∀ l i, long' (π.part l i) → long l) → (∀ l, long l → π.count l ≤ c) →
    Distinct long n D ∅ → Distinct long' (c * n) (D.via π.asking) ∅

/-- **Long streams in the engine, by base labels.** Let the label of a seed under a name have at most `c` parts, and let long base labels be
among these. `F₀` gives a key at each long base label, and `gen` expands it. At other base labels `gen` takes uniform values to uniform
values, as the identity does. Then the terms are one for `F₀` under each hidden key, and `c` for the generator for each hidden seed and
each of at most `n` starts. The specification has `c = 3`. A block cipher as the generator is in `Statement.Counter`, and pages of a hash are
left out. -/
def LongParts : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (π : Parts K.Label K.Ans) (Y₀ : π.B → Type)
  [∀ b, Fintype (Y₀ b)] [∀ b, Nonempty (Y₀ b)] (F₀ : K.Key → (b : π.B) → Y₀ b) (gen : (b : π.B) → Y₀ b → π.Z b)
  (long : π.B → Prop) (c : ℕ), (∀ l i, long (π.part l i) → K.Seeded l) → (∀ l, K.Seeded l → π.count l ≤ c) →
  (∀ b, ¬ long b → expanded gen b = unif _) → ∀ (S : Finset G.Sets) (A : K.Holder Prop) (n : ℕ),
  A.Calls (KCall.mark Call.starts) n →
  let F : K.Fn := π.joined fun k b => gen b (F₀ k b)
  terms X S F ∅ A = ∑ a ∈ hiddenKeys S, prf G.oracle F₀ (((solver X S F ∅ a A).via π.asking).via (expanding gen)) +
    ∑ U ∈ S, ∑ m ∈ range (c * n), prg gen G.oracle (toLabel gen long m ((solver X S F ∅ (.inl U) A).via π.asking))

/-- **The counts are those of Theorem 1.** For an environment of `Statement.Real`, `Counts.Under` is `Counts.Bound`. -/
def KeepsBound : Prop := ∀ (G : Setting) (N : Counts) (α : Type) (A : Prog G.Call (Call.Ans G) α), 
  N.Under id Call.taken A ↔ N.Bound A

end SeedEngine.Keyed
