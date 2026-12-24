import Fips204.Statement.Derived
import Common.Hops.Game
import Quantum.Statement.Model
/-!
# The standard's derived values against quantum forgers

Derived and DerivedBack count classical calls of H. Here the forger calls H in superposition, and its requests for signatures
and its forgery are classical. Its chance in a game is the chance of its classical shadow (Quantum.Statement.Model), since
each layer of a shadow calls every point of its finite register; the games may draw each answer of H when it is first
asked for, as the ideal game does, and keep it in a table. The games, the reductions toReal and toIdeal,
the premises on b and the scope are those of Fips204.Statement.Derived.

The bounds have the form of one-way to hiding (Ambainis, Hamburg and Unruh, CRYPTO 2019, Theorem 3): the roots of the two
chances differ by a term for the calls in superposition, once the smaller events are added inside the root.
-/
set_option autoImplicit false
noncomputable section
namespace Fips204
open Common

/-- The quantum program that runs 𝒜 once, on the registers of 𝒜. It maps its input by inp and the output by out, and answers
each call x by the routine g x, which it runs in superposition inside a layer. -/
def around {I I' Q Q' α α' : Type} {A : Q → Type} {A' : Q' → Type} (𝒜 : Quantum.Attacker I Q A α) (inp : I' → I)
    (g : (x : Q) → Prog Q' A' (A x)) (out : α → α') : Quantum.Attacker I' Q' A' α' :=
  ⟨𝒜.S, 𝒜.start, fun i => (𝒜.tree (inp i)).serve (fun x u => (·, u) <$> g x) (fun a _ => .ret (out a)) ()⟩
/-- Quantum forgers against the standard, and in the ideal games, where H has two parts. -/
abbrev RealReplies : Bytes ⊕ Bytes → Type := Two (fun _ => Long) fun _ => Option Bytes
abbrev IdealReplies : (Bytes ⊕ Bytes) ⊕ Bytes → Type := Two (Two (fun _ => Out) fun _ => Tail) fun _ => Option Sig
abbrev RealAttacker := Quantum.Attacker (Bytes × Vector R 6) (Bytes ⊕ Bytes) RealReplies (Bytes × Bytes)
abbrev IdealAttacker := Quantum.Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Bytes) ⊕ Bytes) IdealReplies (Bytes × Sig)
/-- toReal as a quantum program: each call of H or of the second oracle is one call of H. -/
def toRealQ (G : Bytes → ℕ → Fin 256) (b : Bound) (𝒜 : IdealAttacker) : RealAttacker :=
  around 𝒜 (keyOf G b) (fun
    | .inl (.inl y) => (fun o i => o (Fin.castLE (by decide) i) : Long → Out) <$> call (R := RealReplies) (.inl y)
    | .inl (.inr y) => (fun o i => o (Fin.natAdd 256 i) : Long → Tail) <$> call (R := RealReplies) (.inl y)
    | .inr m => Option.map decodeSig <$> call (R := RealReplies) (.inr m)) fun r => (r.1, encodeSig r.2)
/-- toIdeal as a quantum program: each call of H is one call of each of the two oracles. -/
def toIdealQ (full : Bool) (𝒜 : RealAttacker) : IdealAttacker :=
  around 𝒜 (pkOf full) (fun
    | .inl y => do
      let o ← call (R := IdealReplies) (.inl (.inl y))
      let t ← call (R := IdealReplies) (.inl (.inr y))
      pure (Fin.append (m := 256) (n := 768) o t)
    | .inr m => Option.map encodeSig <$> call (R := IdealReplies) (.inr m)) fun r => (r.1, decodeSig r.2)
/-- At most q calls in superposition in d layers, each served by at most j calls of H, at most h classical calls of H, and
at most N requests. -/
def Counts {I Q α : Type} {A : Q ⊕ Bytes → Type} (𝒜 : Quantum.Attacker I (Q ⊕ Bytes) A α) (j q d h N : ℕ) : Prop :=
  𝒜.Caps Sum.isLeft j q d h ∧ Sends Sum.isLeft 𝒜.shadow N
/-- The chance of an existential or strong forgery in the ideal game. -/
def idealChance (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (𝒜 : IdealAttacker) : ℝ :=
  if strong then (world G b).suf65 full b.tries 𝒜.shadow else (world G b).euf65 full b.tries 𝒜.shadow

/-- The term outside the root: calls in superposition at the seed's point or under K (32 secret bytes), and under rho' or one
of the N values rho'' (64 secret bytes each). -/
def outer (q d N : ℕ) : ℝ := 2 * √(d * q / 2 ^ 256) + 2 * √(d * q * (N + 1) / 2 ^ 512)
/-- The term inside the root: a bound passed in ExpandA (an assumption on G) or ExpandS; a repeated rnd; two equal values
among rho' and the rho''; a classical call at a secret point, by the forger (h) or by the signer and the verifier (N + 2);
and a search for a point where SampleInBall runs out and that the game itself reads. The game reads H in public once in
KeyGen, at most 2 L + 1 times for a request, and four times in Verify. -/
def inner (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) : ℝ :=
  matrixFails G b + keyFails b + N ^ 2 / 2 ^ 256 + (N + 1) * N / 2 ^ 512 + (N + 2 + h) * (1 / 2 ^ 256 + (N + 1) / 2 ^ 512) +
    (√((N * (2 * b.tries + 1) + 5 + h) * ballFails b) + 2 * √(d * q * ballFails b)) ^ 2

/-- **Derived values, quantum forgers.** From a quantum forger of the ideal game, whose calls of H and of the second oracle
count together, toRealQ makes a quantum forger of the standard with the same counts. Its shadow is toReal of the shadow, and
its chance bounds the ideal one. -/
def DerivedQuantum : Prop := ∀ (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) (𝒜 : IdealAttacker),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → Counts 𝒜 1 q d h N →
  (toRealQ G b 𝒜).shadow = toReal full b.tries G b 𝒜.shadow ∧ Counts (toRealQ G b 𝒜) 1 q d h N ∧
  √(idealChance strong full G b 𝒜) ≤
    √(realChance strong full G b (toRealQ G b 𝒜).shadow + inner G b q d h N) + outer q d N
/-- **The same, read the other way.** From a quantum forger of the standard, toIdealQ makes one of the ideal game, with two
calls for each call of H. -/
def DerivedBackQuantum : Prop := ∀ (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) (𝒜 : RealAttacker),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → Counts 𝒜 1 q d h N →
  (toIdealQ full 𝒜).shadow = toIdeal full b.tries G b 𝒜.shadow ∧ Counts (toIdealQ full 𝒜) 2 q d (2 * h) N ∧
  √(realChance strong full G b 𝒜.shadow) ≤
    √(idealChance strong full G b (toIdealQ full 𝒜) + inner G b q d h N) + outer q d N

/-- **The two terms are small.** At the least bounds of Appendix C, for d q ≤ 2^128, h ≤ 2^128 and N ≤ 2^64, the outer term is
at most 2^-62, and the inner one at most the chance that ExpandA passes its bound under G, plus 2^-126. The outer term
reaches 1 near d q = 2^254, which is Grover's search for 32 secret bytes. -/
def QuantumSize : Prop := ∀ (G : Bytes → ℕ → Fin 256) (q d h N : ℕ), d * q ≤ 2 ^ 128 → h ≤ 2 ^ 128 → N ≤ 2 ^ 64 →
  outer q d N ≤ 1 / 2 ^ 62 ∧ inner G Bound.least q d h N ≤ matrixFails G Bound.least + 1 / 2 ^ 126

end Fips204
