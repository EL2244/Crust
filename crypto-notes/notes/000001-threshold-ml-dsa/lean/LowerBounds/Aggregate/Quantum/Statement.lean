import LowerBounds.Aggregate.Statement
import Quantum.Textbook.Statement
/-! # The size of an aggregate when the hash is called in superposition

This file carries the bound of `LowerBounds.Aggregate.Statement` to quantum parties. Set-up, aggregator and verifier are quantum
programs of the library `Quantum`, and they call the challenge hash `H` in superposition. Set-up leaves a quantum state for
the verifier. The aggregator has registers of its own, gets classical data and returns a classical string. Signers are
classical, and their nonces are private. Keys, digests, messages, coins and the premises on them are those of the
classical file.

The claim has the shape of the classical one, with three changes. The errors of the two games count four times. The
chance `Q (L m + ν)` that a call meets a hidden point becomes `8 Q √(L m + ν)`. The count of the verifier's calls becomes
`16 d q + 4 h`, for `q` calls in superposition in `d` layers and `h` classical calls, which is at most `16 QV²` for `QV` calls.

Limits on calls hold on every input and branch, and each of the three parties has a limit of its own. Gates, time and
memory are not counted. The bound needs `4 δ + 4 N ε < 1`, so a verifier of error 1/3 must be rerun in parallel, and the
claim is silent on one that cannot be rerun. For classical parties the classical file gives more.

The ways out are those of the classical file, and one more. The aggregate is a classical string: if it were made of
qubits and set-up shared entangled pairs with the aggregator, superdense coding would halve it. Also outside are qubits
with no entanglement, a register from set-up at the aggregator, a signer set that the verifier measures, and a verifier
that answers back. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset _root_.Quantum
open _root_.Quantum.Textbook (pr)

/-- The mean of a function under a uniform choice from a finite type. -/
def Mean {Z : Type} [Fintype Z] (g : Z → ℝ) : ℝ := (∑ z, g z) / Fintype.card Z

/-! ## Quantum programs -/
section Programs
variable {S : Regs} {X O O' : Type} {V : X → Type}
/-- One program and then another on the same registers. The second reads the classical result of the first, and goes on
from the vector that the first leaves. -/
def andThen : Tree S X V O → (O → Tree S X V O') → Tree S X V O'
  | .ret a, k => k a
  | .draw p f, k => .draw p fun b => andThen (f b) k
  | .ask x f, k => .ask x fun r => andThen (f r) k
  | .act m op f, k => .act m op fun o => andThen (f o) k
  | .layer l g f, k => .layer l g (andThen f k)
/-- The distribution of the result on the oracle `H`, from the vector `ψ`, by Born's rule. -/
def law (H : (x : X) → V x) (t : Tree S X V O) (ψ : S.Basis → ℂ) : PMF O := Common.fixed H (t.shadow ψ)
/-- On each branch: at most `q` calls in superposition, in at most `d` layers of parallel calls, and at most `h` classical
calls. Each operation keeps the norm. A call in superposition adds any fixed function of the answer to a register. -/
def Fits (t : Tree S X V O) (q d h : ℕ) : Prop := t.Caps (fun _ => true) (Common.Law.Plain (fun _ => true) · 1) q d h
/-- Limits on the two kinds of call that sum to at most `n`, with no more layers than calls in superposition. Each limit holds on
every branch, so `n` may be up to twice the calls of any one branch. -/
def Calls (t : Tree S X V O) (n : ℕ) : Prop := ∃ q h, q + h ≤ n ∧ Fits t q q h
end Programs

/-! ## The three parties -/

/-- Set-up, aggregator and verifier for `N` signers, with an oracle on the points `X`. Set-up reads the world `Ω`, and the
aggregator gets the signatures `I`. -/
structure Parties (X : Type) (V : X → Type) (Ω I : Type) (N : ℕ) where
  /-- The classical result of set-up, which the verifier reads. It may hold secrets. -/
  St : Type
  /-- The public part of it, which is all that the aggregator gets besides the signatures. -/
  Pub : Type
  /-- The registers of set-up and verifier. -/
  S : Regs
  /-- The registers of the aggregator. -/
  S' : Regs
  (start : S.Basis → ℂ) (start' : S'.Basis → ℂ)
  setup : Ω → Tree S X V St
  shown : St → Pub
  agg : Pub → I → Tree S' X V (List Bool)
  ver : St → List Bool → Tree S X V Bool
  /-- The signers that an aggregate names, read from classical data. -/
  named : St → List Bool → Finset (Fin N)

/-- What a run shows: the aggregate, the signers that it names, and the verdict. -/
structure Outcome (N : ℕ) where (a : List Bool) (named : Finset (Fin N)) (accepted : Bool)

namespace Parties
variable {X Ω I : Type} {V : X → Type} {N : ℕ} (P : Parties X V Ω I N)
/-- One run on the signatures `σ`. Set-up and verifier call `H`, and the aggregator calls `H'`. -/
def run (H H' : (x : X) → V x) (ω : Ω) (σ : I) : PMF (Outcome N) :=
  law H (andThen (P.setup ω) fun st => .draw (law H' (P.agg (P.shown st) σ) P.start') fun a =>
    andThen (P.ver st a) fun b => .ret ⟨a, P.named st a, b⟩) P.start
/-- The first vectors have norm 1. The verifier makes at most `q` calls in superposition, in at most `d ≤ q` layers, and `h`
classical calls. The limits of the three parties sum to at most `Q`. -/
structure Counts (Q q d h : ℕ) : Prop where
  unit : mass P.start = 1 ∧ mass P.start' = 1
  ver : d ≤ q ∧ ∀ st a, Fits (P.ver st a) q d h
  all : ∃ n n', n + n' + (q + h) ≤ Q ∧ (∀ ω, Calls (P.setup ω) n) ∧ ∀ p σ, Calls (P.agg p σ) n'
end Parties

/-! ## The two games

A classical scheme `A` gives keys, digests and messages. Its own set-up, aggregator and verifier play no part here, since
the quantum parties `P` take their place. -/
section Games
variable {K Pk Y W C S M D F : Type} {N L : ℕ} (G : Signer K Pk Y W C S) (A : Scheme K W C S M D N)
  (P : Parties (D × W) (fun _ => C) A.Ω (Fin N → Option S) N) (pick : F → M)

/-- An honest run on the signatures `σ` succeeds: the verifier accepts, all named signers signed, the aggregate has at most
`len` bits, and it names at least `T` signers. -/
def Good (T len : ℕ) (σ : Fin N → Option S) (o : Outcome N) : Prop :=
  o.accepted = true ∧ (∀ j ∈ o.named, (σ j).isSome) ∧ o.a.length ≤ len ∧ T ≤ o.named.card
/-- The chance that the honest run succeeds, on the classical coins `z`. -/
def succeeds (T len : ℕ) (z : Coins A.Ω (D × W) C A.R Y F N L) : ℝ :=
  pr (P.run z.H z.H z.ω (A.sigs G z)) (Good T len (A.sigs G z))
/-- The chance that **the framing party** wins against signer `j`. It gets the signature `s` of `j` on the message `pick f`,
and runs the aggregator once with `s` in place `j`. It answers the aggregator's calls in superposition, by `H` with one value
replaced: at `(μⱼ, w₁)` it gives the hash value inside `s`. It wins if its message differs from the listed one and the verifier, on the
true `H`, accepts an aggregate that names `j`, who signs nothing else. `Witness/Patch.lean` writes this party as a program
with the aggregator's own counts. It starts from the aggregator's first vector. -/
def frames (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) : ℝ :=
  match A.sigOn G z j (A.digest z.ω j (pick z.f)) with
  | none => 0
  | some s => pr (P.run z.H (update z.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s)) z.ω
      (update (A.sigs G z) j (some s))) fun o => pick z.f ≠ A.msg z.ω j ∧ o.accepted = true ∧ j ∈ o.named

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
/-- With at most `L` attempts a signer, the honest run fails with chance at most `δ`, and the framing party wins against each
signer with chance at most `ε`. -/
structure Sound (L T len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Mean fun z : Coins A.Ω (D × W) C A.R Y F N L => succeeds G A P T len z
  unframed : ∀ j, (Mean fun z : Coins A.Ω (D × W) C A.R Y F N L => frames G A P pick j z) ≤ ε
end Games

/-- **Size of an aggregate, for calls in superposition.** Let a signer return each value with chance at most `b`, except with chance `β'`, and let
`p = 1 - 4δ - κ - N(4ε + Lβ + β' + Nν + 8Q √(Lm + ν))` be positive. Then `T ≤ 16 d q + 4 h`, and each of `T` named signers costs
`log₂(1/b) - log₂((16 d q + 4 h)/T)` bits. With `QV` calls of both kinds, the same holds with `16 QV²` for `16 d q + 4 h`. -/
def Size : Prop :=
  ∀ {K Pk Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K Pk Y W C S) (A : Scheme K W C S M D N)
    (P : Parties (D × W) (fun _ => C) A.Ω (Fin N → Option S) N) (pick : F → M)
    (L T Q q d h len : ℕ) (δ ε κ ν m β b β' : ℝ), 0 < T → 0 ≤ m → 0 < b → P.Counts Q q d h →
    Sound G A P pick L T len δ ε → A.Digests pick κ ν → A.Spread G m β → A.Returns G L b β' →
    let p := 1 - 4 * δ - κ - N * (4 * ε + L * β + β' + N * ν + 8 * Q * √(L * m + ν))
    0 < p → Long T (16 * d * q + 4 * h) len (Real.logb 2 (1 / b)) p ∧
      ∀ QV, q + h ≤ QV → Long T (16 * QV ^ 2) len (Real.logb 2 (1 / b)) p
end LowerBounds.Aggregate.Quantum
