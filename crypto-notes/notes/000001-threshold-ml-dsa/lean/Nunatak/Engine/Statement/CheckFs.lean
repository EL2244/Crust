import Nunatak.Engine.Statement.Check
import Common.Tools.OracleTable
/-! # The check under Fiat-Shamir

In the dealer's proof the prover makes the coins of the check itself, from hashes. (Key generation's proofs use a chain of
the same shape, but there `h` is 32 bytes of its own. The specification and the code take the chained form stated here.)
The prover sends its whole proof at once: a *statement*, which fixes the tables of the relations, `ST₁` and `pv`, and the
values of the five levels. Each piece is hashed to a *digest*: `g₀` of the statement and `g_{i+1}` of level `i`. The coins
come from a chain of calls of one coin hash: the first call, on `g₀`, gives the weights, whose first entry `h` starts the
chain; the point that closes level `i` comes from a call on the digests `g₀, …, g_{i+1}` with `h` and the points before it.
So each coin reads every earlier coin (the chained form), and each call of the coin hash is one chance to leave a doomed
state (`RoundByRound`).

The second verifier computes the digests itself. The first verifier takes six digests from the prover and computes its coins
from them; the two verifiers accept if their digests and last points agree and the final test passes (in the exchange the
signers' ends read the digests).

**The model, and its choices.** The hashes are random oracles, answered as they are asked (Common's `Env.random`): the
digest hash is uniform on a finite set `Dg` and reads the statement or a level's values (the salt of the design is folded
into it, and the prover may call it); the coin hash answers uniform weights and a point drawn by `Coin`. The name of the
batch is left out, since one batch is modelled. A statement `x` fixes the tables, `ST₁` and `pv` through a map `inst` that
the caller gives. The prover is any program that makes at most `Q` calls of these oracles and returns a statement, five
levels and the digests that it shows the first verifier. The verifiers then make their eighteen calls on the same oracles.

**Numbers.** Over `GF(2^256)` at the rows of Table C2 of specs/nunatak.md, the bound is about `2^-122` at `2^128` calls.

**What is not covered.** A prover that also sees the verifiers' calls, more than one batch (the engine's many batches, with
their names in the calls, are bounded on the engine's own table in `Statement.Bound`'s dealer term), the tags and MACs of the
exchange, and quantum calls. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

/-- What a statement fixes: the four tables, `ST₁` and `pv`. -/
structure FsInst (K E : Type) where
  (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E)

/-- The calls under Fiat-Shamir: a digest of a statement or of a level's values, and a coin on a list of digests and a list
of earlier coins. -/
inductive FsCall (X E Dg : Type) where
  | dig (y : X ⊕ (ℕ → E))
  | coin (gs : List Dg) (cs : List E)

/-- What each call returns: a digest, or the weights and a point. -/
def FsAns (X E Dg : Type) (nr : ℕ) : FsCall X E Dg → Type
  | .dig _ => Dg
  | .coin _ _ => (Fin nr → E) × E

/-- The distributions of the oracles: a uniform digest; uniform weights with a point drawn by `Coin`. -/
def fsLaw {X E Dg : Type} [Field E] [Fintype E] [Fintype Dg] [Nonempty Dg] (nr : ℕ) (nd : ℕ → E) :
    (c : FsCall X E Dg) → PMF (FsAns X E Dg nr c)
  | .dig _ => (unif Dg : PMF Dg)
  | .coin _ _ => ((unif (Fin nr → E)).bind fun w => (coin nd).map fun z => (w, z) : PMF ((Fin nr → E) × E))

section Game
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- The coins of a proof from its six digests: the weights from the first call, whose first entry `h` starts the chain, and
point `i` from the call on `g₀, …, g_{i+1}` with `h` and the points before it. -/
def fsCoins (nr : ℕ) (gs : Fin 6 → Dg) : Prog (FsCall X E Dg) (FsAns X E Dg nr) ((Fin nr → E) × (Fin 5 → E)) := do
  let a₀ : (Fin nr → E) × E ← call (FsCall.coin [gs 0] [])
  let h := weights a₀.1 0
  let a₁ : (Fin nr → E) × E ← call (FsCall.coin [gs 0, gs 1] [h])
  let a₂ : (Fin nr → E) × E ← call (FsCall.coin [gs 0, gs 1, gs 2] [h, a₁.2])
  let a₃ : (Fin nr → E) × E ← call (FsCall.coin [gs 0, gs 1, gs 2, gs 3] [h, a₁.2, a₂.2])
  let a₄ : (Fin nr → E) × E ← call (FsCall.coin [gs 0, gs 1, gs 2, gs 3, gs 4] [h, a₁.2, a₂.2, a₃.2])
  let a₅ : (Fin nr → E) × E ← call (FsCall.coin [gs 0, gs 1, gs 2, gs 3, gs 4, gs 5] [h, a₁.2, a₂.2, a₃.2, a₄.2])
  pure (a₀.1, ![a₁.2, a₂.2, a₃.2, a₄.2, a₅.2])

/-- The verifiers' part under Fiat-Shamir, on the statement `x`, the five levels `ms` and the digests `gs₁` that the prover
shows the first verifier: the second verifier computes the six digests and its coins, the first verifier computes its coins
from `gs₁`, and they accept if their digests and last points agree and the final test passes. -/
def fsCheck (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (x : X) (ms : Fin 5 → ℕ → E)
    (gs₁ : Fin 6 → Dg) : Prog (FsCall X E Dg) (FsAns X E Dg pr.length) Prop := do
  let g₀ : Dg ← call (FsCall.dig (.inl x))
  let g₁ : Dg ← call (FsCall.dig (.inr (ms 0)))
  let g₂ : Dg ← call (FsCall.dig (.inr (ms 1)))
  let g₃ : Dg ← call (FsCall.dig (.inr (ms 2)))
  let g₄ : Dg ← call (FsCall.dig (.inr (ms 3)))
  let g₅ : Dg ← call (FsCall.dig (.inr (ms 4)))
  let c₂ ← fsCoins pr.length ![g₀, g₁, g₂, g₃, g₄, g₅]
  let c₁ ← fsCoins pr.length gs₁
  pure (gs₁ = ![g₀, g₁, g₂, g₃, g₄, g₅] ∧ c₁.2 4 = c₂.2 4 ∧
    test (pair₁ φ nd pr (inst x).u (inst x).l₁ (weights c₁.1) (inst x).st₁ c₁.2)
    (pair₂ φ nd pr (inst x).v (inst x).l₂ (weights c₂.1) ms (inst x).pv c₂.2))

/-- The game: the prover runs with its calls answered by the oracles and returns a statement, five levels and the digests
that it shows the first verifier; the verifiers check on the same oracles; the prover wins if they accept and some relation
of the statement is false. -/
def fsGame (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E)
    (P : Prog (FsCall X E Dg) (FsAns X E Dg pr.length) (X × (Fin 5 → ℕ → E) × (Fin 6 → Dg))) :
    Prog (FsCall X E Dg) (FsAns X E Dg pr.length) Prop := do
  let out ← P
  let ok ← fsCheck φ nd pr inst out.1 out.2.1 out.2.2
  pure (ok ∧ ¬ Holds pr (inst out.1).u (inst out.1).v (inst out.1).l₁ (inst out.1).l₂)

end Game

/-- The bound of one coin: `1/|E|` for the weights, or the largest degree of a level over `|E| - 2^16` for a point. -/
def roundBound (E : Type) [Fintype E] (ns : ℕ) : ℝ≥0∞ :=
  1 / Fintype.card E + ((range 5).sup (deg ns) : ℕ) / (Fintype.card E - 2 ^ 16 : ℕ)

/-- The bound under Fiat-Shamir, with `n = Q + 18` calls in all. Each call is one chance: a coin call to leave a doomed state
(`roundBound`), or to meet a first weight or a point that an earlier coin call named before it was drawn (`1/|E|` and
`1/(|E| - 2^16)`; each such name waits for one answer, so these terms grow with `n`). A digest may also meet any of the at
most `n` digests before it, or one that a coin call named before its preimage was asked (`2n/|Dg|` a call): a named digest
can meet every later digest, which is why that term grows with `n²`. -/
def fsBound (E Dg : Type) [Fintype E] [Fintype Dg] (ns Q : ℕ) : ℝ≥0∞ :=
  (Q + 18) * (roundBound E ns + 1 / Fintype.card E + 1 / (Fintype.card E - 2 ^ 16 : ℕ)) +
    (Q + 18) * (Q + 18) * (2 / Fintype.card Dg)

/-- **Sound under Fiat-Shamir** (the chained form). With the premises of `Sound`, for any map from statements to tables,
`ST₁` and `pv`, and any prover that makes at most `Q` calls, the verifiers accept a statement with a false relation with
chance at most `fsBound`. -/
def FiatShamir : Prop :=
  ∀ {E K : Type} [Field E] [Fintype E] [CommRing K] (φ : K →+* E), Injective φ → ∀ (nd : ℕ → E),
    Set.InjOn nd (Set.Iio (2 ^ 16)) → 2 ^ 16 < Fintype.card E →
    ∀ (pr : List ℕ), Fits pr.sum → ∀ {X Dg : Type} [Fintype Dg] [Nonempty Dg] (inst : X → FsInst K E) (Q : ℕ)
      (P : Prog (FsCall X E Dg) (FsAns X E Dg pr.length) (X × (Fin 5 → ℕ → E) × (Fin 6 → Dg))),
      Prog.Calls (fun _ => true) P Q →
      (Env.random (fsLaw pr.length nd)).law (fsGame φ nd pr inst P) True ≤ fsBound E Dg pr.sum Q

end Nunatak.Engine.Check
