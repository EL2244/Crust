import Nunatak.Proof.Run
import Nunatak.Proof.Plan
import Gyre.Online.Proof.OneCall
/-! # The plan of the proof of the second phase

The second phase is Gyre's hybrid, carried to the detached game. Its steps:

1. *Cap.* A forger that starts at most `N` attempts never has a nonce whose previous attempt is `N` or more, so
   refreshing below `N` is refreshing after every nonce's first attempt (`CapAll`).
2. *Defer.* Before a nonce's first attempt, nothing that the adversary sees reads its hidden piece except the rounding.
   So the piece may be drawn at the first attempt, given the rounding, as it is at every later one (`Defers`). After
   this, every attempt draws its own hidden nonce piece when its message comes.
3. *One attempt.* Real, simulated and the two probes of one attempt, after its hidden nonce piece is drawn, compare as in
   Gyre's step (`MaskStep`): `OneLaw` with Gyre's one call of the stock signer, and `UniformView` for a uniform sample.
4. *The hybrid* over the attempts, and *inside*: with every attempt simulated, the run is the reduction's run inside the
   stock game (`InsideG`).

An answer is written as a draw of the nonce's pieces followed by a *body*, which reads the pieces and does the rest. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A program with no calls. -/
abbrev Closed := Prog Empty fun _ => Unit
/-- What an answer does once the nonce's pieces are fixed: from the index, the hidden piece, the nonce's pieces, the
adversary's attempt pieces, the message and `μ`, the pieces used, what the attempt shows, its signature, and whether
opening it stops the run. -/
abbrev Body := ℕ → Piece → (Piece → NoncePiece) → (Piece → AttemptPiece) → Bytes → Bytes →
  Closed ((Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool)
/-- A hidden nonce piece drawn afresh, with the rounding of `X`. -/
def redrawn (J : Piece) (X : Piece → NoncePiece) : PMF NoncePiece :=
  given (unif NoncePiece) fun x => gOf (update X J x) = gOf X
/-- The answer that refreshes the hidden nonce piece if the nonce's previous attempt is below `d`. -/
def eager (d : ℕ) (F : Body) : Ans := fun j J X prev P msg mu => do
  let X ← refresh d J X prev
  F j J X P msg mu
/-- The answer that refreshes the hidden nonce piece at every attempt after the nonce's first. -/
def eagerAll (F : Body) : Ans := fun j J X prev P msg mu => do
  let X ← if prev.isSome then (update X J ·) <$> sample (redrawn J X) else pure X
  F j J X P msg mu
/-- The answer that draws the hidden nonce piece at every attempt, the first included. -/
def lazy (F : Body) : Ans := fun j J X _ P msg mu => do
  let x ← sample (redrawn J X)
  F j J (update X J x) P msg mu

section Bodies
variable (H : Bytes → Out)
/-- The true body: a uniform hidden attempt piece, and the attempt on the nonce's pieces. -/
def realBody (A : Mat) (s : Pair) : Body := fun _ J X P _ mu => do
  let p ← sample (unif AttemptPiece)
  pure (X, update P J p, ← settle (fixedHash H) A s J X (update P J p) mu, false)
/-- The simulated body, with the key's own stock signer. -/
def simBody (L : ℕ) (a : Rho × Mat) (s : Pair) : Body := fun _ J X P msg mu => do
  pure (X, P, ← simulated (fixedHash H) L a.2 (image a.2 s) J X P (Stock.sign (fixedHash H) 55 L a s msg) mu, false)
/-- The body of a probe on the value `b`. -/
def probeBody (fail : Bool) (A : Mat) (s : Pair) (b : Vec 6 Fq) : Body := fun _ J X P _ mu =>
  (X, P, ·) <$> probe (fixedHash H) fail A s b J X P mu
/-- The body of `maskTest`: simulated below `τ`, the probe at `τ`, true above. -/
def testBody (L τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) : Body := fun j =>
  if j < τ then simBody H L a s j else if j = τ then probeBody H true a.2 s b j else realBody H a.2 s j
/-- The body of the hybrid in which the first `τ` attempts are simulated. -/
def hybBody (L τ : ℕ) (a : Rho × Mat) (s : Pair) : Body := fun j =>
  if j < τ then simBody H L a s j else realBody H a.2 s j
end Bodies

/-- What the rest of a run reads of an attempt's result in the ordinary game: what it shows, and whether opening it stops
the run. -/
def key (r : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) : Shown × Bool :=
  (r.2.2.1.1, r.2.2.2)

/-! ## The steps -/

/-- Step 1. -/
def CapAll : Prop := ∀ (H : Bytes → Out) (pk : PK) (F : Body) (last : Bytes × Sig → State → ℝ≥0∞) (N : ℕ) (p : Run),
  p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N →
  val H pk (eager N F) last p State.empty = val H pk (eagerAll F) last p State.empty
/-- Two lists of nonces that differ at most in the pieces. -/
def NoncesAlike (l l' : List NonceRec) : Prop :=
  l.map (fun r => (r.J, r.spent, r.last)) = l'.map fun r => (r.J, r.spent, r.last)
/-- Step 2, for any last value that does not read the nonces' pieces. -/
def Defers : Prop := ∀ (H : Bytes → Out) (pk : PK) (F : Body) (last : Bytes × Sig → State → ℝ≥0∞),
  (∀ o st l, NoncesAlike l st.nonces → last o { st with nonces := l } = last o st) → ∀ p : Run,
  val H pk (eagerAll F) last p State.empty = val H pk (lazy F) last p State.empty
/-- Step 3: at one attempt, the true and the flat probe against the simulated and the true probe. -/
def MaskStep : Prop := ∀ (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (msg : Bytes) (τ : ℕ) (ψ : Shown × Bool → ℝ≥0∞), Gyre.Online.Short s → 6 ≤ L →
    (∀ z, ψ z ≤ 1) →
  let mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
  let onF (F : Body) := mean (law (lazy F τ J X none P msg mu)) fun r => ψ (key r)
  onF (realBody H a.2 s) + mean (unif (Vec 6 Fq)) (fun b => onF (probeBody H true a.2 s b)) ≤
    onF (simBody H L a s) + mean maskKey (fun e => onF (probeBody H true a.2 s (image a.2 e))) +
      .ofReal (Gyre.Online.stepLoss a.2)
/-- Step 4: with every attempt simulated, the run is below the reduction's run inside the stock game. -/
def InsideG : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (L N : ℕ) (B : Forger (.plain H expandA))
    (a : Rho × Mat) (s : Pair), Starts _ B N →
  let W : World := .plain H expandA
  let pk := PK.of a (image a.2 s)
  val H pk (lazy (hybBody H L N a s)) (wins H pk false) (B (a, image a.2 s)) State.empty ≤
    mean (law ((toStock W L B (a, image a.2 s)).serve ((W.mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
      valid H pk r.1 * ind (r.1.1 ∉ r.2.map Prod.fst)
end Nunatak
