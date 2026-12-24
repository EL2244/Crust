import Stateless.Statement.Attempt
/-! # The game of listed values, and its reduction to the stock signer

Each message has one signature. For each nonce `ν < 1024` let `a*(ν) < 1024` be the first attempt that passes (T1) and (T2).
A nonce *fails* if it has none, or if that attempt fails (T3). The signature comes from the attempt `a*(ν*)` of the first
nonce `ν*` that does not fail. An attempt is *late* if it comes after `a*(ν)` on its nonce, or if its nonce comes after `ν*`.

This game shows the adversary the values that the sessions can show (`Statement.Sessions`): `g` of any nonce, `w₁` and `ψ'` of
any attempt, `ψ` of each attempt `a*(ν)`, late nonces included, and the masks of the attempt that signs. It shows them as
soon as an attempt is settled, which only helps the adversary. Attempts are settled in the order that decides lateness:
those of one nonce in turn, and only once every lower nonce has found its `a*` or used its 1024 attempts. The game settles
`N` attempts at most. The adversary names its own three pieces of each nonce and attempt, within their ranges. Items are
labelled by `μ`, and a message is approved once the adversary asks on it, even if the ask is refused. This rule differs
from that of `Statement.Sessions`, where a message is approved once a session on it passes step 5. The two fit together,
since the simulator there asks this game only on a session that passes step 5. So each message that it gets approved here
is approved in the sessions too, which is all that the composition needs.

The adversary wins with a signature that the stock verifier accepts, unless its message is approved and the signature is
the one that the game gave for `μ`. So a win covers a forgery on a message that is not approved and a second signature on
one that is. It covers even the signature of `μ` itself, if the attempt that gives it was never settled.

The claim holds for every function in place of the hash and of ExpandA. Its reductions take the simulated attempt and the
probe from the generic core. The loss for each attempt is four terms of decision MLWE at the masks' distribution, the
statistical term `min(1, 7/4 · fine(A))` of the simulation with one call, whose mean over a uniform matrix is under `2^-394`
(`Gyre.Online.small'`), `2^-299` for the loops that it caps, and `L/2^25600` for an answer of the signer that is dropped.
Advantages carry a sign (`Common.Hardness`), so a term `- Adv` may be read as `+ |Adv|`. Each reduction runs the forger once
and programs nothing.

The stock signer is the hedged one, on fresh uniform nonces, and the reduction asks it several times on one message (about
4.4 calls a message in the design, computed; `Asks` proves `N` in all). So deterministic ML-DSA is no instance. The claim
holds for each `L ≥ 6`, and FIPS 204 asks for `L ≥ 814`. A simulated attempt runs about `L` simulated passes, and at most
`208 L (L - 1)`. The stock game shows all of `t`; `Stateless.Held.standardKey'` removes `t₀` by `Common.LowBits`. For a fixed ExpandA,
such as the standard's own, both that `fine` is small on its matrices and that MLWE is hard on them are premises on that
function: the mean above is over uniform matrices. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common Common.Regularity
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

/-- `μ = H(H(pk) ‖ M')` of a formatted message `M'`, as `Common.digest` computes it. -/
def muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))

namespace Listed
/-- What the adversary asks. -/
inductive Ask
  /-- Nonce `ν` of a message, with the adversary's three pieces. It is shown `g`, or nothing if `ν ≥ 1024` or the nonce exists. -/
  | nonce (msg : Bytes) (ν : ℕ) (X : Party → NoncePiece)
  /-- The next attempt on nonce `ν` of a message, with the adversary's three pieces. -/
  | attempt (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece)
/-- What an attempt shows: `w₁` and `ψ'`; `ψ` if it is `a*(ν)`; and the lacking piece's dither and masks if it signs. -/
abbrev Shown := (Vec 6 (ZMod 16) × Vec 6 Fq) × Option (Vec 5 Fq) × Option Rel
/-- The answer to each ask. -/
abbrev Ask.Reply : Ask → Type
  | .nonce .. => Option (Vec 5 (ZMod 8))
  | .attempt .. => Option Shown
/-- A nonce: its four pieces, the count of its settled attempts, the index in the run of the newest one, and, once `a*(ν)`
is found, whether that attempt passed (T3). -/
structure NonceRec where (X : Party → NoncePiece) (count : ℕ) (last : Option ℕ) (found : Option Bool)
/-- The state of a run: the nonces by `μ` and `ν`, the count of settled attempts, the approved messages, the signature given
for each `μ`, and whether the run has stopped (in some reductions). -/
structure State where
  (nonces : Bytes × ℕ → Option NonceRec) (settled : ℕ) (approved : List Bytes) (given : List (Bytes × Sig)) (stopped : Bool)
/-- The empty state. -/
def State.empty : State := ⟨fun _ => none, 0, [], [], false⟩
/-- Every nonce of `μ` below `ν` has found its `a*` or used its 1024 attempts. -/
def State.ResolvedBelow (st : State) (mu : Bytes) (ν : ℕ) : Prop :=
  ∀ ν' < ν, ∃ r ∈ st.nonces (mu, ν'), r.found.isSome ∨ r.count = 1024
/-- A nonce of `μ` below `ν` did not fail, so nonce `ν` comes after `ν*`. -/
def State.SignedBelow (st : State) (mu : Bytes) (ν : ℕ) : Prop := ∃ ν' < ν, ∃ r ∈ st.nonces (mu, ν'), r.found = some true
/-- How an attempt is answered. Given its index in the run, whether it is late, the nonce's pieces, the index of the nonce's
previous attempt, the adversary's attempt pieces, the message and `μ`, it gives the nonce's pieces from then on, the
outcome, and whether the run stops. -/
abbrev Answer (Q : Type) (R : Q → Type) := ℕ → Prop → (Party → NoncePiece) → Option ℕ → (Party → AttemptPiece) →
  Bytes → Bytes → Prog Q R ((Party → NoncePiece) × Outcome × Bool)

section Host
variable {Q : Type} {R : Q → Type} (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (answer : Answer Q R)
/-- The game's host, with party `J` corrupt and at most `N` attempts settled. -/
def host : (x : Ask) → State → Prog Q R (x.Reply × State)
  | .nonce msg ν X, st =>
    let mu := muOf H pk msg
    let st := { st with approved := msg :: st.approved }
    if ν < 1024 ∧ st.nonces (mu, ν) = none then do
      let x ← sample (unif NoncePiece)
      pure (some (gOf (update X J x)), { st with nonces := update st.nonces (mu, ν) (some ⟨update X J x, 0, none, none⟩) })
    else pure (none, st)
  | .attempt msg ν P, st =>
    let mu := muOf H pk msg
    let st := { st with approved := msg :: st.approved }
    match st.nonces (mu, ν) with
    | some r =>
      if st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow mu ν then do
        let late := r.found.isSome ∨ st.SignedBelow mu ν
        let (X, ((v, rel), σ), stops) ← answer st.settled late r.X r.last P msg mu
        let first := r.found = none ∧ PassesLow t (cOf H mu v.1) v.1 v.2.1
        let found := if first then some (decide (∀ i, InResponseWindow (v.2.2 i))) else r.found
        pure (some ((v.1, v.2.1), if first then some v.2.2 else none, if late then none else rel), { st with
          nonces := update st.nonces (mu, ν) (some ⟨X, r.count + 1, some st.settled, found⟩),
          settled := st.settled + 1,
          given := (if late ∨ rel = none then [] else σ.toList.map (mu, ·)) ++ st.given,
          stopped := st.stopped || stops })
      else pure (none, st)
    | none => pure (none, st)
end Host

/-- A forger, given the seed, the matrix and all of `t`. It computes the fixed hash itself. -/
abbrev Forger := (Rho × Mat) × Vec 6 Fq → Prog Ask Ask.Reply (Bytes × Sig)

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)
/-- A program of the world of fixed functions `H` and ExpandA. -/
abbrev Closed := (World.plain H expandA).Prog
/-- Runs the forger under the key `s` with attempts answered by `answer`, and tells whether it wins and the run has not stopped. -/
def play (a : Rho × Mat) (s : Pair) (answer : Answer Empty fun _ => Unit) : Closed H expandA Prop := do
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (host H J N pk (image a.2 s) answer) State.empty
  pure ((← accepts (World.plain H expandA).hash 55 pk m σ) ∧ (m ∉ st.approved ∨ (muOf H pk m, σ) ∉ st.given) ∧
    st.stopped = false)
/-- A true attempt on the nonce pieces `X`: a uniform lacking attempt piece. -/
def trueAttempt {Q : Type} {R : Q → Type} (A : Mat) (s : Pair) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (mu : Bytes) : Prog Q R ((Party → NoncePiece) × Outcome × Bool) := do
  pure (X, settle H A s J X (update P J (← sample (unif AttemptPiece))) mu, false)
/-- The game, under a key with the distribution of FIPS 204. -/
def game : Closed H expandA Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  play H expandA J N B a s fun _ _ X _ P _ mu => trueAttempt H J a.2 s X P mu

/-! ## The reductions -/

/-- An attempt that reads `b` in place of `A m_J - m'_J`. It opens no masks and gives no signature. -/
def onSample {Q : Type} {R : Q → Type} (A : Mat) (s : Pair) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (mu : Bytes) (b : Vec 6 Fq) : Prog Q R View := do
  pure (viewOn H A s J X P mu b (← sample (unif (Vec 6 (Fin 16)))))
/-- A late attempt once it is ideal: a uniform view. -/
def idealLate {Q : Type} {R : Q → Type} (X : Party → NoncePiece) : Prog Q R ((Party → NoncePiece) × Outcome × Bool) := do
  pure (X, ((← sample (unif View), none), none), false)
/-- Step 1, for attempt `τ`. The distinguisher makes its own key. Late attempts before `τ` read a uniform vector, and all
others but `τ` are true. Attempt `τ` reads the sample, and the run stops unless it is late. -/
def lateTest (τ : ℕ) : (World.plain H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play H expandA J N B a s fun j late X _ P _ mu =>
    if j = τ then do pure (X, ((← onSample H J a.2 s X P mu b, none), none), decide (¬ late))
    else if j < τ ∧ late then do
      pure (X, ((← onSample H J a.2 s X P mu (← sample (unif (Vec 6 Fq))), none), none), false)
    else trueAttempt H J a.2 s X P mu
/-- Step 2, detaching attempt `τ` from the later attempts on its nonce. The distinguisher makes its own key. Late attempts are
ideal. Any other attempt whose previous attempt on its nonce is below `τ` (below `τ + 1` if `fresh`) draws a new lacking nonce
piece with the same `g`. Attempt `τ`, if it is not late, reads the sample, and the run stops if it passes (T1) and (T2). -/
def detachTest (fresh : Bool) (τ : ℕ) : (World.plain H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play H expandA J N B a s fun j late X prev P _ mu =>
    if late then idealLate X else do
      let X ← if prev.elim false (· < if fresh then τ + 1 else τ) then (update X J ·) <$> sample (drawGiven J X (gOf X))
        else pure X
      if j = τ then do
        let v ← onSample H J a.2 s X P mu b
        pure (X, ((v, none), none), decide (PassesLow (image a.2 s) (cOf H mu v.1) v.1 v.2.1))
      else trueAttempt H J a.2 s X P mu
/-- Step 2, the masks of attempt `τ` once all attempts are detached. The distinguisher makes its own key and signs for itself.
Late attempts are ideal. Of the others, those before `τ` are simulated, `τ` is the probe on the sample, and those after it are
the generic core's true attempts, each on a lacking nonce piece of its own. -/
def maskTest (L τ : ℕ) : (World.plain H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play H expandA J N B a s fun j late X _ P msg mu =>
    if late then idealLate X
    else if j < τ then do
      pure (X, ← prep.simulated H L a.2 (image a.2 s) (J, X) (gOf X) P
        (Stock.sign (World.plain H expandA).hash 55 L a s msg) mu, false)
    else if j = τ then do
      let r ← prep.probe H a.2 s (J, X) (gOf X) P mu b
      pure (X, (r.1, none), false)
    else do pure (X, ← sample (prep.real H a.2 s (J, X) (gOf X) P mu), false)
/-- The forger of the stock signer. It knows no key. Late attempts are ideal, and each other attempt is simulated, with at
most one call of the signing oracle on the attempt's message. -/
def toStock (L : ℕ) : ((World.plain H expandA).mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  Prod.fst <$> (B pk).serve (host H J N (.of pk.1 pk.2) pk.2 fun _ late X _ P msg mu =>
    if late then idealLate X else do
      pure (X, ← prep.simulated H L pk.1.2 pk.2 (J, X) (gOf X) P
        (call (R := Two (World.plain H expandA).R fun _ => Option Sig) (Sum.inr msg)) mu, false)) State.empty
/-- The right side of the claims: the strong stock game and the loss for `N` attempts. -/
def bound (L : ℕ) : ℝ :=
  let W : World := .plain H expandA
  W.suf65 true L (toStock H expandA J N B L) +
    ∑ τ ∈ range N, (W.mlwe maskKey (lateTest H expandA J N B τ) + W.mlwe maskKey (detachTest H expandA J N B false τ) -
      W.mlwe maskKey (detachTest H expandA J N B true τ) + W.mlwe maskKey (maskTest H expandA J N B L τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600
/-- The same, with each mask term a term of ML-DSA-65's own MLWE instance, for a distinguisher that adds a fresh `widening` to
its sample. It equals `bound`, by `Widens` and convolution (`Common.Ladder`). -/
def bound65 (L : ℕ) : ℝ :=
  let W : World := .plain H expandA
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  W.suf65 true L (toStock H expandA J N B L) +
    ∑ τ ∈ range N, (w (lateTest H expandA J N B τ) + w (detachTest H expandA J N B false τ) -
      w (detachTest H expandA J N B true τ) + w (maskTest H expandA J N B L τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600
end Game

/-! ## The claims -/

/-- **Unforgeable and unique, on the listed values** (Theorem 1 after Lemma 5). A forger gives a forger in the strong game of
the stock signer with `L ≥ 6` passes and `t` given, for every function in place of the hash and of ExpandA, every corrupt
party and every cap `N` on settled attempts. -/
def Unique : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger), 6 ≤ L →
  (World.plain H expandA).Pr (game H expandA J N B) ≤ bound H expandA J N B L
/-- The reduction asks for at most `N` signatures. -/
def Asks : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger) pk,
  (toStock H expandA J N B L pk).Calls Sum.isRight N
end Listed
end Stateless
