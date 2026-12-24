import Nunatak.Statement.Attempt
/-! # The online game of the two-of-three signer

This file takes the preprocessing as ideal and shows the adversary more than any party sends: `w₁` (the rounding that stands for the high bits of
`w`) and `ψ'` of an attempt when its message comes, and `ψ`, with the hidden piece's dither and attempt piece if the test passes,
when the attempt is opened. A corrupt party names its own pieces of every nonce and attempt, within their ranges, and the
piece `J` that it lacks, which may change from nonce to nonce as roles change between batches. The parties' messages and
tags are the subject of `Statement.Protocol`.

A nonce may serve several attempts, one at a time, until one of them is opened. A new attempt on a nonce closes the one
before, and only the newest attempt of a nonce that is not spent can be opened. Opening spends the nonce.

A message is signed once an attempt takes it. In the ordinary game the adversary wins with a signature that the stock
verifier accepts on a message that no attempt took. In the strong game it wins with a pair of message and signature that
no opened attempt gave.

The claim holds for every function in place of the hash and of ExpandA. A forger gives a forger of the stock signer,
which shows all of `t` and is asked at most once for each attempt. Each attempt is simulated as in Gyre's online game
(`Gyre.Online`): a coin, whose chance is set from stock passes that the reduction simulates with no key, decides whether to
ask the stock signer, and Fit turns its answer into an accepted outcome. The loss is three terms of decision MLWE at the
masks' distribution for each attempt; a statistical term for the matrix, `min(1, 7/4 · fine(A))` an attempt, whose mean
over a uniform matrix is under `2^-394` (`Gyre.Online.small'`); and `2^-299` an attempt for the loops that the simulation
caps. Advantages carry a sign (`Common.Hardness`), so a term `- Adv` may be read as `+ |Adv|`. Each reduction runs the
forger once and programs nothing.

**How to read the terms.** For a fixed ExpandA the matrix takes at most `2^256` values, so the mean over all matrices does
not bound the term for the matrix. That it is small is a premise on ExpandA, which holds in the mean for a random
function, and each MLWE term is a premise on the matrices of ExpandA too. The claims hold for `L ≥ 6`, and the standard asks
for `L ≥ 814`, which is the instance to quote. The stock game shows `t₀`. `Common.LowBits` removes it, at the price of about
`2^38` more signatures and, for fixed functions, a term for atypical keys that is a premise on the hash and on ExpandA. That
step is not composed here.

**Cost.** No claim counts steps, so the cost of a reduction is read from its program. The draw of a hidden nonce piece with
a given rounding splits by coefficient, where it takes eight uniform draws on average. The coin takes about `L` simulated
stock passes an attempt and at most `208 L (L - 1)`, and a failing view at most 128 uniform draws. Each simulated pass and each
of these draws calls the hash twice. `maskTest` also signs with its own key, at most `L` stock passes for each simulated
attempt. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open scoped BigOperators ENNReal

/-- What the adversary asks of the parties. -/
inductive Ask
  /-- A new nonce. The adversary names the piece `J` that it lacks and its own two pieces; entry `J` is not read. It is
  shown the rounding `g`. -/
  | nonce (J : Piece) (X : Piece → NoncePiece)
  /-- A new attempt on nonce `n` (counted from 0 in order of creation), with the adversary's own two attempt pieces, on a
  formatted message. It is shown `w₁` and `ψ'`, or nothing if nonce `n` does not exist or is spent. -/
  | attempt (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
  /-- Opens attempt `a` (counted from 0), if it is the newest attempt of a nonce that is not spent. It spends the nonce and
  shows `ψ`, with the hidden piece's dither and attempt piece if the test passed. -/
  | reveal (a : ℕ)
/-- The answer to each ask. -/
abbrev Ask.Reply : Ask → Type
  | .nonce .. => Vec 5 (ZMod 8)
  | .attempt .. => Option (Vec 6 (ZMod 16) × Vec 6 Fq)
  | .reveal _ => Option (Vec 5 Fq × Option Rel)
/-- The asks that start an attempt. -/
def Ask.isAttempt : Ask → Bool
  | .attempt .. => true
  | _ => false
/-- A nonce: the piece hidden from the adversary, the three pieces, whether it is spent, and its newest attempt. -/
structure NonceRec where (J : Piece) (X : Piece → NoncePiece) (spent : Bool) (last : Option ℕ)
/-- An attempt: its nonce and message, the nonce pieces and the attempt pieces that it used (entry `J` of the attempt
pieces is the adversary's own in a simulated attempt and in a probe), its view, the hidden piece's dither and attempt piece if it passed, its signature if it
passed (a simulated attempt keeps the signer's answer, shown or not, and a probe keeps no hidden piece and no signature), and whether opening it stops
the run (in some reductions). -/
structure AttemptRec where
  (nonce : ℕ) (msg : Bytes) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (view : View) (rel : Option Rel)
  (sig : Option Sig) (stops : Bool)
/-- Messages, each with a signature or `none`, newest first. The online game adds an attempt's message with `none` when the attempt starts, and again with its
signature when it is opened and has passed. -/
abbrev Log := List (Bytes × Option Sig)
/-- The state of a run: nonces and attempts in order of creation, the log, and whether the run has stopped. -/
structure State where (nonces : List NonceRec) (attempts : List AttemptRec) (log : Log) (stopped : Bool)
/-- How an attempt is answered. Given its index, the hidden piece `J`, the nonce's pieces, the index of the nonce's previous
attempt, the adversary's attempt pieces, the message and `μ`, it gives the nonce's pieces from then on (which the attempt
uses), the attempt pieces that it used, what it shows, its signature if it passes (in a simulated attempt the signer's answer, shown or not, and in a probe
none), and whether opening it stops the
run. -/
abbrev Answer (Q : Type) (R : Q → Type) := ℕ → Piece → (Piece → NoncePiece) → Option ℕ → (Piece → AttemptPiece) →
  Bytes → Bytes → Prog Q R ((Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool)

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (hash : Bytes → Prog Q R Out) (pk : PK) (answer : Answer Q R)
/-- The parties, as one host: calls to the oracles pass on by `up`, and attempts are answered by `answer`. -/
def parties : (x : Q₀ ⊕ Ask) → State → Prog Q R (Two R₀ Ask.Reply x × State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.nonce J X), st => do
    let x ← sample (unif NoncePiece)
    pure (gOf (update X J x), { st with nonces := st.nonces ++ [⟨J, update X J x, false, none⟩] })
  | .inr (.attempt n P msg), st =>
    match st.nonces[n]? with
    | some r => if r.spent then pure (none, st) else do
      let j := st.attempts.length
      let (X, P, ((v, rel), σ), stops) ← answer j r.J r.X r.last P msg (← digest hash pk msg)
      pure (some (v.1, v.2.1), { st with
        nonces := st.nonces.set n { r with X := X, last := some j },
        attempts := st.attempts ++ [⟨n, msg, X, P, v, rel, σ, stops⟩],
        log := (msg, none) :: st.log })
    | none => pure (none, st)
  | .inr (.reveal a), st =>
    match st.attempts[a]? with
    | some t =>
      match st.nonces[t.nonce]? with
      | some r => if r.spent = false ∧ r.last = some a then
          pure (some (t.view.2.2, t.rel), { st with
            nonces := st.nonces.set t.nonce { r with spent := true },
            log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ st.log,
            stopped := st.stopped || t.stops })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
/-- The empty state. -/
def State.empty : State := ⟨[], [], [], false⟩
end Host

section Game
variable (W : World)
/-- The seed, the matrix and all of `t`. -/
abbrev Key := (Rho × Mat) × Vec 6 Fq
/-- A forger calls the oracles or asks the parties. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R Ask.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- The true answer: a uniform hidden attempt piece, and the attempt on the nonce's pieces. -/
def trueAnswer (A : Mat) (s : Pair) : Answer W.Q W.R := fun _ J X _ P _ mu => do
  let p ← sample (unif AttemptPiece)
  pure (X, update P J p, ← settle W.hash A s J X (update P J p) mu, false)
/-- Runs a forger under the key `s` with attempts answered by `answer`. It wins with a signature that the stock verifier
accepts, on a message that no attempt took (ordinary), or with a pair that no opened attempt gave (strong), if the run has
not stopped. -/
def play (strong : Bool) (B : Forger W) (a : Rho × Mat) (s : Pair) (answer : Answer W.Q W.R) : W.Prog Prop := do
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (parties (fun y => call y) W.hash pk answer) State.empty
  pure ((← accepts W.hash 55 pk m σ) ∧ (if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst) ∧
    st.stopped = false)
/-- The online game, under a key with the distribution of FIPS 204. -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  play W strong B a s (trueAnswer W a.2 s)
end Game

/-! ## The reductions -/

section Reductions
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The first uniform view that fails the test, among `n`. The zero view, which always fails, stands in if all pass. -/
def failing (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) : Prog Q R View :=
  (·.getD 0) <$> firstSome (do
    let v ← sample (unif View)
    let (_, c) ← challengeOf hash mu v.1
    pure (if Passes t c v then none else some v)) n
/-- An attempt with no key. It asks `signer` at most once (by Gyre's coin), shows the answer if Fit rebuilds a passing
outcome from it, and else shows a failing view. The second part is the signer's answer, shown or not. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (signer : Prog Q R (Option Sig)) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let σ ← if ← Gyre.Online.asks hash L t mu then signer else pure none
  let shown ← σ.elim (pure none) (fit hash A t J X (gOf X) P)
  pure (← shown.elim ((·, none) <$> failing hash t mu 128) pure, σ)
/-- The nonce's pieces for an attempt whose previous attempt on the nonce is `prev`: a fresh hidden piece with the same
rounding if `prev` is below `d`, and else the nonce's own. -/
def refresh (d : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) : Prog Q R (Piece → NoncePiece) :=
  if prev.elim false (· < d) then (update X J ·) <$> sample (given (unif NoncePiece) fun x => gOf (update X J x) = gOf X)
  else pure X
/-- An attempt that reads `b` in place of the hidden piece's `A m_J - m'_J`. If `fail`, a passing view is replaced by a
failing one; else its opening stops the run. It opens no masks. -/
def probe (fail : Bool) (A : Mat) (s : Pair) (b : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) : Prog Q R ((Shown × Option Sig) × Bool) := do
  let p ← sample (unif AttemptPiece)
  let (v, _, c) ← outcome hash A s X (update (fun K => maskImage A (P K)) J b)
    (update (fun K => dither'Of (P K)) J (dither'Of p)) mu
  if fail then pure (((← if Passes (image A s) c v then failing hash (image A s) mu 127 else pure v, none), none), false)
  else pure (((v, none), none), true)
end Reductions

section Forgers
variable (W : World)
/-- The forger of the stock signer. It knows no key. It answers nonces as the parties do and each attempt by `simulated`,
with one call of the signing oracle on the attempt's message at most. -/
def toStock (L : ℕ) (B : Forger W) : (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let up (y : W.Q) := call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  Prod.fst <$> (B pk).serve (parties up hash (.of pk.1 pk.2) fun _ J X _ P msg mu => do
    pure (X, P, ← simulated hash L pk.1.2 pk.2 J X P (call (R := Two W.R fun _ => Option Sig) (Sum.inr msg)) mu, false))
    State.empty
/-- The distribution of `(m, -m')` for one hidden attempt piece: `m` uniform on `[-171, 170]` and `m'` on `[-9, 8]`. Decision
MLWE at it asks to tell `A m - m'` from uniform. -/
def maskKey : PMF Pair := (fun p : Vec 5 (Fin 342) × Vec 6 (Fin 18) => (maskOf (p.1, p.2, 0), -mask'Of (p.1, p.2, 0))) <$>
  unif _
/-- The distinguisher for the hop that detaches attempt `τ`. It makes its own key and signs for itself. Every attempt whose
previous attempt on its nonce is below `τ` draws a fresh hidden nonce piece (below `τ + 1` if `fresh`). Attempt `τ` reads
the sample, and its opening stops the run. It accepts if the forger wins in the ordinary game. -/
def detachTest (fresh : Bool) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play W false B a s fun j J X prev P _ mu => do
    let X ← refresh (if fresh then τ + 1 else τ) J X prev
    if j = τ then (X, P, ·) <$> probe W.hash false a.2 s b J X P mu
    else do
      let p ← sample (unif AttemptPiece)
      pure (X, update P J p, ← settle W.hash a.2 s J X (update P J p) mu, false)
/-- The distinguisher for attempt `τ` once every attempt is detached (each draws a fresh hidden nonce piece after the
nonce's first). It makes its own key and signs for itself. Earlier attempts are simulated, and later ones are true.
Attempt `τ` reads the sample, and shows a failing view in place of a passing one. It accepts if the forger wins in the
ordinary game. -/
def maskTest (L N : ℕ) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play W false B a s fun j J X prev P msg mu => do
    let X ← refresh N J X prev
    if j < τ then pure (X, P, ← simulated W.hash L a.2 (image a.2 s) J X P (Stock.sign W.hash 55 L a s msg) mu, false)
    else if j = τ then (X, P, ·) <$> probe W.hash true a.2 s b J X P mu
    else do
      let p ← sample (unif AttemptPiece)
      pure (X, update P J p, ← settle W.hash a.2 s J X (update P J p) mu, false)
/-- What widens a sample of ML-DSA-65's MLWE to `A m - m'`: `m = s₁ + 9 u - 167` and `-m' = s₂ + 9 u' - 4`. -/
def widening : PMF Pair := do
  let u ← boxInt 5 0 37; let u' ← boxInt 6 0 1
  pure (fun i => 9 * u i - 167, fun k => 9 * u' k - 4)
end Forgers

/-! ## The claims -/

/-- **Unforgeability, ordinary game.** A forger that starts `N` attempts gives a forger of the stock signer with `L ≥ 6`
passes, for every function in place of the hash and of ExpandA. The loss is, for each attempt, two terms for detaching it
from its nonce's later attempts (written as a difference of signed advantages, each at most its absolute value) and one
for its masks, all decision MLWE at the masks' distribution, with the statistical term and the cap of Gyre's one-call
simulator. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B τ) - W.mlwe maskKey (detachTest W true B τ) +
      W.mlwe maskKey (maskTest W L N B τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- The reduction asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (W : World) (L N : ℕ) (B : Forger W), Starts W B N → ∀ pk, (toStock W L B pk).Calls Sum.isRight N
/-- A widened sample of the key's problem has the masks' distribution: `maskKey` is `Stock.key` convolved with `widening`,
so each mask term is a term of ML-DSA-65's own MLWE instance (`Common.Ladder`, convolution). -/
def Widens : Prop := maskKey = conv Stock.key widening
end Nunatak
