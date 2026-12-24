import Gyre.Online.Statement
/-! # Wrapped responses: a lemma that several signers share

A threshold signer of ML-DSA with a *wrapped response* prepares a wide nonce with no use of the key, either ahead of the
message or, in the stateless signer, from seeds under a label that names the message. On the message its parties open the high
bits `w₁` and linear values that hold `c s₁` and `c s₂` beside the nonce, reduced modulo `q` (they wrap, hence the name), and
test them in public. Short masks `(m, m')` keep a rejected attempt from showing its nonce, and they open only if the test
passes. The Gyre circuit, helped Gyre, Nunatak (the two-of-three signer on dealt pieces) and the stateless four-party
signer have this form. This file states one step of their proofs once: the hybrid that replaces independent attempts, one
by one, by calls of the stock signer.

**This is a lemma, and no security claim for an arbitrary preprocessing.** A `Prep` holds bare distributions, and both
reductions draw from them: `toStock` from `pub` and `fit`, and `test` also from `view` and `real`. No running time is counted
here, so `fit` may search for the key from `t`, and `view` may invert `A m - m'`. A preprocessing that opens a short key of `t`
meets all four premises (`Witness.leaky_gyre`). The bound says something only for an instance with a fifth property, which a reader
checks on its written parts: `pub`, `real`, `early`, `late`, `high`, `Passes` and a uniform view are cheap programs, `view` is
cheap on every `b`, and `fit` is cheap with no key. Among the instances are `Nunatak.prep` (`Witness.nunatak_meets`),
`gyrePrep` (`gyre_claim`), `GyreHelped.prep` and `Stateless.prep`, whose signer takes the parts into a strong game
of its own. The parts of the last two stand in their statements. Those of the first two stand among proofs: `gyrePrep` in
`Wrapped.Proof.Gyre` and `Nunatak.prep` in `Nunatak.Proof.Wrapped`, with the claims `MaskPhase` and
`DetachPhase` in `Nunatak.Proof.Plan`. The theorems `gyre_claim`, `Witness.nunatak_meets` and `Witness.nunatak_detached`
rest on these definitions, so a reader of those theorems reads them there.
Gyre's own online game has a proof of its own (`Gyre.Online.unforgeable`), which does not use this lemma.
Decision MLWE at the instance's masks must also be hard: masks that are zero meet the premises (`Witness.bare_all`). In
general the term is MLWE at another distribution, and an instance brings it to ML-DSA-65's own by showing that its masks
are the key's distribution plus an independent value.

**The four premises.**
* `Prep.Masks`: the view and the verdict of an attempt read its masks only through `b = A m - m'`, and a rejected attempt
  opens nothing more.
* `Prep.Uniform`: on a uniform `b` the view is uniform.
* `Prep.Fit`: an accepted outcome has `κ = (2^23/q)^1280` times the chance that one pass of the stock loop signs and that
  `fit`, which draws what the attempt adds to a stock signature, rebuilds the outcome.
* `Prep.Rare`: a uniform view passes the test with chance at most `19/100`.

None of them asks that an attempt can pass, or ties a pass to FIPS 204's loop on the attempt's own nonce. That is for each
instance to state.

**The game.** A nonce holds only what the adversary named for it and its public output. It holds no hidden value: each
attempt draws its hidden values afresh when its message comes, given the public output. A signer that uses each nonce once
shows that its game equals this one, or reduces to it. A signer that keeps a hidden nonce for a further attempt first
detaches its attempts, at a cost that this file does not hold. For the two-of-three signer that step is
`Nunatak.DetachPhase`, with two more MLWE terms an attempt and the further lemma `Nunatak.Hides`, and its
detached game is the instance.

An attempt shows the early part of its view when its message comes, and the late part, with what an accepted attempt
opens, when it is opened. The adversary names its values before it sees the early part, and has no input at the opening.
Only the newest attempt on a nonce can be opened, and opening spends the nonce; these rules only
limit the adversary. No premise reads the split into early and late parts. `Prep.full` shows the whole view at once, and
the signature at the opening, and the premises carry over to it (`Full`). This holds for attempts that are drawn afresh.
Detaching a kept nonce does read the split, since `Nunatak.Hides` is about the early part alone, so `Full` does not pass
to Nunatak's game with kept nonces. That the parties' messages follow from what the game
shows is for each instance to prove. The adversary wins with a signature that the stock verifier accepts, on a message
that no attempt took, opened or not.

**The bound.** Each attempt is simulated as in Gyre's online game (`Gyre.Online`): a coin, whose chance is set from stock
passes that the reduction simulates with no key (`Gyre.Online.asks`), decides whether to ask the stock signer, and `fit` turns
its answer into an accepted outcome. The loss for each attempt is one term of decision MLWE at the masks' distribution, a
term `min(1, 7/4 · fine(A))` for the matrix, and `2^-299` for the loops that the simulation caps. Here `fine(A)` bounds how far
the tests of a stock pass tell `A y` from a uniform vector, and the term has a mean of at most `2^-394` over a uniform matrix
(`Gyre.Online.small'`). `N` counts attempts, of which a signature takes several. Advantages carry a sign (`Common.Hardness`).

**How to read the terms.** For a fixed ExpandA the mean over all matrices does not bound the term for the matrix. That it
is small is a premise on ExpandA, which holds in the mean for a random function, and each MLWE term is a premise on the
matrices of ExpandA too. The claim holds for `L ≥ 6`, and the standard asks for `L ≥ 814`, which is the instance to quote. The
stock game shows `t₀`, and `Common.LowBits`, which removes it, is not composed here. `toStock` may ask several times on one
message, so the stock signer is the hedged one, on fresh uniform nonces (`Common.MLDSA`), and not the deterministic one.

**Cost.** Each reduction runs the forger once and programs nothing, and `toStock` asks for at most one signature an attempt
(`Asks`). No claim counts steps. The coin takes about `L` simulated stock passes an attempt and at most `208 L (L - 1)`, and a
failing view at most 128 uniform draws, each with two calls of the hash. `test` also signs with its own key, at most `L` stock
passes for each simulated attempt. The draws from the instance's own parts come on top.

**Not covered.** A hidden nonce kept across attempts, shares of the key, the parties' messages and false values in them,
strong unforgeability, the rate of acceptance, and calls in superposition. -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common Common.Regularity
open scoped BigOperators ENNReal

/-- The challenge `c` of high bits `w₁` under a fixed function `H` in place of the hash. -/
def chal (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Fin 256 → ℤ :=
  sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))

/-- An abstract preprocessing and its attempt. Of its distributions, `real` takes a fixed function `H` in place of the hash, the matrix
`A`, the key `s`, what the adversary named for the nonce, the nonce's public output, what it named for the attempt, and `μ`. `view` takes `b` besides, `fit`
takes `t` and a signature in place of `s` and `μ`, `pub` takes only what the adversary named for the nonce, and `masks` takes nothing.
Nothing here bounds their cost, which a reader checks at each instance. -/
structure Prep where
  /-- What the adversary names for a nonce: in Nunatak and the stateless signer, its own pieces and which one it lacks; in helped Gyre, the opened value `D`. -/
  Kn : Type
  /-- The public output of preparing a nonce. -/
  Pub : Type
  /-- What the adversary names for an attempt. -/
  Arg : Type
  /-- What an attempt opens before its verdict. -/
  View : Type
  /-- What an accepted attempt opens beside its view. -/
  Rel : Type
  /-- The parts of a view shown when the message comes and when the attempt is opened. -/
  Early : Type
  Late : Type
  [fin : Fintype View]
  [ne : Nonempty View]
  /-- The distribution of a nonce's public output. -/
  pub : Kn → PMF Pub
  /-- The view that a simulation shows if every view it draws passes (a chance under `2^-300`). -/
  zero : View
  early : View → Early
  late : View → Late
  /-- The high bits `w₁` in a view, from which the challenge is computed. -/
  high : View → Vec 6 (ZMod 16)
  /-- The public test on what the adversary named for the nonce, its public output, `t`, the challenge and a view. -/
  Passes : Kn → Pub → Vec 6 Fq → (Fin 256 → ℤ) → View → Prop
  /-- The distribution of `(m, -m')` for one attempt's hidden masks. -/
  masks : PMF Pair
  /-- The view with `b` in place of the hidden `A m - m'`. -/
  view : (Bytes → Out) → Mat → Pair → Kn → Pub → Arg → Bytes → Vec 6 Fq → PMF View
  /-- The true attempt: its view, what it opens if accepted, and its signature if accepted. -/
  real : (Bytes → Out) → Mat → Pair → Kn → Pub → Arg → Bytes → PMF ((View × Option Rel) × Option Sig)
  /-- Fit: from `t` and a stock signature, with no key, an outcome of an attempt that gives it, if the test passes. -/
  fit : (Bytes → Out) → Mat → Vec 6 Fq → Kn → Pub → Arg → Sig → PMF (Option (View × Option Rel))

attribute [instance] Prep.fin Prep.ne

namespace Prep
variable (P : Prep)

/-! ## The properties -/

/-- **The masks** are read only through `b = A m - m'`: the true attempt's view and verdict are distributed as the view on
a true `b` and its test, and a rejected attempt opens nothing more. -/
def Masks : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (a : P.Arg) (mu : Bytes),
  ((P.real H A s k g a mu).map fun r => (r.1.1, r.2.isSome)) =
    (P.masks.bind fun e => P.view H A s k g a mu (image A e)).map
      (fun v => (v, decide (P.Passes k g (image A s) (chal H mu (P.high v)) v))) ∧
  ∀ r ∈ (P.real H A s k g a mu).support, r.2 = none → r.1.2 = none
/-- **Uniform.** On a uniform `b` the view is uniform, whatever the key, the hash and the adversary's choices. -/
def Uniform : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (a : P.Arg) (mu : Bytes),
  (unif (Vec 6 Fq)).bind (P.view H A s k g a mu) = unif P.View
/-- **Fit.** For a short key, an accepted outcome with signature `σ` has `κ` times the chance that a stock pass signs `σ`
and Fit rebuilds the outcome from it. -/
def Fit : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (a : P.Arg) (mu : Bytes)
    (x : P.View × Option P.Rel) (σ : Sig), size s.1 ≤ 4 → size s.2 ≤ 4 →
  P.real H A s k g a mu (x, some σ) = .ofReal Gyre.Online.kappa *
    (LowerBounds.Exact.law (Stock.attempt (LowerBounds.Exact.fixedHash H) 55 A s mu) (some σ) *
      P.fit H A (image A s) k g a σ (some x))
/-- **Rare.** A uniform view passes the test with chance at most `19/100`, for every nonce and however the challenge depends on
the view. -/
def Rare : Prop := ∀ (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (cf : P.View → Fin 256 → ℤ),
  (unif P.View).toOuterMeasure {v | P.Passes k g t (cf v) v} ≤ 19 / 100
/-- The same preprocessing with all shown: the whole view when the message comes, and at the opening of an accepted attempt
what it opens together with its signature. -/
abbrev full : Prep where
  Kn := P.Kn
  Pub := P.Pub
  Arg := P.Arg
  View := P.View
  Rel := Option P.Rel × Sig
  Early := P.View
  Late := Unit
  pub := P.pub
  zero := P.zero
  early v := v
  late _ := ()
  high := P.high
  Passes := P.Passes
  masks := P.masks
  view := P.view
  real H A s k g a mu := (P.real H A s k g a mu).map fun r => ((r.1.1, r.2.map fun σ => (r.1.2, σ)), r.2)
  fit H A t k g a σ := (P.fit H A t k g a σ).map (Option.map fun x => (x.1, some (x.2, σ)))

/-! ## The game -/

/-- What the adversary asks of the parties. -/
inductive Ask
  /-- A new nonce; it is shown the nonce's public output. -/
  | nonce (k : P.Kn)
  /-- A new attempt on nonce `n` (counted from 0), on a formatted message `M'` of FIPS 204. Its hidden values are drawn afresh. It
  is shown the early part of the view, or nothing if the nonce does not exist or is spent. -/
  | attempt (n : ℕ) (a : P.Arg) (msg : Bytes)
  /-- Opens attempt `i` (counted from 0) if it is the newest of a nonce that is not spent; it spends the nonce and shows the
  late part of the view, with what an accepted attempt opens. -/
  | reveal (i : ℕ)
/-- The answer to each ask. -/
abbrev Ask.Reply {P : Prep} : P.Ask → Type
  | .nonce _ => P.Pub
  | .attempt .. => Option P.Early
  | .reveal _ => Option (P.Late × Option P.Rel)
/-- The asks that start an attempt. -/
def Ask.isAttempt {P : Prep} : P.Ask → Bool
  | .attempt .. => true
  | _ => false
/-- A nonce: what the adversary named, its public output, whether it is spent, and its newest attempt. It holds no hidden
value. -/
structure NonceRec where (k : P.Kn) (pub : P.Pub) (spent : Bool) (last : Option ℕ)
/-- An attempt: its nonce and message, its view, what it opens if accepted, its signature if accepted, and whether opening it
stops the run. No answer in this file sets the last flag, and the win reads no signature. Both fields stand so that the
game of a signer with further steps, which reads them there, maps to this one field by field. -/
structure AttemptRec where
  (nonce : ℕ) (msg : Bytes) (view : P.View) (rel : Option P.Rel) (sig : Option Sig) (stops : Bool)
/-- The state of a run: nonces and attempts in order of creation, the log of messages (each with the signature of an opened
attempt that passed), and whether the run has stopped. -/
structure State where
  (nonces : List P.NonceRec) (attempts : List P.AttemptRec) (log : List (Bytes × Option Sig)) (stopped : Bool)
/-- The empty state. -/
def State.empty {P : Prep} : P.State := ⟨[], [], [], false⟩
/-- How an attempt is answered: from its index, the nonce's record, what the adversary named, the message and `μ`, what it
shows, its signature if accepted, and whether opening it stops the run. -/
abbrev Answer (Q : Type) (R : Q → Type) := ℕ → P.Kn → P.Pub → P.Arg → Bytes → Bytes →
  Prog Q R ((P.View × Option P.Rel) × Option Sig × Bool)

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (hash : Bytes → Prog Q R Out) (pk : PK) (answer : P.Answer Q R)
/-- The parties, as one host: calls to the oracles pass on by `up`, and attempts are answered by `answer`. -/
def parties : (x : Q₀ ⊕ P.Ask) → P.State → Prog Q R (Two R₀ Ask.Reply x × P.State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.nonce k), st => do
    let g ← sample (P.pub k)
    pure (g, { st with nonces := st.nonces ++ [⟨k, g, false, none⟩] })
  | .inr (.attempt n a msg), st =>
    match st.nonces[n]? with
    | some r => if r.spent then pure (none, st) else do
      let j := st.attempts.length
      let ((v, rel), σ, stops) ← answer j r.k r.pub a msg (← digest hash pk msg)
      pure (some (P.early v), { st with
        nonces := st.nonces.set n { r with last := some j },
        attempts := st.attempts ++ [⟨n, msg, v, rel, σ, stops⟩],
        log := (msg, none) :: st.log })
    | none => pure (none, st)
  | .inr (.reveal i), st =>
    match st.attempts[i]? with
    | some t =>
      match st.nonces[t.nonce]? with
      | some r => if r.spent = false ∧ r.last = some i then
          pure (some (P.late t.view, t.rel), { st with
            nonces := st.nonces.set t.nonce { r with spent := true },
            log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ st.log,
            stopped := st.stopped || t.stops })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
end Host

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The world of fixed functions `H` and ExpandA. -/
abbrev W : World := .plain H expandA
/-- A forger calls the oracles or asks the parties, with the seed, the matrix and all of `t`. -/
abbrev Forger := (Rho × Mat) × Vec 6 Fq → Prog ((W H expandA).Q ⊕ P.Ask) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : P.Forger H expandA) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- Runs a forger under the key `s` with attempts answered by `answer`. It wins with a signature that the stock verifier
accepts, on a message that no attempt took, if the run has not stopped. -/
def play (B : P.Forger H expandA) (a : Rho × Mat) (s : Pair) (answer : P.Answer Empty fun _ => Unit) :
    (W H expandA).Prog Prop := do
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (P.parties (fun y => call y) (W H expandA).hash pk answer) State.empty
  pure ((← accepts (W H expandA).hash 55 pk m σ) ∧ m ∉ st.log.map Prod.fst ∧ st.stopped = false)
/-- The true answer. -/
def trueAnswer (A : Mat) (s : Pair) : P.Answer Empty fun _ => Unit := fun _ k g a _ mu => do
  let r ← sample (P.real H A s k g a mu)
  pure (r.1, r.2, false)
/-- The online game, under a key with the distribution of FIPS 204. -/
def game (B : P.Forger H expandA) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  P.play H expandA B a s (P.trueAnswer H a.2 s)
end Game

/-! ## The reductions -/

section Reductions
variable (H : Bytes → Out) {Q : Type} {R : Q → Type}
/-- The first uniform view that fails the test, among `n`; `zero` stands in if all pass. -/
def failing (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) : Prog Q R P.View :=
  (·.getD P.zero) <$> firstSome (do
    let v ← sample (unif P.View)
    pure (if P.Passes k g t (chal H mu (P.high v)) v then none else some v)) n
/-- An attempt with no key. It asks `signer` at most once (by the coin `Gyre.Online.asks`), shows the outcome that Fit rebuilds
from the answer if it passes, and else shows a failing view. The second part is the signer's answer, shown or not. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (g : P.Pub) (a : P.Arg) (signer : Prog Q R (Option Sig))
    (mu : Bytes) : Prog Q R ((P.View × Option P.Rel) × Option Sig) := do
  let σ ← if ← Gyre.Online.asks (fun x => pure (H x)) L t mu then signer else pure none
  let shown ← σ.elim (pure none) fun σ => sample (P.fit H A t k g a σ)
  pure (← shown.elim ((·, none) <$> P.failing H k g t mu 128) pure, σ)
/-- An attempt on the value `b` in place of `A m - m'`, which shows a failing view in place of a passing one and opens
nothing. -/
def probe (A : Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (a : P.Arg) (mu : Bytes) (b : Vec 6 Fq) :
    Prog Q R ((P.View × Option P.Rel) × Option Sig × Bool) := do
  let v ← sample (P.view H A s k g a mu b)
  pure ((← if P.Passes k g (image A s) (chal H mu (P.high v)) v then P.failing H k g (image A s) mu 127 else pure v, none), none,
    false)

variable (expandA : Rho → Mat) (L : ℕ) (B : P.Forger H expandA)
/-- The forger of the stock signer. It knows no key. It answers nonces as the parties do, and each attempt by `simulated`
with at most one call of the signing oracle on the attempt's message. -/
def toStock : ((W H expandA).mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let up (y : (W H expandA).Q) := call (R := Two (W H expandA).R fun _ => Option Sig) (Sum.inl y)
  let hash (x : Bytes) := LowerBounds.Exact.up (W H expandA) ((W H expandA).hash x)
  Prod.fst <$> (B pk).serve (P.parties up hash (.of pk.1 pk.2) fun _ k g a msg mu => do
    let r ← P.simulated H L pk.1.2 pk.2 k g a (call (R := Two (W H expandA).R fun _ => Option Sig) (Sum.inr msg)) mu
    pure (r.1, r.2, false)) State.empty
/-- The distinguisher for attempt `τ`. It makes its own key and signs for itself. Earlier attempts are simulated, and later ones
are true. Attempt `τ` reads the sample, and shows a failing view in place of a passing one. -/
def test (τ : ℕ) : (W H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  P.play H expandA B a s fun j k g x msg mu =>
    if j < τ then do
      let r ← P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (W H expandA).hash 55 L a s msg) mu
      pure (r.1, r.2, false)
    else if j = τ then P.probe H a.2 s k g x mu b
    else P.trueAnswer H a.2 s j k g x msg mu
end Reductions
end Prep

/-! ## The claims -/

/-- **The shared lemma.** For a preprocessing with the four premises, a forger that starts `N` attempts gives a forger of the
stock signer with `L ≥ 6` passes and `t` given, for every function in place of the hash and of ExpandA. The loss for each
attempt is one term of decision MLWE at the masks' distribution, the term for the matrix and `2^-299`. The reductions draw from
the parts of `P`, so the bound is a security claim only for an instance whose parts are cheap programs and whose masks make
MLWE hard. In the two-of-three signer's instance (`Nunatak.prep`), `Kn` is the hidden piece `J` with the adversary's nonce
pieces, `Pub` the rounding `g`, `Arg` its attempt pieces, `Early` is `(w₁, ψ')` and `Late` is `ψ`. It gives the bound on that signer's
detached game (`Nunatak.maskPhase_of_wrapped`). -/
def Claim : Prop := ∀ (P : Prep), P.Masks → P.Uniform → P.Fit → P.Rare →
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : P.Forger H expandA), P.Starts H expandA B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (P.game H expandA B) ≤ W.euf65 true L (P.toStock H expandA L B) + ∑ τ ∈ range N, W.mlwe P.masks (P.test H expandA L B τ) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- The premises carry over to the preprocessing that shows all, so `Claim` also bounds the game in which the forger sees each
whole view at its message and each accepted signature at its opening. As in `Claim`, each attempt is drawn afresh, so this says
nothing of a game that keeps a hidden nonce for a further attempt. -/
def Full : Prop := ∀ P : Prep, P.Masks → P.Uniform → P.Fit → P.Rare →
  P.full.Masks ∧ P.full.Uniform ∧ P.full.Fit ∧ P.full.Rare
/-- The forger of the stock signer asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (P : Prep) (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : P.Forger H expandA),
  P.Starts H expandA B N → ∀ pk, (P.toStock H expandA L B pk).Calls Sum.isRight N
end Wrapped
