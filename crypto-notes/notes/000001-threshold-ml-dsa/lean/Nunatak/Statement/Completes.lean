import Nunatak.Statement.Protocol
/-! # Honest parties sign

A bound on forgers holds as well for a protocol that never signs. This file states that the five steps do sign. With no
corrupt party and a network that delivers the steps in order, `E₁` outputs the attempt's signature if its test at step 3
and the public test pass and the challenge has its 49 nonzero coefficients (`Whole`), and the stock verifier accepts it
(`Completes`). Whatever one party holds and whatever the hash, some draw of the hidden pieces passes both tests with `w₁ = 0`
(`CanComplete`). If the challenge of the message at `w₁ = 0` is whole, that draw meets all premises of `Completes`
(`CanSign`), so an attempt then signs with a positive chance over its nonce and its masks drawn together. The premise on the
hash is needed: step 5 outputs nothing on a challenge that is not whole, and under some hashes no challenge is. One point
shows the positive chance, and on some nonces the chance is zero. `Completes` is for one batch, one nonce and its first
attempt.

The second part runs the game's parties from the preprocessing on. An honest network asks for a new batch, a new nonce and a
new attempt, and delivers each message that a signer sends, `E₁`'s close among them (`honestRun`). The run *signs* if `E₁`
outputs a signature that the stock verifier accepts and that is the newest entry of the log. From any state, the game's first
state among them, it signs exactly as often as uniform hidden pieces meet the premises of `Completes` (`FromStart`). So it signs
with a positive chance under the premise of `CanSign` (`MaySign`). One point shows this, so it carries no useful number. A run
ends *in order* if it ends in a signature, in `E₁`'s close, which leaves the nonce free, or in `E₂`'s reject. Under the two named
rules at step 3, a run fails to end in order exactly as often as both tests pass under a challenge that is not whole
(`EndsOrderly`). The claim equates these two chances. It does not say that the two events are the same.

**Rates.** For one key, matrix and message, a run signs with chance at least an eighth of the *good share*, less a term for the
matrix (`HonestRate`). `Repeats` also fixes the key, the matrix and the message, and joins `HonestRate` alone: `N` runs in a row
fail with chance at most `(1 - r)^N` if each signs with chance `r`. `GameRate` is the rate of one run from key generation on. It
is a mean over keys and cannot stand for `r`, since the runs share the key. `GameRepeats` is the form that holds there: with the
mean good share `m`, `N` runs fail with chance at most `(1 - m) + m (7/8)^N` and a term for the matrix. The term `1 - m` does not
fall with `N`, so the claim does not exclude that this share of all keys never signs.

**Two premises.** The good share counts the values of `w₁` whose challenge is whole and *calm*, that is, `c t₀` is not large on
average, since the test limits the hints that `c t₀` may cause. It is a premise on the key and the hash, and no claim bounds it
for a random key or hash. At some short keys it is zero though every challenge is whole, and `HonestRate` then says nothing.
So the claims with a good share give no number at a key that key generation draws. The witness of `HonestRate` has the zero
key, which key generation draws with chance `9^-2816`, and the bounds of `GameRate` and `GameRepeats` and the two rates of
`TableRate` have no witness.
`Band.Statement.Rate` uses the same bound on `c t₀` and reports measured shares. The term for the matrix is the second premise.
It is a sum of `q^1536 - 1` terms, so nobody can check it for a given seed: for a fixed ExpandA it is the heuristic that ExpandA
acts as a random function. Its mean over a uniform matrix is at most `2^-188` (`CoarseSmall`), and `TableRate` joins this to the
two claims on the whole game, with a uniform table in place of ExpandA.

**One number.** With a uniform table in place of ExpandA, and a message that depends on `ρ` and `t₁` alone, a weaker bound needs
no premise on the key (`StockKeyRate`). If every challenge is whole, a run after key generation signs with chance at least
0.053. For `N` runs this bound stays under 0.424. So no claim shows that repeated runs at a key from key generation sign with
chance above 0.424, apart from those that rest on the mean good share, and none shows that a typical key signs in the end. No
claim gives a number for a given ExpandA.

**What is not covered.** Each run takes a new batch, a new nonce and the first attempt on it, so the runs are not those that
the design makes. The design measures the chances as 0.255 for step 3 and 0.596 for (T3), so 0.152 for an attempt, and spends
6.6 attempts on 1.7 nonces for a signature. These figures are not claimed here. The bound is coarser: at a good share near
one it spends eight batches and eight nonces. No claim covers

* a further attempt on a nonce after a close at step 3, which about three of four attempts of the design are (such an attempt
  draws new masks alone, and the term for the matrix needs the draw of the nonce);
* a second nonce or a second attempt in one batch, and several attempts side by side;
* signing from attempts that were prepared earlier, so each run needs all three parties, and no claim shows two signers that
  sign while the dealer is away;
* a message, pieces or keys that are chosen after the preprocessing has shown `g`, or after an earlier run: they are fixed
  before the first run;
* in `StockKeyRate`, a message that is chosen with `t₀` in view, although the game shows all of `t`, or that reads the matrix
  ExpandA(`ρ`), which with `t₁` fixes `t₀` up to `s₂` for a function with no bound on its work (by counting);
* a corrupt party that follows the steps;
* the random oracle model: each claim is for a fixed hash, and none bounds the share of whole challenges for a random one. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Function Common
open scoped BigOperators

/-- The network delivers the five steps of attempt 0 in order, and returns the signature that `E₁` outputs, if any. The messages `m₁`, `m₂`, `m₃`
that the asks name are not read, since both signers are honest. This network reads no reply but the last. It serves `Completes`, under
whose premises each of the five steps finds its message sent. -/
def deliver {M : EtaMac} (W : World) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (.step1 0 msg)) fun _ => .ask (.inr (.step2 0 msg m₁)) fun _ => .ask (.inr (.step3 0 m₂)) fun _ =>
    .ask (.inr (.step4 0 m₃)) fun _ => .ask (.inr (.step5 0 none)) fun r => .ret (Option.join r)
/-- `μ` under a fixed hash. -/
def fixedMu (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
/-- The high bits `w₁` of an attempt with the given pieces. -/
def highBitsOf (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Vec 6 (ZMod 16) :=
  w1Of (x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K))
/-- On true values, the rule `E` lets `E₁` go on at step 3, and the attempt gives the signature `σ`. -/
def PassesBoth (E : EarlyRule) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes) (σ : Sig) : Prop :=
  let mu := fixedMu H (.of a (image a.2 s)) msg
  let c := cOf H mu (highBitsOf a.2 X P)
  let v (K : Piece) := responsePiece a.2 (gOf X) K (X K) (P K) c (keyPieceAt piece roles K)
  E.opens (image a.2 s) c (highBitsOf a.2 X P) ((v 0).2 + (v 2).2) (topBits (v 1).2) ∧
    ∃ x, settle (LowerBounds.Exact.fixedHash H) a.2 s J X P mu = pure (x, some σ)

/-- **Honest parties sign.** Take a batch, a free nonce and a prepared attempt, as the preprocessing makes them with no
corrupt party, for any pieces, values `η` and MAC keys. If both tests pass on true values and the challenge has its 49
nonzero coefficients, the five steps output the attempt's signature, and the stock verifier accepts it. SampleInBall gives
fewer coefficients only if the hash's answer runs out of bytes. -/
def Completes : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (kB kB' : Signer → BatchKey) (kA kA' : Signer → AttemptKey M) (tB : Signer → Fin 256 → Tag)
    (tA : Signer → AttemptTags M) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → PassesBoth E H a s piece roles J X P msg σ →
  Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)) →
  let W : World := .plain H expandA
  let c : Corruption := ⟨p, false⟩
  let b := newBatch c piece roles kB kB' tB
  let n : NonceRec := ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
  let t := newAttempt c a.2 b 0 n P eta (highBitsOf a.2 X P + eta 0 + eta 1) kA kA' tA
  (∃ st, (deliver W msg m₁ m₂ m₃).serve (parties W c a s piece) ⟨[b], [n], [t], []⟩ = pure (some σ, st)) ∧
    accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True
/-- **Both tests can pass.** For every hash, matrix, short key, sharing of the key, message and pair of known pieces, some
hidden nonce piece and hidden attempt piece give `w₁ = 0` and pass both tests, under each of the two named rules at step 3.
The preprocessing draws these pieces uniformly. -/
def CanComplete : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles)
    (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  ∃ x p σ, highBitsOf a.2 (update X J x) (update P J p) = 0 ∧
    PassesBoth .allLowBits H a s piece roles J (update X J x) (update P J p) msg σ ∧
    PassesBoth .specified H a s piece roles J (update X J x) (update P J p) msg σ
/-- **The premises of `Completes` can be met together.** If the challenge of the message at `w₁ = 0` has its 49 nonzero
coefficients, some hidden nonce piece and hidden attempt piece pass both tests, under each of the two named rules, with a
challenge that has them too. -/
def CanSign : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles)
    (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) 0) →
  ∃ x p σ, PassesBoth .allLowBits H a s piece roles J (update X J x) (update P J p) msg σ ∧
    PassesBoth .specified H a s piece roles J (update X J x) (update P J p) msg σ ∧
    Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 (update X J x) (update P J p)))
/-- The MAC on `η` of the design exists: the field with `2^256` elements and an injective encoding in 24 blocks. Its number
`1/q^9 + 24/2^256` is at most `2^-206`. `Reduces` is the claim that makes this number the chance of a false value for a
request. -/
def DesignMac : Prop := ∃ M : EtaMac, M.blocks = 24 ∧ Fintype.card M.F = 2 ^ 256 ∧ M.forgery ≤ 1 / 2 ^ 206

/-! ## Whole runs of the game -/

/-- The values that the asks of one honest run name: the roles, and the pieces, values `η` and MAC keys, of which the game
reads those that the fixed party `P*` holds. The design draws what `P*` holds uniformly. The claims below hold for all values,
and so for any draw that is made before the run. -/
structure Holdings (M : EtaMac) where
  (roles : Roles) (batchKeys : Signer → BatchKey) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (eta : Signer → Eta)
  (keys : Signer → AttemptKey M)
/-- The honest network on attempt `j`. It gives both signers the message, delivers each message that a signer sends and no
other, and returns the signature that `E₁` outputs, if any. If `E₁` closes the attempt at step 3, it delivers the close to `E₂`
and the attempt ends there. If a signer sends nothing, it stops. -/
def honestSteps {M : EtaMac} (W : World) (j : ℕ) (msg : Bytes) : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (.step1 j msg)) fun r : Option (Msg1 M) => r.elim (.ret none) fun m₁ =>
  .ask (.inr (.step2 j msg m₁)) fun r : Option (Msg2 M) => r.elim (.ret none) fun m₂ =>
  .ask (.inr (.step3 j m₂)) fun r : Option (Option Msg3) => r.elim (.ret none) fun sent =>
  sent.elim (.ask (.inr (.close j)) fun _ => .ret none) fun m₃ =>
  .ask (.inr (.step4 j m₃)) fun r : Option (Option Msg4) => r.elim (.ret none) fun m₄ =>
  .ask (.inr (.step5 j m₄)) fun r : Option (Option Sig) => .ret r.join
/-- The honest network, after `b` batches, `n` nonces and `j` attempts. It asks the preprocessing for a new batch, a new nonce in
it and a new attempt on that nonce, and runs the attempt. The dealer is honest, so the game does not read the tags that these
asks name, and they are `0`. -/
def honestRun {M : EtaMac} (W : World) (b n j : ℕ) (v : Holdings M) (msg : Bytes) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (.batch v.roles v.batchKeys 0)) fun _ => .ask (.inr (.nonce b v.X)) fun _ =>
    .ask (.inr (.prepare b n v.P v.eta v.keys 0)) fun _ => honestSteps W j msg
/-- The honest network that makes at most `N` runs on one message, until `E₁` outputs a signature. It starts after `b` batches, `n`
nonces and `j` attempts, and each run adds one of each. Run `i` names the values `v i`. -/
def honestRuns {M : EtaMac} (W : World) (msg : Bytes) :
    (N b n j : ℕ) → (v : ℕ → Holdings M) → Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig)
  | 0, _, _, _, _ => pure none
  | N + 1, b, n, j, v => do
    (← honestRun W b n j (v 0) msg).elim (honestRuns W msg N (b + 1) (n + 1) (j + 1) fun i => v (i + 1)) fun σ => pure (some σ)
/-- The parties of the game, none of them corrupt, serve a network from the state `st`. The result is true if the network
returns a signature that the stock verifier accepts on `msg` and that is the newest entry of the log. -/
def signed (E : EarlyRule) {M : EtaMac} (W : World) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (network : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig)) (st : State M) (msg : Bytes) : W.Prog Prop := do
  let (out, st') ← network.serve (@parties M E W ⟨p, false⟩ a s piece) st
  out.elim (pure False) fun σ => do
    pure ((← accepts W.hash 55 (.of a (image a.2 s)) msg σ) ∧ st'.log.head? = some (msg, some σ))
/-- The chance that one honest run from the state `st` signs. The game's first state is `⟨[], [], [], []⟩`. -/
def signsFrom (E : EarlyRule) {M : EtaMac} (H : Bytes → Out) (expandA : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) : ℝ :=
  let W : World := .plain H expandA
  W.Pr (signed E W p a s piece (honestRun W st.batches.length st.nonces.length st.attempts.length v msg) st msg)
/-- The two named rules at step 3. -/
def EarlyRule.Named (E : EarlyRule) : Prop := E = .allLowBits ∨ E = .specified

/-- **From the preprocessing to the signature.** Under every rule at step 3 and from every state, an honest run signs exactly
as often as a uniform hidden nonce piece and a uniform hidden attempt piece meet the premises of `Completes`. -/
def FromStart : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat)
    (s : Pair) (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  signsFrom E H expandA p a s piece st v msg = Env.closed.Pr do
    let J := lackedBy ((⟨p, false⟩ : Corruption).role v.roles)
    let X := update v.X J (← sample (unif NoncePiece))
    let P := update v.P J (← sample (unif AttemptPiece))
    pure ((∃ σ, PassesBoth E H a s piece v.roles J X P msg σ) ∧
      Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)))
/-- **Honest parties sign with a positive chance.** For every matrix, short key, sharing of the key and message, and every hash
whose challenge for the message at `w₁ = 0` has its 49 nonzero coefficients, an honest run from any state, the game's first
state among them, signs with a positive chance under each named rule. -/
def MaySign : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat)
    (s : Pair) (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes),
  E.Named → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) 0) → 0 < signsFrom E H expandA p a s piece st v msg
/-- A run from the state `st` ends in order, with the output `out` and the state `st'`. It has added one batch, one nonce `n` and one
attempt `t`, and no signer still serves that attempt. All earlier records are as they were, where an abort would have dropped
the other nonces that the signer serves. The run has one of three ends. `E₁` closed the attempt, and the nonce is free at both
signers. Or `E₂` sent its reject, or `E₁` output a signature, and in these two cases the nonce is spent at both. -/
def Orderly {M : EtaMac} (st : State M) (out : Option Sig) (st' : State M) : Prop :=
  ∃ b n t more, st' = ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], more ++ st.log⟩ ∧ (∀ i, n.live i = none) ∧
    (out = none ∧ t.closed = true ∧ (∀ i, n.spent i = false) ∨
      out = none ∧ t.sent4 = some none ∧ (∀ i, n.spent i = true) ∨ out ≠ none ∧ ∀ i, n.spent i = true)
/-- **Honest runs end in order as often as the challenge allows.** Under each named rule and from every state, an honest run
fails to end in order exactly as often as uniform hidden pieces pass both tests under a challenge with fewer than 49 nonzero
coefficients. On such a challenge step 5 outputs nothing. The claim equates two chances and not two events. So under a hash
whose challenges are all whole, a run with no output ends in a close or a reject with chance one. -/
def EndsOrderly : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat)
    (s : Pair) (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes),
  E.Named → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  let W : World := .plain H expandA
  W.Pr (do
      let (out, st') ← (honestRun W st.batches.length st.nonces.length st.attempts.length v msg).serve
        (@parties M E W ⟨p, false⟩ a s piece) st
      pure (¬ Orderly st out st')) = Env.closed.Pr do
    let J := lackedBy ((⟨p, false⟩ : Corruption).role v.roles)
    let X := update v.X J (← sample (unif NoncePiece))
    let P := update v.P J (← sample (unif AttemptPiece))
    pure ((∃ σ, PassesBoth E H a s piece v.roles J X P msg σ) ∧
      ¬ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)))

/-- The challenge `c` is calm for `t`: the coefficients of `c t₀` sum in absolute value to at most `14,000 · 1,536`. -/
def CalmChallenge (t : Vec 6 Fq) (c : Fin 256 → ℤ) : Prop := ∑ k, |scale c (low t) k| ≤ 21504000
/-- The share of all values of `w₁` whose challenge on `μ` has its 49 nonzero coefficients and is calm for `t`. -/
def goodShare (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  Env.closed.Pr ((fun w1 => Whole (cOf H mu w1) ∧ CalmChallenge t (cOf H mu w1)) <$> sample (unif (Vec 6 (ZMod 16))))
/-- An envelope for a coefficient of `A y`, at a frequency of size `n`. It lies above `Regularity.phiF`, so that it serves for windows
a little narrower than the stock signer's. -/
def phiCoarse (n : ℕ) : ℝ := if n ≤ 10 then 1 - 3 * n ^ 2 / 2000 else if n ≤ 35 then 93 / 100 else 33 / n
/-- An upper bound that reads the matrix alone. Take `y` uniform on the stock signer's range, and a test that cuts each
coefficient of `y` and `w` as the tests of an attempt do. The chance that the test passes at `w = A y` and the chance that it passes
at a uniform `w` differ by at most half of this number (`Common.Regularity`). -/
def coarse (A : Mat) : ℝ := Regularity.bound Regularity.psiY (fun x => phiCoarse x.valMinAbs.natAbs) A
/-- **Honest parties sign often.** For every hash, matrix, short key, sharing of the key and message, an honest run from any
state signs with chance at least an eighth of the good share less `7/4 · coarse A`, under each named rule. The factor `7/4` is
`7/2` times the half in `coarse`: an attempt passes `κ = (2^23/q)^1280 ≤ 7/2` times as often as a nonce of the stock range fits. -/
def HonestRate : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat)
    (s : Pair) (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes),
  E.Named → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  goodShare H (image a.2 s) (fixedMu H (.of a (image a.2 s)) msg) / 8 - 7 / 4 * coarse a.2 ≤
    signsFrom E H expandA p a s piece st v msg
/-- The term for the matrix is small: over a uniform matrix its mean is at most `2^-188`. -/
def CoarseSmall : Prop := (∀ A, 0 ≤ coarse A) ∧ 𝔼 A, 7 / 4 * coarse A ≤ 1 / 2 ^ 188
/-- **Repeated runs sign.** Fix the key, the matrix and the message. If each run alone signs from the state `st` with chance at
least `r`, then at most `N` runs in a row from `st` fail with chance at most `(1 - r)^N`, under every rule at step 3. -/
def Repeats : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat)
    (s : Pair) (piece : Party → ModPair) (st : State M) (v : ℕ → Holdings M) (msg : Bytes) (N : ℕ) (r : ℝ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  (∀ i, r ≤ signsFrom E H expandA p a s piece st (v i) msg) →
  let W : World := .plain H expandA
  1 - (1 - r) ^ N ≤ W.Pr (signed E W p a s piece
    (honestRuns W msg N st.batches.length st.nonces.length st.attempts.length v) st msg)

/-! ## From key generation on -/

/-- The chance that the whole game signs within `N` honest runs. Key generation runs as in `game`. The pieces of the key that `P*`
holds, the values that the runs name and the message may depend on `ρ`, the matrix and `t`. -/
def signsInGame (E : EarlyRule) {M : EtaMac} (H : Bytes → Out) (expandA : Rho → Mat) (p : Party)
    (named : Key → Party → ModPair) (v : Key → ℕ → Holdings M) (msg : Key → Bytes) (N : ℕ) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let a ← W.matrix; let s ← sample Stock.key
    let k : Key := (a, image a.2 s)
    let piece := update (named k) p ((modq s.1, modq s.2) - ∑ p' ∈ univ.erase p, named k p')
    signed E W p a s piece (honestRuns W (msg k) N 0 0 0 (v k)) ⟨[], [], [], []⟩ (msg k)
/-- The mean of the good share over the seed and the key that key generation draws. -/
def meanShare (H : Bytes → Out) (expandA : Rho → Mat) (msg : Key → Bytes) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let a ← W.matrix; let s ← sample Stock.key; let w1 ← sample (unif (Vec 6 (ZMod 16)))
    let c := cOf H (fixedMu H (.of a (image a.2 s)) (msg (a, image a.2 s))) w1
    pure (Whole c ∧ CalmChallenge (image a.2 s) c)
/-- The mean of the term for the matrix over the seed. -/
def matrixTerm (expandA : Rho → Mat) : ℝ := 𝔼 rho, min 1 (7 / 4 * coarse (expandA rho))
/-- **The whole game.** One honest run after key generation signs with chance at least an eighth of the mean good share less the
mean term for the matrix. Both terms are premises. -/
def GameRate : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party)
    (named : Key → Party → ModPair) (v : Key → ℕ → Holdings M) (msg : Key → Bytes), E.Named →
  meanShare H expandA msg / 8 - matrixTerm expandA ≤ signsInGame E H expandA p named v msg 1
/-- **Repeated runs of the whole game.** With the mean good share `m`, at most `N` honest runs after key generation fail with chance
at most `(1 - m) + m (7/8)^N` and eight times the mean term for the matrix. The runs share the key, so `1 - m` stays for every `N`. -/
def GameRepeats : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (p : Party)
    (named : Key → Party → ModPair) (v : Key → ℕ → Holdings M) (msg : Key → Bytes) (N : ℕ), E.Named →
  let m := meanShare H expandA msg
  1 - signsInGame E H expandA p named v msg N ≤ (1 - m) + m * (7 / 8) ^ N + 8 * matrixTerm expandA
/-- **A uniform table for ExpandA.** Draw ExpandA as a uniform function from seeds to matrices, apart from the hash. The term for
the matrix then has a mean of at most `2^-188`. So `GameRate` and `GameRepeats` hold in the mean with a number in its place, and the
mean good share `m` is the one premise left. -/
def TableRate : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (M : EtaMac) (p : Party)
    (named : Key → Party → ModPair) (v : Key → ℕ → Holdings M) (msg : Key → Bytes), E.Named →
  let m := 𝔼 expandA, meanShare H expandA msg
  (𝔼 expandA, matrixTerm expandA) ≤ 1 / 2 ^ 188 ∧
    m / 8 - 1 / 2 ^ 188 ≤ (𝔼 expandA, signsInGame E H expandA p named v msg 1) ∧
    ∀ N, 1 - (𝔼 expandA, signsInGame E H expandA p named v msg N) ≤ (1 - m) + m * (7 / 8) ^ N + 1 / 2 ^ 185
/-- The share of all values of `w₁` whose challenge has its 49 nonzero coefficients, in the mean over the seed and the key that key
generation draws. -/
def wholeShare (H : Bytes → Out) (expandA : Rho → Mat) (msg : Key → Bytes) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let a ← W.matrix; let s ← sample Stock.key; let w1 ← sample (unif (Vec 6 (ZMod 16)))
    pure (Whole (cOf H (fixedMu H (.of a (image a.2 s)) (msg (a, image a.2 s))) w1))
/-- **A number at a stock key.** Draw ExpandA as a uniform function from seeds to matrices, apart from the hash, and let the
message depend on `ρ` and `t₁` alone. With the mean share `w` of whole challenges, at most `N` honest runs after key generation sign
with chance at least `(1 - (7/8)^N) (w - 0.576)`. For one run this is `w/8 - 0.072`, so 0.053 if every challenge is whole. The claim
has no premise on the key or the matrix: over the table, `t` is uniform for all but `256/9^5` of the keys, and `t₀` is then nearly
independent of the challenge. The game shows all of `t`, and a message that is chosen with `t₀` in view, or that reads the matrix, is
outside the claim. -/
def StockKeyRate : Prop := ∀ (E : EarlyRule) (H : Bytes → Out) (M : EtaMac) (p : Party) (named : Key → Party → ModPair)
    (v : Key → ℕ → Holdings M) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (N : ℕ), E.Named →
  let chosen (k : Key) := msg k.1.1 (high k.2)
  (1 - (7 / 8) ^ N) * ((𝔼 expandA, wholeShare H expandA chosen) - 0.576) ≤
    𝔼 expandA, signsInGame E H expandA p named v chosen N
end Nunatak.Protocol
