import Nunatak.Band.Statement.Completes
import Nunatak.Band.Statement.Rate
/-! # Whole runs: from the preprocessing to the signature, what `E₁` outputs, and where words open

An *honest run* takes one attempt from the preprocessing on, with no corrupt party and a network that reads each reply and
delivers no message that was not sent (`honestRun`). From every state it ends in order, and no check fails (it sends the
dealer no request, so the dealer's tests of role and `ω` are not run): both signers end
the attempt because the band passes the cap, or both reject it, or `E₁` outputs the logged signature (`EndsOrderly`). The network
follows the schedule of `Statement.Protocol`, in which both signers run the test. In a schedule where `E₁` relays the dealer's
answer, `E₂` tests only after `E₁` has passed, and no claim runs that schedule. The parties of the game ignore a step whose message
was not sent, so `EndsOrderly` is a claim on the parties, and does not test that the network reads the replies.

`FromStart` starts from any state in which `𝖦` has no value yet at the points of the new attempt, such as the game's first state. A
state after earlier attempts serves only if nobody has queried `𝖦` at the number of the new attempt, and one such query voids the
premise. An honest run gives `𝖦` a value at its own number alone (`EndsOrderly`), so the premise still holds after honest runs from
the first state. No claim bounds the chance that several runs sign. The run signs exactly as often as one attempt of the
online game passes, and so with chance at least a tenth of the calm share less `lossOf A` (`HonestRate`). This bound has a number
only under premises on the key, the hash and the matrix, and `Statement.StockKey` gives a smaller one in the mean over keys. For every short key, hash and matrix the chance is positive (`MaySign`), by
one point.

`Outputs` holds for every network and every corrupt party: an honest `E₁` outputs only a signature that is logged on the message
that it took, and that the stock verifier accepts, but for the loss of the protocol layer. The claim ties the output to the
message and not to the attempt, so the logged signature of another attempt on that message also counts. `Outputs` bounds a
bad event alone: no claim says that `E₁` signs beside a corrupt party that follows the steps.

`Opens` holds for every network too. It ties the dealer's answers to the steps: wherever an honest signer shows a salt to a
corrupt signer in the design (`Statement.Protocol`), the dealer's word at that point opens in the game, to the cells that the honest signer sent, but
for the same loss. It says nothing of an attempt with two honest signers. There the dealer answers no
request, and a salt travels on an encrypted link between the two. No claim shows that honest steps reach both parts of `Opens` beside a corrupt signer.

The dealer's keys and words are ideal values (`Statement.Protocol`), and the checks against them are tests of equality with
true values inside steps 3 to 5, so no claim here sees a fault in what a dealer computes from `c~` and the band. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf Corruption ModPair keyPieceAt Eta)
open LowerBounds.Exact (fixedHash)
open scoped BigOperators
variable {M : Mac}

/-- The reply of a signer lets the attempt go on. At steps 1 and 2 the signer has sent its message. At step 3 it has sent its
fine cells, so it has not ended the attempt above the cap. At step 4 its test has passed. -/
def Ask.goesOn : (x : Ask M) → x.Reply → Bool
  | .step1 .., r => r.isSome
  | .step2 .., r => r.isSome
  | .step3 .., r => r.join.isSome
  | .step4 .., r => r.any Prod.fst
  | _, _ => false
/-- The network has each signer `i` take the step `x i`, `E₁` first, and reads both replies. It runs `next` if both let the attempt go
on, and else it stops with no output. -/
def toBoth (W : World) (x : Signer → Ask M) (next : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig)) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (x 0)) fun r₀ => .ask (.inr (x 1)) fun r₁ => if (x 0).goesOn r₀ ∧ (x 1).goesOn r₁ then next else .ret none
/-- The honest network. It asks the preprocessing for a new attempt, which gets the number `j`, and gives both signers the
message. It delivers steps 2 to 4 to both signers and step 5 to `E₁`, each only if both replies to the step before let the attempt
go on, and returns what `E₁` outputs. So it stops after step 3 if the band passes the cap, and after step 4 on a reject. The
messages `m₁` to `m₄` that the asks name are not read, since both signers are honest. -/
def honestRun (W : World) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (j : ℕ) (msg : Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine)
    (m₄ : Low) : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (.prepare roles X u own keys tags)) fun _ =>
  toBoth W (.step1 j · msg) <| toBoth W (.step2 j · m₁) <| toBoth W (.step3 j · m₂) <| toBoth W (.step4 j · m₃) <|
  .ask (.inr (.step5 j m₄)) .ret
/-- The chance that an honest run from the state `st`, with no corrupt party, ends in a signature that the stock verifier accepts
and that is the one new entry of the log. The fixed party `p` names its holdings, as in the game. -/
def signsFrom (H : Bytes → Out) (expandA : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let (out, st') ← (honestRun W roles X u own keys tags st.attempts.length msg m₁ m₂ m₃ m₄).serve
      (parties W ⟨p, false⟩ a s piece) st
    out.elim (pure False) fun σ => do
      pure ((← accepts W.hash 55 (.of a (image a.2 s)) msg σ) ∧ st'.log = (msg, some σ) :: st.log)
/-- **From the preprocessing to the signature.** The run signs exactly as often as an attempt of the online game passes, on
the holdings of `p`, a uniform rounding `g` and uniform offsets. -/
def FromStart : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → (∀ ω, st.table (st.attempts.length, ω) = none) →
  signsFrom H expandA p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ = Env.closed.Pr do
    let g ← sample (unif (Vec 5 (ZMod 8))); let ζ ← sample (unif Offsets)
    let n : Named := ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
    let r ← attempt (fixedHash H) a.2 s n (fixedMu H (.of a (image a.2 s)) msg)
    pure (r.2 ≠ none)
/-- **Honest parties sign often.** The run signs with chance at least a tenth of the calm share less `lossOf A`. -/
def HonestRate : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → (∀ ω, st.table (st.attempts.length, ω) = none) →
  calmShare H (image a.2 s) (fixedMu H (.of a (image a.2 s)) msg) / 10 - lossOf a.2 ≤
    signsFrom H expandA p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄
/-- **Honest parties sign with a positive chance.** For every hash, matrix, short key, sharing of the key and message, the run
signs with a positive chance, from every state and with no premise on `𝖦`. One point shows this (`CanComplete`), so the claim
carries no useful number. -/
def MaySign : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  0 < signsFrom H expandA p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄
/-- A run on `msg` from the state `st` ends in order, with the output `out` and the state `st'`. It has added one attempt `t` and one
entry of the log, which is the message with the output, and all earlier records are as they were. `𝖦` keeps its values, and has
new ones at the number of `t` alone. The run has one of three ends. Both signers took step 3 and ended the attempt there (that
the band passed the cap is read from the program, not from these marks, which any record with them meets; `Proof`'s `tail_run`
shows the tie), so neither sent fine cells. Or both ran the test and rejected, so `E₂` sent no low bits. Or both passed,
and `E₁` output a signature and is done. A failed check stops a signer at step 2, at step 4 before its verdict, or at step 5 with
no output, and none of the three ends allows this. -/
def Orderly (st : State M) (msg : Bytes) (out : Option Sig) (st' : State M) : Prop :=
  ∃ t, st'.attempts = st.attempts ++ [t] ∧ st'.log = (msg, out) :: st.log ∧
    (∀ x, x.1 ≠ st.attempts.length ∨ st.table x ≠ none → st'.table x = st.table x) ∧
    (out = none ∧ (∀ i, t.topHeard i ≠ none ∧ t.band i = none ∧ t.stopped i = true) ∨
      out = none ∧ (∀ i, t.verdict i = some false ∧ t.stopped i = false) ∨
      out ≠ none ∧ (∀ i, t.verdict i = some true) ∧ t.stopped 0 = true ∧ t.stopped 1 = false)
/-- **Honest parties meet no failed check.** From every state, with no premise on `𝖦`, an honest run ends in order, and the stock
verifier accepts its output, if there is one. So a run with no output ends above the cap or in a reject. -/
def EndsOrderly : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  let W : World := .plain H expandA
  W.Pr (do
    let (out, st') ← (honestRun W roles X u own keys tags st.attempts.length msg m₁ m₂ m₃ m₄).serve
      (parties W ⟨p, false⟩ a s piece) st
    pure (Orderly st msg out st' ∧ ∀ σ ∈ out, accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True)) = 1

/-- The signature that an answer holds, with the number of its attempt: only step 5 gives one. -/
def outputOf {W : World} : (x : W.Q ⊕ Ask M) → Two W.R Ask.Full x → List (ℕ × Sig)
  | .inr (.step5 j _), (some σ, _) => [(j, σ)]
  | _, _ => []
/-- A network, with a list of all that `E₁` outputs in the run as its result. -/
def recorded {W : World} {α : Type} (p : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Full) α) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Full) (List (ℕ × Sig)) :=
  Prod.snd <$> p.serve (fun x l => (fun y => (y, outputOf x y ++ l)) <$> call x) []
/-- **`E₁` outputs only a signature logged on its message.** Take the run of the game, with any forger as the network and any corrupt party
or none. The chance that `E₁` outputs, for some attempt, a value that is not logged as a signature on the message that `E₁`
took for this attempt, or that the stock verifier refuses, is at most the loss of the protocol layer. -/
def Outputs : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (c : Corruption) (N n : ℕ)
    (B : Forger (.plain H expandA) M), B.Bounded N n →
  let W : World := .plain H expandA
  W.Pr (do
    let a ← W.matrix; let s ← sample Stock.key
    let (named, x) ← B.first (a, image a.2 s)
    let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
    let (outs, st) ← (recorded (B.rest x)).serve (withDealer W c a s piece) (⟨fun _ => none, [], []⟩, fun _ => none)
    pure (∃ o ∈ outs, ¬ ∃ t ∈ st.1.attempts[o.1]?, ∃ msg ∈ t.message 0, (msg, some o.2) ∈ st.1.log ∧
      accepts (fixedHash H) 55 (.of a (image a.2 s)) msg o.2 = pure True)) ≤ M.loss N n

/-- In attempt `t`, with the number `j`, the dealer's words open wherever the partner of a corrupt signer `k` has shown a salt. The
partner shows its first salt with its coarse cells at step 2, which stores its challenge. A request at this `c~`, with any
band, then opens these cells. `E₂` shows its second salt with its low bits at step 4, if its test passed and it heard the true
fine cells of `E₁`. A request at its `c~` and its band then opens its fine cells and these low bits too. -/
def WordsOpen (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (j : ℕ) (t : AttemptRec M) :
    Prop := ∀ k ch ζ π, c.At t.roles (roleOf k) → t.seen k.rev = some (ch, ζ) →
  let v := sentAt a.2 piece t ch.2.2 ζ k.rev
  ∃ rest, dealer W c a s piece t ⟨k, j, (t.own k.rev).2, ch.2.1, π⟩ = pure (some (.cells (topOf v) rest)) ∧
    (k = 0 → t.band 1 = some π → t.verdict 1 = some true →
      t.fineHeard 1 = some (fineOf π (sentAt a.2 piece t ch.2.2 t.trueOffsets 0)) → rest = some (fineOf π v, lowOf v))
/-- **Words open wherever a salt is shown to a corrupt signer.** Take the run of the game, with any forger as the network. The
chance that it ends with an attempt in which a corrupt signer was shown a salt at a point where the word does not open, or
opens other cells, is at most the loss of the protocol layer. The claim is void for attempts with two honest signers. -/
def Opens : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (c : Corruption) (N n : ℕ)
    (B : Forger (.plain H expandA) M), B.Bounded N n →
  let W : World := .plain H expandA
  W.Pr (do
    let a ← W.matrix; let s ← sample Stock.key
    let (named, x) ← B.first (a, image a.2 s)
    let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
    let (_, st) ← (B.rest x).serve (withDealer W c a s piece) (⟨fun _ => none, [], []⟩, fun _ => none)
    pure (∃ j, ∃ t ∈ st.1.attempts[j]?, ¬ WordsOpen W c a s piece j t)) ≤ M.loss N n
end Nunatak.Band.Protocol
