import Nunatak.Statement.Strong
/-! # The signing protocol among three parties, with tags

This file holds the protocol that the parties run after an ideal preprocessing, and its reduction to the online game.

**Parties, roles and pieces.** Three parties hold the key as a sum of three pieces, one for each pair of parties. Work goes
in batches, and each batch has its own roles: a dealer, a first signer `E₁` and a second signer `E₂`. Within a batch, piece
`A` is that of the dealer and `E₁`, piece `B` that of the dealer and `E₂`, and piece `C` that of the two signers. So each role
lacks one piece. Nonces and attempts have new pieces, listed by these letters. The pieces of the key stay with their pairs
of parties while roles change, so they are listed by the party that lacks them, and `keyPieceAt` turns a letter into that
party. The preprocessing shows the signers the masked high bits `ŵ₁ = w₁ + η_A + η_B`.

**Tags.** The dealer gives each signer tags on the values of the piece that they share, under MAC keys that the dealer
shares with the other signer. A batch has its own matrix `χ` and key tags for each signer, and an attempt has its own
one-time keys. A nonce that is neither spent nor dropped may serve a new attempt, in its own batch or in another batch with
the same roles.

**On a message.** A message is the formatted string `M'` of FIPS 204, context included. The signers speak in turn.

1. `E₁` takes the message and sends `η_A` with its tag.
2. `E₂` takes the message, checks the tag, computes `w₁` and `c`, and sends `η_B` with its tag and the top 16 bits of `ψ'_B`.
3. `E₁` checks the tag and computes `c`. If (T1) or (T2) can fail for some value of the low bits, it closes the attempt and
   sends `E₂` a close, so that the nonce may serve a further attempt. Otherwise it marks the nonce spent and sends `ψ_A`,
   `ψ'_A` and their tag. The claims hold for any rule in this place that reads the same values (`EarlyRule`), among them that of the specification (section 6 of specs/nunatak.md).
4. `E₂` marks the nonce spent, checks the tag and runs the test. If all hold, it sends the low bits of `ψ'_B`, `ψ_B`, their
   tag, its dither `u_B` and its mask `m_B`, the *release*. If the test fails, it sends a reject. In place of the test it may
   send a *skip*, which shows nothing. The design skips every attempt that opens after a release under the same approval
   of the message. Here the adversary chooses the skips.
5. `E₁` takes a reject or a skip as the end of the attempt. On a release it checks that the top and low bits of `ψ'_B`
   name a value below `q`, that each entry of `m_B` lies in `[-171, 170]`, the tag and the test, and that `8` divides each
   `ψ + g - U`, so that `z` is exact. It builds the signature, and outputs it if the hint leads back to `w₁`, the challenge
   has its 49 nonzero coefficients and the stock verifier accepts it.

The top bits of step 2 are checked only at step 5, with the low bits, so false ones decide only whether `E₁` goes on. The
values `u_B` and `m_B` carry no tag. A corrupt `E₂` may send others, which shifts `z` by an amount that it knows. If the
shifted triple still verifies, it is on a signed message, and it wins the strong game as any other forgery does. The
checks of step 5 before the verifier are those of the design: they refuse values that the verifier might accept, such as
a hint that leads to another `w₁` under the same `c~`.

**Rules of use.** An attempt takes one message, once. A signer *serves* at most one attempt on a nonce at a time, and may
mark the nonce spent. A nonce is *free* at a signer that serves no attempt on it and has not marked it spent. `E₁` starts an
attempt only on a free nonce, and the nonce becomes free again only when `E₁` closes the attempt at step 3 on the low bits.
`E₂` refuses a spent nonce at step 2 and closes its earlier attempt on a nonce when it answers a new one. The nonce becomes
free at `E₂` when it takes `E₁`'s close. Step 4 of an attempt that `E₂` serves leaves the nonce spent. `E₂` refuses step 4 of a
closed attempt as an abort (below), which leaves the nonce free if it was free.

**Sessions and aborts.** Each party signs in one session at a time. The model adds these rules to tie it to the design.
Each only makes an honest signer refuse, drop or free more, or shows the adversary what the parties' state already fixes,
and reads only marks and values that the simulator holds. So the simulator applies each rule as the parties do, and asks
the online game nothing new.

- *An abort ends the session.* A signer aborts when it meets a failed tag, a message that it did not expect, a message for
  an attempt that is not in its session, or a value out of range. Its party ends its session (`State.endSession`): on every
  nonce, in any batch and role, the party stops serving its attempt and marks that nonce spent. This drops the nonce of the
  failing attempt if the signer was serving it, and `E₂` also drops the nonce of an attempt that it takes and refuses at
  step 2. A nonce that is free at the signer otherwise stays free. Spent marks never go back, so a dropped nonce serves no
  further attempt.
- *The adversary may end a session.* The design also aborts on malformed bytes, a failed MAC on the link and a timeout, and
  a caller may leave a session or start a new one. Typed messages and an ideal link cannot carry these, so the adversary
  may end any party's session at any time (`Ask.abandon`). A call of the design is then a run of these steps, with the
  adversary's choices. Ending sessions can deny service, as the design says.
- *`E₁`'s close reaches `E₂`.* `E₂` frees the nonce of an attempt that it serves and has not spent (`Ask.close`), and
  refuses step 4 of that attempt from then on. The nonce stays unspent, as it was at `E₁`. `E₂` could already answer a new
  attempt on it, which closes the old one, so the close allows nothing new.
- *A skip shows nothing* (`Ask.skip`). `E₂` spends the nonce and sends no value, so nothing of the attempt opens.
- *Step 5 refuses more.* Its checks before the verifier read only values that `E₁` holds or received. Its reply shows a
  failed tag apart from a later failure, as the design's caller learns which check failed. The honest parties
  (`parties`) accept a false value whose tag holds, which is the event that `Reduces` pays for. The simulator refuses every
  false `η`, `ψ` or `ψ'` at the check of its tag, and it checks the tag of a true value with keys from its own state. The
  values `u_B` and `m_B` carry no tag, so it takes any that pass the checks of step 5, and outputs the shifted signature as
  the parties do.

**The adversary.** It corrupts at most one party, before key generation, and runs the network: it sees every message and
decides which step an honest signer takes next. A corrupt signer sends any values, and a corrupt dealer gives any tags.
A message counts as signed once the last honest signer of some attempt takes it in the order of the steps: `E₁` at step 1
if `E₂` is corrupt, and else `E₂` at step 2, if `E₁` is corrupt or has already taken the same message. So a signed message is
one that every honest signer of an attempt has taken. The converse fails in one case: if step 2 comes before step 1 between
two honest signers, `E₂` takes the message and aborts, `E₁` may take it later, and it stays unsigned. This only counts more
forgeries as wins. The game names one party `P*` (`Corruption`). If `P*` is corrupt, the adversary plays it. If no party is
corrupt, `P*` is any fixed party: it follows the protocol, the adversary gets neither `ŵ₁` nor its tags from the
preprocessing, and a message is signed only when both signers have taken it.

**What is ideal.** The preprocessing, key generation and the draw of MAC keys are ideal. So is the link between two honest
signers, an authenticated channel that covers the message: the adversary can read, delay and drop, and cannot change. The
design builds it from a MAC under a key that the two signers share, and the chance of forging that MAC is outside the claim.
`Nunatak.Engine` ties the engine that makes the preprocessing to this ideal preprocessing (its `Realizes`), with a
corrupt party and a network that reads all messages; `Statement.Adder` here holds the adder for parties that follow it.

**Where the model gives the adversary more than the design does.** It names all that `P*` holds, corrupt or not: its two
pieces of the key (after it has seen `ρ` and `t`, and the third piece is then the key less these), its pieces of nonces and
attempts, and the MAC keys that it shares. The design draws these uniformly, which a forger may do too. Other pieces and
keys are uniform. The adversary sees the rounding `g` whatever the role of `P*`. `E₂` tests each attempt
whose step 4 is delivered, or skips it when the adversary asks. In the design, `E₂` skips exactly the attempts that open
after a release under the same approval or in the same session, and refuses to start one there, which is an abort. The
adversary reproduces this by its choice of skips and by ending the session. An attempt may be prepared in any batch with
its nonce's roles, where the design allows the nonce's own batch and later ones. `E₂` answers a new attempt on a nonce on
which it serves another, where the design refuses this start and ends the session. Timeouts are the adversary's to call.

**What is not covered.** The claims are for the schedule of five steps above and for one key. The design's variant in three
flights is not modelled, and neither is corruption after key generation. The marks on nonces and attempts are perfect
state. A signer whose state is restored or copied can answer two challenges on one nonce, which shows `(c - c') s` for a
piece and so the key. All three parties prepare a batch, and one fixed pair signs from it. An abort spends every nonce that
the party serves, in any batch and role, so a party that runs sessions side by side and aborts one of them alone is outside
the claims. No claim says that one approval of a message gives at most one signature, as the design intends: the adversary
chooses the skips, and the log takes any number of signatures on a signed message. That honest parties sign is the subject
of `Statement.Completes`.

**The claim.** A forger of this game gives a forger of the online game that wins as often, apart from the chance that an
honest signer accepts a false value under a tag. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Function Common
open scoped BigOperators

/-! ## Roles, pieces and tags -/

/-- The three parties. -/
abbrev Party := Fin 3
/-- The three roles: `0` is the dealer, `1` the first signer and `2` the second signer. -/
abbrev Role := Fin 3
/-- The party in each role. -/
abbrev Roles := Role ≃ Party
/-- The two signers: `0` is `E₁` and `1` is `E₂`. -/
abbrev Signer := Fin 2
/-- The piece that a role lacks: the dealer lacks `C`, the first signer `B` and the second signer `A`. -/
abbrev lackedBy (r : Role) : Piece := r.rev
/-- The role that lacks a piece. -/
abbrev lacking (K : Piece) : Role := K.rev
/-- The role of a signer. -/
abbrev roleOf (i : Signer) : Role := i.succ
/-- The piece that a signer shares with the dealer: `A` for `E₁` and `B` for `E₂`. -/
abbrev pieceOf (i : Signer) : Piece := i.castSucc
/-- The party `P*` whose holdings the adversary names, and whether it is corrupt. -/
structure Corruption where (party : Party) (active : Bool)
/-- The role of `P*`. -/
def Corruption.role (c : Corruption) (roles : Roles) : Role := roles.symm c.party
/-- The party in role `r` is corrupt. -/
def Corruption.At (c : Corruption) (roles : Roles) (r : Role) : Prop := c.active = true ∧ c.role roles = r
/-- A pair of vectors modulo `q` in the shape of a key: a piece of the key, `(ξ_K, ξ'_K)` or `(ψ_K, ψ'_K)`. -/
abbrev ModPair := Vec 5 Fq × Vec 6 Fq
/-- The piece of the key that has the letter `K` under the given roles, where `piece p` is the piece that party `p` lacks. -/
def keyPieceAt (piece : Party → ModPair) (roles : Roles) (K : Piece) : ModPair := piece (roles (lacking K))
/-- A value `η`, which masks `w₁`. -/
abbrev Eta := Vec 6 (ZMod 16)
/-- A vector tag: nine elements of `ℤ/q`. -/
abbrev Tag := Fin 9 → Fq
/-- The matrix `χ` of a verifier: nine rows on the 2816 coefficients of `(ψ, ψ')`. -/
abbrev Chi := Fin 9 → ModPair
/-- `χ v`. -/
def applyChi (χ : Chi) (v : ModPair) : Tag := fun r => ∑ i, (χ r).1 i * v.1 i + ∑ k, (χ r).2 k * v.2 k
/-- The MAC key of a batch for the values of one signer: `χ` and the masks `K_k` of the key tags. -/
abbrev BatchKey := Chi × (Fin 256 → Tag)
/-- `(8 c s₁, -16 c s₂)` for a piece `(s₁, s₂)` of the key. -/
def keyPart (c : Fin 256 → ℤ) (s : ModPair) : ModPair := (8 • scale c s.1, -(16 • scale c s.2))
/-- The key tags `U_k = χ (8 X^k s₁, -16 X^k s₂) + K_k`. -/
def keyTags (κ : BatchKey) (s : ModPair) : Fin 256 → Tag := fun k => applyChi κ.1 (keyPart (Pi.single k 1) s) + κ.2 k
/-- `Σ_k c_k U_k`. -/
def combine (c : Fin 256 → ℤ) (U : Fin 256 → Tag) : Tag := ∑ k, c k • U k
/-- `ξ_K = X_K mod q`. -/
def xi (x : NoncePiece) : Vec 5 Fq := fun i => ((x i).val : Fq)
/-- `ξ'_K = X'_K mod q`. -/
def xi' (A : Mat) (g : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (p : AttemptPiece) : Vec 6 Fq :=
  fun k => ((x'Of K (wOf A K g x (maskImage A p)) (dither'Of p) k).val : Fq)
/-- `(ψ_K, ψ'_K) = (ξ_K + 8 c s_{1,K}, ξ'_K - 16 c s_{2,K})`. -/
def responsePiece (A : Mat) (g : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (p : AttemptPiece) (c : Fin 256 → ℤ)
    (s : ModPair) : ModPair := (xi x, xi' A g K x p) + keyPart c s
/-- The top 16 of the 23 bits of each value. -/
def topBits (v : Vec 6 Fq) : Vec 6 (Fin (2 ^ 16)) := fun k => Fin.ofNat _ ((v k).val / 128)
/-- The low 7 bits of each value. -/
def lowBits7 (v : Vec 6 Fq) : Vec 6 (Fin 128) := fun k => Fin.ofNat _ (v k).val
/-- The value with the given top and low bits, read modulo `q`. Bits that name a value of `q` or more, which only a corrupt
`E₂` sends, wrap around. At step 3 the rule decides what follows: `EarlyRule.allLowBits` tests the wrapped values, and
`EarlyRule.specified` aborts on a top value above `65472`. The claims hold for every rule, since the top bits decide only
what `E₁` does at step 3. Step 5 refuses bits that name no value below `q` (`InRange`), and checks the joined value under
its tag. -/
def joinBits (hi : Vec 6 (Fin (2 ^ 16))) (lo : Vec 6 (Fin 128)) : Vec 6 Fq := fun k => (128 * (hi k).val + (lo k).val : ℕ)
/-- One test for step 3: (T1) and (T2) hold for every value of the low bits of `ψ'_B`, where `own` is `ψ'_A + ψ'_C`. The
constant `1696 = κ + 8β = 128 + 8 · 196`, the lower end of the window of (T3), stands in for `ψ`, so that (T3) holds and the
test reads (T1) and (T2) alone. -/
def PassesForAllLowBits (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (own : Vec 6 Fq)
    (hi : Vec 6 (Fin (2 ^ 16))) : Prop :=
  ∀ lo, Passes t c (w1, own + joinBits hi lo, fun _ => 1696)
/-- The specification's test for step 3, by coefficient. The top value `k` names the values from `128 k` to
`min(128 k + 127, q - 1)`, so `65472` names one value. (T1) and (T2) are tested at the two ends `lo` and `up` of the range of
`ψ'`, with no reduction of `up` modulo `q`. -/
def Early (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (own : Vec 6 Fq) (hi : Vec 6 (Fin (2 ^ 16))) : Prop :=
  let lo (k : Fin (6 * 256)) : ℤ := (own k + ((128 * (hi k).val : ℕ) : Fq)).val
  let up (k : Fin (6 * 256)) : ℤ := lo k + if (hi k).val = 65472 then 0 else 127
  let e := scale c (low t)
  (∀ k, 3648 ≤ lo k ∧ up k < q - 3648) ∧
  #{k | 261888 < (up k + (w1 k).val - 8 * G + 432) / 16 + e k ∨
    -((429 - (lo k + (w1 k).val - 8 * G)) / 16) + e k ≤ -261888} ≤ 55
/-- The rule of `E₁` at step 3. It reads `t`, `c`, `w₁`, `ψ'_A + ψ'_C` and the top bits received. `E₁` goes on if `opens` holds.
Otherwise it aborts if `drops` holds, and else closes the attempt and frees the nonce. -/
class EarlyRule where
  opens : Vec 6 Fq → (Fin 256 → ℤ) → Vec 6 (ZMod 16) → Vec 6 Fq → Vec 6 (Fin (2 ^ 16)) → Prop
  drops : Vec 6 (Fin (2 ^ 16)) → Prop
/-- The rule that tests all low bits and never drops. -/
@[reducible] def EarlyRule.allLowBits : EarlyRule := ⟨PassesForAllLowBits, fun _ => False⟩
/-- The rule of the specification: a top value above `65472` is malformed and `E₁` aborts, and else `Early` decides. -/
@[reducible] def EarlyRule.specified : EarlyRule :=
  ⟨fun t c w1 own hi => (∀ k, (hi k).val ≤ 65472) ∧ Early t c w1 own hi, fun hi => ∃ k, 65472 < (hi k).val⟩
/-- The one-time polynomial MAC on `η`: a finite field `F`, and an injective encoding of `η` as `blocks` elements of it. The
design takes the field with `2^256` elements and 24 blocks. -/
structure EtaMac where
  (F : Type) [field : Field F] [fin : Fintype F] (blocks : ℕ) (encode : Eta → Fin blocks → F) (inj : Injective encode)
attribute [instance] EtaMac.field EtaMac.fin
/-- The tag `β + Σ_j x_j Δ^j` under the key `(Δ, β)`, for the blocks `x_1, x_2, …` of `η`. -/
def EtaMac.tag (M : EtaMac) (κ : M.F × M.F) (η : Eta) : M.F := κ.2 + ∑ j, M.encode η j * κ.1 ^ (j.val + 1)
/-- The one-time MAC keys of an attempt for the values of one signer: `K` for `ξ`, `K'` for `ξ'` and `(Δ, β)` for `η`. All four
are fresh for each attempt, `Δ` included. So a failed tag ends the signer's session, which drops the nonces that it serves,
and the batch's free nonces stay in use. A form with one `Δ` for a batch, which ends the batch at the first failed tag, is
not the one modelled. -/
abbrev AttemptKey (M : EtaMac) := Tag × Tag × M.F × M.F
/-- The tags of an attempt on the values of one signer: on `ξ`, on `ξ'` and on `η`. -/
abbrev AttemptTags (M : EtaMac) := Tag × Tag × M.F
/-- The true tags `χ (ξ, 0) + K`, `χ (0, ξ') + K'` and the tag on `η`. -/
def attemptTags {M : EtaMac} (χ : Chi) (κ : AttemptKey M) (v : ModPair) (η : Eta) : AttemptTags M :=
  (applyChi χ (v.1, 0) + κ.1, applyChi χ (0, v.2) + κ.2.1, M.tag κ.2.2 η)
/-- Of a value that each signer has, the entry of a corrupt signer, if there is one. -/
def Corruption.entry {α : Type} (c : Corruption) (roles : Roles) (f : Signer → α) : Option α :=
  if c.At roles 1 then some (f 0) else if c.At roles 2 then some (f 1) else none
/-- MAC keys for the values of each signer, with `P*` in role `r`. The adversary names the keys that `P*` holds. `P*` does not
hold the keys under which it proves its own values, and these are uniform. -/
def macKeys {α : Type} (r : Role) (named uniform : Signer → α) : Signer → α :=
  fun i => if r = roleOf i then uniform i else named i

/-! ## What the adversary asks -/

variable (M : EtaMac)
/-- The message of step 1: `η_A` and its tag. -/
abbrev Msg1 := Eta × M.F
/-- The message of step 2: `η_B`, its tag and the top bits of `ψ'_B`. -/
abbrev Msg2 := Eta × M.F × Vec 6 (Fin (2 ^ 16))
/-- The message of step 3: `(ψ_A, ψ'_A)` and their tag. -/
abbrev Msg3 := ModPair × Tag
/-- The message of step 4 on a pass: the low bits of `ψ'_B`, `ψ_B`, their tag, and `u_B` and `m_B`, which no tag covers. -/
abbrev Msg4 := Vec 6 (Fin 128) × Vec 5 Fq × Tag × Vec 5 (ZMod 8) × Vec 5 ℤ
/-- The asks. Batches, nonces and attempts are counted from 0 in order of creation. Keys and tags are listed by the signer
whose values they cover. In each ask the game reads only the pieces and keys that `P*` holds, tags only if the dealer is
corrupt, and a message only if its sender is corrupt. -/
inductive Ask
  /-- A new batch in the given roles, with the MAC keys that `P*` shares, and the key tags of a corrupt dealer. -/
  | batch (roles : Roles) (keys : Signer → BatchKey) (tags : Signer → Fin 256 → Tag)
  /-- A new nonce in batch `b`, with the pieces of `P*`. -/
  | nonce (b : ℕ) (X : Piece → NoncePiece)
  /-- A new prepared attempt in batch `b` on nonce `n`, which must have the batch's roles (the batch may be older than the
  nonce). It holds the pieces and values `η`
  of `P*`, the one-time keys that it shares, and the tags of a corrupt dealer. Any number of attempts may be prepared on a
  nonce, and the rules of use decide which of them go on. -/
  | prepare (b n : ℕ) (P : Piece → AttemptPiece) (eta : Signer → Eta) (keys : Signer → AttemptKey M)
      (tags : Signer → AttemptTags M)
  /-- An honest `E₁` takes a message for attempt `a`. -/
  | step1 (a : ℕ) (msg : Bytes)
  /-- An honest `E₂` takes a message for attempt `a` and receives step 1. -/
  | step2 (a : ℕ) (msg : Bytes) (m : Msg1 M)
  /-- An honest `E₁` receives step 2. -/
  | step3 (a : ℕ) (m : Msg2 M)
  /-- An honest `E₂` receives step 3. -/
  | step4 (a : ℕ) (m : Msg3)
  /-- An honest `E₁` receives step 4, where `none` is a reject or a skip. -/
  | step5 (a : ℕ) (m : Option Msg4)
  /-- An honest `E₂` receives `E₁`'s close of attempt `a`. -/
  | close (a : ℕ)
  /-- An honest `E₂` receives step 3 of attempt `a` and sends the skip in place of the test. -/
  | skip (a : ℕ) (m : Msg3)
  /-- The session of party `p` ends. This stands for malformed bytes, a failed MAC on the link, a timeout, and a caller
  that leaves a session or starts a new one. For a corrupt party it changes only marks that no honest signer reads. -/
  | abandon (p : Party)
variable {M}
/-- The answers. A batch shows a corrupt signer its key tags, a nonce shows `g`, and a prepared attempt shows a corrupt signer
`ŵ₁` and its tags. A step shows what the honest signer sends, and `none` if it sends nothing. At step 3, `some none` is the
close that `E₁` sends. At step 4, `some none` is a reject. Step 5 shows `some (some σ)` for the signature that `E₁`
outputs, `some none` for a reject or a skip and for a check that fails after the tag has passed, and `none` if a guard,
a range or the tag fails, since the design's caller learns which check failed. A skip shows `some ()` if `E₂` sends it. `E₂` sends nothing on a close, and ending a session sends nothing. -/
abbrev Ask.Reply : Ask M → Type
  | .batch .. => Option (Fin 256 → Tag)
  | .nonce .. => Option (Vec 5 (ZMod 8))
  | .prepare .. => Option (Eta × AttemptTags M)
  | .step1 .. => Option (Msg1 M)
  | .step2 .. => Option (Msg2 M)
  | .step3 .. => Option (Option Msg3)
  | .step4 .. => Option (Option Msg4)
  | .step5 .. => Option (Option Sig)
  | .close .. => Unit
  | .skip .. => Option Unit
  | .abandon .. => Unit
/-- The signing requests: the asks of steps 1 and 2, whether or not an honest signer takes the message. -/
def Ask.isRequest : Ask M → Bool
  | .step1 .. | .step2 .. => true
  | _ => false
/-- A forger in two stages. Having seen `ρ` and `t`, it names the pieces of the key, listed by the party that lacks them, of
which the game reads the two that `P*` holds. Then it runs the network. -/
structure Forger (W : World) (M : EtaMac) where
  (σ : Type) (first : Key → W.Prog ((Party → ModPair) × σ))
  (rest : σ → Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Bytes × Sig))
/-- The forger makes at most `N` signing requests. An attempt takes one request if a signer is corrupt and two if both are
honest, so the requests whose message a signer takes number between the count of attempts that take a message and twice that count. `N` also counts requests
whose message no signer takes. A forger can foresee these from its view, and leave them out or replace them by `Ask.abandon`. -/
def Forger.Requests {W : World} (B : Forger W M) (N : ℕ) : Prop :=
  ∀ x, (B.rest x).Calls (Sum.elim (fun _ => false) Ask.isRequest) N
/-- The link between the signers: the receiver gets any message if the sender is corrupt, and else what the sender sent, if
it did. -/
def received {α : Type} (corrupt : Prop) (named : α) (sent : Option α) : Option α := if corrupt then some named else sent
/-- `w₁`, `c~` and `c` as a signer computed them. -/
abbrev Challenge := Vec 6 (ZMod 16) × Bytes × (Fin 256 → ℤ)
/-- A batch: its roles, and for each signer the MAC key for its values and the key tags that the dealer gave it. -/
structure BatchRec where (roles : Roles) (key : Signer → BatchKey) (keyTag : Signer → Fin 256 → Tag)
/-- A nonce: its roles, pieces and rounding, and for each signer the attempt that it is serving and whether it has marked
the nonce spent or dropped it. -/
structure NonceRec where
  (roles : Roles) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (live : Signer → Option ℕ) (spent : Signer → Bool)
/-- A prepared attempt: its batch, nonce, pieces, values `η`, `ŵ₁`, one-time keys and tags, the message and the challenge of
each signer, the top bits that `E₁` received, the messages that honest signers sent, and whether `E₁` sent its close. -/
structure AttemptRec (M : EtaMac) where
  (batch : BatchRec) (nonce : ℕ) (P : Piece → AttemptPiece) (eta : Signer → Eta) (maskedW1 : Eta)
  (key : Signer → AttemptKey M) (tag : Signer → AttemptTags M) (message : Signer → Option Bytes)
  (challenge : Signer → Option Challenge) (topHeard : Option (Vec 6 (Fin (2 ^ 16))))
  (sent1 : Option (Msg1 M)) (sent2 : Option (Msg2 M)) (sent3 : Option Msg3) (sent4 : Option (Option Msg4)) (closed : Bool)
/-- The state of a run. The log holds `(M', none)` once `M'` is signed, in the sense of the header, and `(M', some σ)`
once an attempt on `M'` opens whose true values pass the test and give `σ`. An attempt opens when an honest `E₂` runs the
test. If `P*` is `E₂`, corrupt or not, it opens already when `E₁` sends step 3, since `ψ_A` then shows the piece that `P*`
lacks. -/
structure State (M : EtaMac) where
  (batches : List BatchRec) (nonces : List NonceRec) (attempts : List (AttemptRec M)) (log : Log)
/-- Attempt `a` with its nonce. -/
def State.find (st : State M) (a : ℕ) : Option (AttemptRec M × NonceRec) :=
  st.attempts[a]?.bind fun t => (st.nonces[t.nonce]?).map (t, ·)
/-- Stores attempt `a` and its nonce, and adds entries to the log. -/
def State.put (st : State M) (a : ℕ) (t : AttemptRec M) (n : NonceRec) (more : Log) : State M :=
  ⟨st.batches, st.nonces.set t.nonce n, st.attempts.set a t, more ++ st.log⟩
/-- Signer `i` marks the nonce spent, or drops it: it serves no further attempt. -/
def NonceRec.spend (n : NonceRec) (i : Signer) : NonceRec := { n with spent := update n.spent i true }
/-- Signer `i` serves attempt `a` on the nonce, or no attempt. -/
def NonceRec.serve (n : NonceRec) (i : Signer) (a : Option ℕ) : NonceRec := { n with live := update n.live i a }
/-- Party `p` ends its session on the nonce: in each signer's role that it holds there, it drops the attempt that it serves,
which marks the nonce spent, and serves none. -/
def NonceRec.endBy (n : NonceRec) (p : Party) : NonceRec :=
  { n with spent := fun i => if n.roles (roleOf i) = p ∧ n.live i ≠ none then true else n.spent i
           live := fun i => if n.roles (roleOf i) = p then none else n.live i }
/-- Party `p` ends its session: on every nonce it drops the attempts that it serves as a signer. -/
def State.endSession (st : State M) (p : Party) : State M := { st with nonces := st.nonces.map (·.endBy p) }
/-- Signer `i` aborts, in a nonce's roles: if it is honest, its party ends its session, which drops the nonce of the
attempt that failed if the signer was serving it. -/
def State.abort (st : State M) (c : Corruption) (roles : Roles) (i : Signer) : State M :=
  if c.At roles (roleOf i) then st else st.endSession (roles (roleOf i))
/-- `(ψ_K, ψ'_K)` of an attempt at the challenge `c`, where `piece p` is the piece of the key that party `p` lacks. -/
def responseAt (A : Mat) (piece : Party → ModPair) (n : NonceRec) (t : AttemptRec M) (c : Fin 256 → ℤ) (K : Piece) :
    ModPair := responsePiece A n.g K (n.X K) (t.P K) c (keyPieceAt piece n.roles K)
/-- The tag that the verifier expects from signer `i` on `v`: `χ v + K + K' + Σ_k c_k K_k`. -/
def expectedTag (t : AttemptRec M) (c : Fin 256 → ℤ) (i : Signer) (v : ModPair) : Tag :=
  applyChi (t.batch.key i).1 v + (t.key i).1 + (t.key i).2.1 + combine c (t.batch.key i).2
/-- The tag that signer `i` sends: its two vector tags and `Σ_k c_k U_k`. -/
def proverTag (t : AttemptRec M) (c : Fin 256 → ℤ) (i : Signer) : Tag :=
  (t.tag i).1 + (t.tag i).2.1 + combine c (t.batch.keyTag i)
/-- The signature that `E₁` builds at step 5 from the sums `(ψ, ψ')`, the dither `u` and the mask `m` that it received for piece
`B`, and the dithers `d` and masks `own` of the other pieces. -/
def assemble (A : Mat) (t : Vec 6 Fq) (g : Vec 5 (ZMod 8)) (ch : Challenge) (sum : ModPair) (d : Piece → Vec 5 (ZMod 8))
    (own : Piece → AttemptPiece) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℤ) : Sig :=
  signature A t ch.2.1 ch.2.2 g (ch.1, sum.2, sum.1) (ditherSum (update d 1 u)) (maskOf (own 0) + m + maskOf (own 2))
/-- The top and low bits name a value below `q` in each entry: `128 hi + lo < q`. -/
def InRange (hi : Vec 6 (Fin (2 ^ 16))) (lo : Vec 6 (Fin 128)) : Prop := ∀ k, 128 * (hi k).val + (lo k).val < q
/-- Each entry of a mask lies in `[-171, 170]`, the range of `m`. -/
def MaskRange (m : Vec 5 ℤ) : Prop := ∀ i, -171 ≤ m i ∧ m i ≤ 170
/-- `8` divides each `ψ + g - U`, so that `z = (ψ + g - U)/8 - G - m` is exact. -/
def Exact8 (g : Vec 5 (ZMod 8)) (psi : Vec 5 Fq) (U : Vec 5 ℤ) : Prop := ∀ i, (8 : ℤ) ∣ (psi i).val + (g i).val - U i
/-- The high bits that the verifier reads from a signature: `UseHint(h, A z - c t₁ 2^d)`. -/
def hintsTo (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (σ : Sig) : Vec 6 (ZMod 16) :=
  fun k => useHint (σ.h k) ((A.app σ.z - scale c (scaleUp (high t))) k)
/-- The hint of `σ` leads back to the signer's `w₁`: `UseHint(h, A z - c t₁ 2^d) = w₁`. -/
def LeadsBack (A : Mat) (t : Vec 6 Fq) (ch : Challenge) (σ : Sig) : Prop := hintsTo A t ch.2.2 σ = ch.1
/-- The challenge has its 49 nonzero coefficients. SampleInBall gives fewer only if the 256 bytes of the hash's answer run
out. The implementation's sampler reads 256 bytes, a bound that Appendix C of FIPS 204 allows, and its verifier refuses such
a challenge. This test models that verifier, and is no line of its own in the specification's procedure for step 5. -/
def Whole (c : Fin 256 → ℤ) : Prop := #{k | c k ≠ 0} = 49
/-- A new batch. An honest dealer gives true key tags on the pieces `piece` of the key. -/
def newBatch (c : Corruption) (piece : Party → ModPair) (roles : Roles) (named uniform : Signer → BatchKey)
    (given : Signer → Fin 256 → Tag) : BatchRec :=
  let key := macKeys (c.role roles) named uniform
  ⟨roles, key, fun i => if c.At roles 0 then given i else keyTags (key i) (keyPieceAt piece roles (pieceOf i))⟩
/-- A new prepared attempt in batch `b` on nonce `n`, which has the index `k`. An honest dealer gives true tags. -/
def newAttempt (c : Corruption) (A : Mat) (b : BatchRec) (k : ℕ) (n : NonceRec) (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (maskedW1 : Eta) (named uniform : Signer → AttemptKey M) (given : Signer → AttemptTags M) :
    AttemptRec M :=
  let key := macKeys (c.role n.roles) named uniform
  let tag := fun i : Signer => if c.At n.roles 0 then given i else attemptTags (b.key i).1 (key i)
    (xi (n.X (pieceOf i)), xi' A n.g (pieceOf i) (n.X (pieceOf i)) (P (pieceOf i))) (eta i)
  ⟨b, k, P, eta, maskedW1, key, tag, fun _ => none, fun _ => none, none, none, none, none, none, false⟩
/-- The values `η` of an attempt: the adversary names those that `P*` holds, and the other one is uniform. -/
def etaValues (r : Role) (named : Signer → Eta) (uniform : Eta) : Signer → Eta :=
  fun i => if pieceOf i = lackedBy r then uniform else named i

/-! ## The game -/

section Game
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- The entry of the log for an attempt on `msg` that opens: its signature, if its true values pass the test. -/
def logEntry (n : NonceRec) (t : AttemptRec M) (msg : Bytes) : W.Prog Log := do
  let r ← settle W.hash a.2 s (lackedBy (c.role n.roles)) n.X t.P (← digest W.hash (.of a (image a.2 s)) msg)
  pure (r.2.elim [] fun σ => [(msg, some σ)])
/-- The ideal preprocessing and the honest parties. In each step `corrupt r` says that the party in role `r` is corrupt. -/
def parties : (x : W.Q ⊕ Ask M) → State M → W.Prog (Two W.R Ask.Reply x × State M)
  | .inl y, st => (·, st) <$> call y
  | .inr (.batch roles keys tags), st => do
    let b := newBatch c piece roles keys (← sample (unif (Signer → BatchKey))) tags
    pure (c.entry roles b.keyTag, { st with batches := st.batches ++ [b] })
  | .inr (.nonce b X), st =>
    match st.batches[b]? with
    | none => pure (none, st)
    | some b => do
      let X := update X (lackedBy (c.role b.roles)) (← sample (unif NoncePiece))
      pure (some (gOf X), { st with nonces := st.nonces ++ [⟨b.roles, X, gOf X, fun _ => none, fun _ => false⟩] })
  | .inr (.prepare b k P eta keys tags), st =>
    match st.batches[b]?, st.nonces[k]? with
    | some b, some n => if b.roles = n.roles then do
        let P := update P (lackedBy (c.role n.roles)) (← sample (unif AttemptPiece))
        let eta := etaValues (c.role n.roles) eta (← sample (unif Eta))
        let w1 := w1Of (x's a.2 n.X (fun K => maskImage a.2 (P K)) fun K => dither'Of (P K))
        let t := newAttempt c a.2 b k n P eta (w1 + eta 0 + eta 1) keys (← sample (unif (Signer → AttemptKey M))) tags
        pure ((c.entry n.roles t.tag).map (t.maskedW1, ·), { st with attempts := st.attempts ++ [t] })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .inr (.step1 j msg), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      if ¬ corrupt 1 ∧ t.message 0 = none ∧ n.spent 0 = false ∧ n.live 0 = none then
        let out : Msg1 M := (t.eta 0, (t.tag 0).2.2)
        pure (some out, st.put j { t with message := update t.message 0 (some msg), sent1 := some out }
          (n.serve 0 (some j)) (if corrupt 2 then [(msg, none)] else []))
      else pure (none, st)
  | .inr (.step2 j msg named), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      let sameMessage := corrupt 1 ∨ t.message 0 = some msg
      let used := { t with message := update t.message 1 (some msg) }
      let failed := (st.put j used (n.spend 1) (if sameMessage then [(msg, none)] else [])).abort c n.roles 1
      if ¬ corrupt 2 ∧ t.message 1 = none ∧ n.spent 1 = false then
        match received (corrupt 1) named t.sent1 with
        | none => pure (none, failed)
        | some m => if sameMessage ∧ m.2 = M.tag (t.key 0).2.2 m.1 then do
            let w1 := t.maskedW1 - m.1 - t.eta 1
            let ch ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w1
            let out : Msg2 M := (t.eta 1, (t.tag 1).2.2, topBits (responseAt a.2 piece n t ch.2 1).2)
            pure (some out, st.put j { used with challenge := update t.challenge 1 (some (w1, ch)), sent2 := some out }
              (n.serve 1 (some j)) [(msg, none)])
          else pure (none, failed)
      else pure (none, st.abort c n.roles 1)
  | .inr (.step3 j named), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      match received (corrupt 2) named t.sent2, t.message 0 with
      | some m, some msg => if ¬ corrupt 1 ∧ n.live 0 = some j ∧ n.spent 0 = false then
          if m.2.1 = M.tag (t.key 1).2.2 m.1 then do
            let w1 := t.maskedW1 - t.eta 0 - m.1
            let ch ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w1
            let v := responseAt a.2 piece n t ch.2
            if EarlyRule.opens (image a.2 s) ch.2 w1 ((v 0).2 + (v 2).2) m.2.2 then do
              let more ← logEntry W c a s n t msg
              let out : Msg3 := (v 0, proverTag t ch.2 0)
              pure (some (some out), st.put j
                { t with challenge := update t.challenge 0 (some (w1, ch)), topHeard := some m.2.2, sent3 := some out }
                (n.spend 0) (if c.role n.roles = 2 then more else []))
            else if EarlyRule.drops m.2.2 then pure (none, st.abort c n.roles 0)
            else pure (some none, st.put j { t with closed := true } (n.serve 0 none) [])
          else pure (none, st.abort c n.roles 0)
        else pure (none, st.abort c n.roles 0)
      | _, _ => pure (none, st.abort c n.roles 0)
  | .inr (.step4 j named), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      match received (corrupt 1) named t.sent3, t.message 1, t.challenge 1 with
      | some m, some msg, some ch => if ¬ corrupt 2 ∧ n.live 1 = some j ∧ n.spent 1 = false then
          let reply (out : Option Msg4) (more : Log) :=
            (some out, st.put j { t with sent4 := some out } ((n.spend 1).serve 1 none) more)
          if m.2 = expectedTag t ch.2.2 0 m.1 then do
            let v := responseAt a.2 piece n t ch.2.2
            let sum := m.1 + v 1 + v 2
            let more ← logEntry W c a s n t msg
            if Passes (image a.2 s) ch.2.2 (ch.1, sum.2, sum.1) then
              pure (reply (some (lowBits7 (v 1).2, (v 1).1, proverTag t ch.2.2 1, dither (n.X 1), maskOf (t.P 1))) more)
            else pure (reply none more)
          else pure (none, st.abort c n.roles 1)
        else pure (none, st.abort c n.roles 1)
      | _, _, _ => pure (none, st.abort c n.roles 1)
  | .inr (.step5 j named), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      match received (corrupt 2) named t.sent4, t.message 0, t.challenge 0, t.topHeard with
      | some m, some msg, some ch, some hi =>
        if ¬ corrupt 1 ∧ n.live 0 = some j ∧ n.spent 0 = true then
          match m with
          | none => pure (some none, st.put j t (n.serve 0 none) [])
          | some (lo, psi, tag, u, mask) =>
            let v := responseAt a.2 piece n t ch.2.2
            let sum := v 0 + (psi, joinBits hi lo) + v 2
            if InRange hi lo ∧ MaskRange mask ∧ tag = expectedTag t ch.2.2 1 (psi, joinBits hi lo) then
              if Passes (image a.2 s) ch.2.2 (ch.1, sum.2, sum.1) ∧
                  Exact8 n.g sum.1 (ditherSum (update (fun K => dither (n.X K)) 1 u)) then do
                let σ := assemble a.2 (image a.2 s) n.g ch sum (fun K => dither (n.X K)) t.P u mask
                if LeadsBack a.2 (image a.2 s) ch σ ∧ Whole ch.2.2 ∧
                    (← accepts W.hash 55 (.of a (image a.2 s)) msg σ) then
                  pure (some (some σ), st.put j t (n.serve 0 none) [])
                else pure (some none, st.abort c n.roles 0)
              else pure (some none, st.abort c n.roles 0)
            else pure (none, st.abort c n.roles 0)
        else pure (none, st.abort c n.roles 0)
      | _, _, _, _ => pure (none, st.abort c n.roles 0)
  | .inr (.close j), st =>
    match st.find j with
    | none => pure ((), st)
    | some (t, n) =>
      if ¬ c.At n.roles 2 ∧ (c.At n.roles 1 ∨ t.closed = true) ∧ n.live 1 = some j ∧ n.spent 1 = false then
        pure ((), st.put j t (n.serve 1 none) [])
      else pure ((), st.abort c n.roles 1)
  | .inr (.skip j named), st =>
    match st.find j with
    | none => pure (none, st)
    | some (t, n) =>
      let corrupt := c.At n.roles
      match received (corrupt 1) named t.sent3 with
      | some _ => if ¬ corrupt 2 ∧ n.live 1 = some j ∧ n.spent 1 = false then
          pure (some (), st.put j { t with sent4 := some none } ((n.spend 1).serve 1 none) [])
        else pure (none, st.abort c n.roles 1)
      | none => pure (none, st.abort c n.roles 1)
  | .inr (.abandon p), st => pure ((), st.endSession p)
end Game
/-- The game. Key generation draws a stock key and shows `ρ` and `t`. The piece that `P*` lacks is the key less the two that
the adversary names. The forger must output a signature that the stock verifier accepts. In the ordinary game
it wins if its message is not signed, in the sense of the header, that is, not in the log. In the
strong game it wins if no attempt opened on that message whose true values gave that signature. -/
def game [EarlyRule] (W : World) (M : EtaMac) (strong : Bool) (c : Corruption) (B : Forger W M) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let (named, x) ← B.first (a, image a.2 s)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let ((m, σ), st) ← (B.rest x).serve (parties W c a s piece) ⟨[], [], [], []⟩
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
    if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)

/-! ## The reduction to the online game -/

section Reduction
variable (W : World)
/-- A program of the online forger: it calls the oracles or asks the online game. -/
abbrev Online := Prog (W.Q ⊕ Nunatak.Ask) (Two W.R Nunatak.Ask.Reply)
/-- A program of the world, run by the online forger. -/
def lift {α : Type} (p : W.Prog α) : Online W α := p.via fun y => call (R := Two W.R Nunatak.Ask.Reply) (Sum.inl y)
/-- One ask to the online game. -/
def askOnline (x : Nunatak.Ask) : Online W x.Reply := call (R := Two W.R Nunatak.Ask.Reply) (Sum.inr x)
/-- The state of the simulator: the parties' state, in which no value of the piece that `P*` lacks is read; for each attempt
that it has started in the online game, its index there with `w₁` and `ψ'`, and what opening it showed; and the count of
attempts started there. -/
structure SimState (M : EtaMac) where
  (st : State M) (started : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq)) (opening : ℕ → Option (Vec 5 Fq × Option Rel))
  (count : ℕ)
/-- The values of the three pieces, where that of `J` is the sum less the two known ones. -/
def complete (J : Piece) (known : Piece → ModPair) (sum : ModPair) : Piece → ModPair :=
  update known J (sum - ∑ K ∈ univ.erase J, known K)
variable [EarlyRule] (c : Corruption) (a : Rho × Mat) (tv : Vec 6 Fq) (named : Party → ModPair)
/-- The tag that an honest signer `i` sends on `v`. If `P*` deals, the simulator holds the tags that the signer got. Else the
dealer is honest, so the tag is the one that the verifier expects, and the simulator holds all MAC keys. -/
def simulatedTag (n : NonceRec) (t : AttemptRec M) (ch : Fin 256 → ℤ) (i : Signer) (v : ModPair) : Tag :=
  if c.role n.roles = 0 then proverTag t ch i else expectedTag t ch i v
/-- The simulator: the preprocessing and the honest parties, played with no key from the answers of the online game. An
attempt starts there when its last honest signer takes its message and accepts what it received. It opens there when it
opens in the protocol: at step 3 if `P*` is `E₂`, and else at step 4. `ŵ₁` is uniform. If a corrupt signer
has seen it, the other signer's `η` is fixed once `w₁` is known. A false `η`, `ψ` or `ψ'` from a corrupt signer is refused
at the check of its tag, whatever the tag. The untagged `u_B` and `m_B` meet the checks of step 5 alone. -/
def simulator : (x : W.Q ⊕ Ask M) → SimState M → Online W (Two W.R Ask.Reply x × SimState M)
  | .inl y, z => (·, z) <$> call (R := Two W.R Nunatak.Ask.Reply) (Sum.inl y)
  | .inr (.batch roles keys tags), z => do
    let b := newBatch c named roles keys (← sample (unif (Signer → BatchKey))) tags
    pure (c.entry roles b.keyTag, { z with st := { z.st with batches := z.st.batches ++ [b] } })
  | .inr (.nonce b X), z =>
    match z.st.batches[b]? with
    | none => pure (none, z)
    | some b => do
      let g ← askOnline W (.nonce (lackedBy (c.role b.roles)) X)
      pure (some g, { z with st :=
        { z.st with nonces := z.st.nonces ++ [⟨b.roles, X, g, fun _ => none, fun _ => false⟩] } })
  | .inr (.prepare b k P eta keys tags), z =>
    match z.st.batches[b]?, z.st.nonces[k]? with
    | some b, some n => if b.roles = n.roles then do
        let eta := etaValues (c.role n.roles) eta (← sample (unif Eta))
        let t := newAttempt c a.2 b k n P eta (← sample (unif Eta)) keys (← sample (unif (Signer → AttemptKey M))) tags
        pure ((c.entry n.roles t.tag).map (t.maskedW1, ·), { z with st := { z.st with attempts := z.st.attempts ++ [t] } })
      else pure (none, z)
    | _, _ => pure (none, z)
  | .inr (.step1 j msg), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      if ¬ corrupt 1 ∧ t.message 0 = none ∧ n.spent 0 = false ∧ n.live 0 = none then
        let keep (out : Msg1 M) := z.st.put j { t with message := update t.message 0 (some msg), sent1 := some out }
          (n.serve 0 (some j)) []
        if corrupt 2 then do
          match ← askOnline W (.attempt t.nonce t.P msg) with
          | none => pure (none, z)
          | some (w1, psi') =>
            let eta := t.maskedW1 - w1 - t.eta 1
            let out : Msg1 M := (eta, M.tag (t.key 0).2.2 eta)
            pure (some out, ⟨keep out, update z.started j (some (z.count, w1, psi')), z.opening, z.count + 1⟩)
        else pure (some (t.eta 0, (t.tag 0).2.2), { z with st := keep (t.eta 0, (t.tag 0).2.2) })
      else pure (none, z)
  | .inr (.step2 j msg claimed), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      let sameMessage := corrupt 1 ∨ t.message 0 = some msg
      let used := { t with message := update t.message 1 (some msg) }
      let failed := { z with st := (z.st.put j used (n.spend 1) []).abort c n.roles 1 }
      if ¬ corrupt 2 ∧ t.message 1 = none ∧ n.spent 1 = false then
        match received (corrupt 1) claimed t.sent1 with
        | none => pure (none, failed)
        | some m => if sameMessage ∧ m.2 = M.tag (t.key 0).2.2 m.1 ∧ m.1 = t.eta 0 then do
            match ← askOnline W (.attempt t.nonce t.P msg) with
            | none => pure (none, z)
            | some (w1, psi') =>
              let ch ← lift W (do challengeOf W.hash (← digest W.hash (.of a tv) msg) w1)
              let v := complete (lackedBy (c.role n.roles)) (responseAt a.2 named n t ch.2) (0, psi')
              let eta := if corrupt 1 then t.maskedW1 - w1 - t.eta 0 else t.eta 1
              let out : Msg2 M := (eta, if corrupt 1 then M.tag (t.key 1).2.2 eta else (t.tag 1).2.2, topBits (v 1).2)
              pure (some out, ⟨z.st.put j { used with challenge := update t.challenge 1 (some (w1, ch)), sent2 := some out }
                (n.serve 1 (some j)) [], update z.started j (some (z.count, w1, psi')), z.opening, z.count + 1⟩)
          else pure (none, failed)
      else pure (none, { z with st := z.st.abort c n.roles 1 })
  | .inr (.step3 j claimed), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      let J := lackedBy (c.role n.roles)
      let failed := { z with st := z.st.abort c n.roles 0 }
      match received (corrupt 2) claimed t.sent2, t.message 0, z.started j with
      | some m, some msg, some (k, w1, psi') => if ¬ corrupt 1 ∧ n.live 0 = some j ∧ n.spent 0 = false then
          if m.2.1 = M.tag (t.key 1).2.2 m.1 ∧ m.1 = t.eta 1 then do
            let ch ← lift W (do challengeOf W.hash (← digest W.hash (.of a tv) msg) w1)
            let v := complete J (responseAt a.2 named n t ch.2) (0, psi')
            if EarlyRule.opens tv ch.2 w1 ((v 0).2 + (v 2).2) m.2.2 then
              let send (v0 : ModPair) (o : Option (Vec 5 Fq × Option Rel)) :=
                let out : Msg3 := (v0, simulatedTag c n t ch.2 0 v0)
                (some (some out), { z with
                  st := z.st.put j
                    { t with challenge := update t.challenge 0 (some (w1, ch)), topHeard := some m.2.2, sent3 := some out }
                    (n.spend 0) []
                  opening := update z.opening j o })
              if c.role n.roles ≠ 2 then pure (send (v 0) none) else do
                match ← askOnline W (.reveal k) with
                | none => pure (none, z)
                | some o => pure (send (complete J (responseAt a.2 named n t ch.2) (o.1, psi') 0) (some o))
            else if EarlyRule.drops m.2.2 then pure (none, failed)
            else pure (some none, { z with st := z.st.put j { t with closed := true } (n.serve 0 none) [] })
          else pure (none, failed)
        else pure (none, failed)
      | _, _, _ => pure (none, failed)
  | .inr (.step4 j claimed), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      let J := lackedBy (c.role n.roles)
      let failed := { z with st := z.st.abort c n.roles 1 }
      match received (corrupt 1) claimed t.sent3, t.challenge 1, z.started j with
      | some m, some ch, some (k, _, psi') => if ¬ corrupt 2 ∧ n.live 1 = some j ∧ n.spent 1 = false then
          let reply (out : Option Msg4) (o : Option (Vec 5 Fq × Option Rel)) :=
            (some out, { z with
              st := z.st.put j { t with sent4 := some out } ((n.spend 1).serve 1 none) []
              opening := update z.opening j o })
          if m.2 = expectedTag t ch.2.2 0 m.1 ∧ (corrupt 1 → m.1 = responseAt a.2 named n t ch.2.2 0) then do
            let o ← (if c.role n.roles ≠ 2 then askOnline W (.reveal k) else pure (z.opening j))
            match o with
            | some (psi, some (u, p)) =>
              let v := complete J (responseAt a.2 named n t ch.2.2) (psi, psi')
              pure (reply (some (lowBits7 (v 1).2, (v 1).1, simulatedTag c n t ch.2.2 1 (v 1),
                update (fun K => dither (n.X K)) J u 1, maskOf (update t.P J p 1))) o)
            | _ => pure (reply none o)
          else pure (none, failed)
        else pure (none, failed)
      | _, _, _ => pure (none, failed)
  | .inr (.step5 j claimed), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      let J := lackedBy (c.role n.roles)
      let failed := { z with st := z.st.abort c n.roles 0 }
      match received (corrupt 2) claimed t.sent4, t.message 0, t.challenge 0, t.topHeard, z.started j with
      | some m, some msg, some ch, some hi, some (_, _, psi') =>
        if ¬ corrupt 1 ∧ n.live 0 = some j ∧ n.spent 0 = true then
          match m with
          | none => pure (some none, { z with st := z.st.put j t (n.serve 0 none) [] })
          | some (lo, psiB, tag, uB, mB) =>
            if InRange hi lo ∧ MaskRange mB ∧ tag = expectedTag t ch.2.2 1 (psiB, joinBits hi lo) ∧
                (corrupt 2 → (psiB, joinBits hi lo) = responseAt a.2 named n t ch.2.2 1) then
              match z.opening j with
              | some (psi, some (u, p)) =>
                let d := update (fun K => dither (n.X K)) J u
                if Exact8 n.g psi (ditherSum (update d 1 uB)) then do
                  let σ := assemble a.2 tv n.g ch (psi, psi') d (update t.P J p) uB mB
                  if LeadsBack a.2 tv ch σ ∧ Whole ch.2.2 ∧ (← lift W (accepts W.hash 55 (.of a tv) msg σ)) then
                    pure (some (some σ), { z with st := z.st.put j t (n.serve 0 none) [] })
                  else pure (some none, failed)
                else pure (some none, failed)
              | _ => pure (some none, failed)
            else pure (none, failed)
        else pure (none, failed)
      | _, _, _, _, _ => pure (none, failed)
  | .inr (.close j), z =>
    match z.st.find j with
    | none => pure ((), z)
    | some (t, n) =>
      if ¬ c.At n.roles 2 ∧ (c.At n.roles 1 ∨ t.closed = true) ∧ n.live 1 = some j ∧ n.spent 1 = false then
        pure ((), { z with st := z.st.put j t (n.serve 1 none) [] })
      else pure ((), { z with st := z.st.abort c n.roles 1 })
  | .inr (.skip j claimed), z =>
    match z.st.find j with
    | none => pure (none, z)
    | some (t, n) =>
      let corrupt := c.At n.roles
      match received (corrupt 1) claimed t.sent3 with
      | some _ => if ¬ corrupt 2 ∧ n.live 1 = some j ∧ n.spent 1 = false then
          pure (some (), { z with st := z.st.put j { t with sent4 := some none } ((n.spend 1).serve 1 none) [] })
        else pure (none, { z with st := z.st.abort c n.roles 1 })
      | none => pure (none, { z with st := z.st.abort c n.roles 1 })
  | .inr (.abandon p), z => pure ((), { z with st := z.st.endSession p })
end Reduction
/-- The forger of the online game. It runs the forger of the protocol once, plays the preprocessing and the honest parties
by `simulator`, and passes the forgery on. -/
def toOnline [EarlyRule] (W : World) (c : Corruption) (B : Forger W M) : Nunatak.Forger W := fun pk => do
  let (named, x) ← lift W (B.first pk)
  Prod.fst <$> (B.rest x).serve (simulator W c pk.1 pk.2 named) ⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩

/-! ## The claims

The composed bounds repeat the terms of the online game (`Statement.Online` and `Statement.Strong`) for the forger
`toOnline`. An advantage of decision MLWE carries a sign (`Common.Hardness`), so a term `- Adv` may be read as `+ |Adv|`.
`fine A` bounds how far `A y` is from uniform, on the sets that one stock pass tells apart, for the stock signer's nonce (`Common.Regularity`), `𝔼 rho` is the mean over a
uniform seed, and `2^-299` pays for the loops that the simulation of an attempt caps. `W.euf65 true L` and `W.suf65 true L` are
the ordinary and the strong unforgeability games of the stock signer, with all of `t` given and at most `L` passes a call.

`N` counts signing requests, and not attempts: an attempt takes one request if a signer is corrupt and two if both are
honest. Each term with the factor `N` is charged for each request, so up to twice for an attempt, and once more for each request whose message no signer takes. The sum of MLWE terms runs
over `N` indices of attempts, and a term whose index no run reaches reads no sample and is zero.

All claims are for the schedule of five steps, and take the link between two honest signers as ideal. A MAC in its place
adds the chance of forging that MAC. What the terms assume of ExpandA, the value of `L` to quote, the game with `t₁` alone and
the cost of the reductions are as in `Statement.Online`. Each claim holds for every rule at step 3, which the simulator runs
as `E₁` does. -/

/-- The chance that a false value passes under a tag, for one signing request: `q^-9` for a vector tag, and the count of
blocks over the size of the field for a tag on `η`. The simulator refuses every false value under a tag, so the view of a
corrupt signer stays independent of the other signer's `χ` and `Δ`, and a union bound over requests serves. -/
def EtaMac.forgery (M : EtaMac) : ℝ := 1 / q ^ 9 + M.blocks / Fintype.card M.F
/-- **The protocol reduces to the online game.** A forger of the protocol that makes `N` signing requests gives a forger of
the online game, in the ordinary and in the strong form, whichever party is corrupt, or if none is. The loss is the chance
that an honest signer accepts a false `η`, `ψ` or `ψ'` under a tag. The link between two honest signers is ideal. -/
def Reduces : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (strong : Bool) (c : Corruption) (N : ℕ)
    (B : Forger (.plain H expandA) M), B.Requests N →
  let W : World := .plain H expandA
  W.Pr (game W M strong c B) ≤ W.Pr (Nunatak.game W strong (toOnline W c B)) + N * M.forgery
/-- The online forger starts at most one attempt for each signing request. -/
def AttemptsBounded : Prop := ∀ [EarlyRule] (W : World) (M : EtaMac) (c : Corruption) (N : ℕ) (B : Forger W M), B.Requests N →
  Starts W (toOnline W c B) N
/-- **Unforgeability of the protocol, ordinary game.** For every function in place of the hash and of ExpandA, a forger of
the protocol in five steps, with an ideal link between two honest signers, gives a forger of the stock signer. The loss is
three terms of decision MLWE at the masks' distribution for each attempt, and for each of the `N` signing requests the
statistical terms of the online game and the chance of a false value. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (c : Corruption) (N L : ℕ)
    (B : Forger (.plain H expandA) M), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c B
  W.Pr (game W M false c B) ≤ W.euf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B' τ) - W.mlwe maskKey (detachTest W true B' τ) +
      W.mlwe maskKey (maskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery
/-- **Unforgeability of the protocol, strong game.** The same against the strong stock game, with the fourth MLWE term and
the two further statistical terms of the strong online game. A signature counts as given when its attempt opens. If `P*` is
`E₂`, this is at step 3, before anyone can compute the signature, since the online game shows the masks together with `ψ`. The
same holds with no corrupt party, in the batches where the fixed party `P*` is `E₂`. In other batches this is at step 4, also if the release never reaches `E₁`.
So in each batch the claim says
nothing of a forgery equal to the signature of an attempt that opened, passed on its true values and was never finished. -/
def StrongUnforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (c : Corruption) (N L : ℕ)
    (B : Forger (.plain H expandA) M), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c B
  W.Pr (game W M true c B) ≤ W.suf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B' τ) - W.mlwe maskKey (strongDetachTest W true B' τ) +
      W.mlwe maskKey (nearTest W N B' τ) + W.mlwe maskKey (strongMaskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * L / 2 ^ 25600 +
    N * M.forgery
end Nunatak.Protocol
