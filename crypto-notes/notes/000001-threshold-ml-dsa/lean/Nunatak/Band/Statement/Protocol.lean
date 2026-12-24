import Nunatak.Band.Statement.Online
/-! # The signing protocol with the dealer online

This file holds the protocol that three parties run after an ideal preprocessing, and its reduction to the online game. *The design* is the protocol of
ideas/test-opened/nunatak-unsent-bits.md, with the details given below.

**Parties and pieces** are those of `Nunatak.Statement.Protocol`. Each attempt has its own roles, a dealer and two
signers `E₁` and `E₂`, and a new nonce. `E₁` sends the part of piece `A` and `E₂` that of piece `B`, and the dealer holds both pieces.
The preprocessing shows the signers `ŵ₁ = w₁ + η_A + η_B`. Pieces `A` and `B` also hold strings `ω_A` and `ω_B` of 48 bytes. The dealer
gives each signer a one-time tag on its `(η, ω)`, under a key that the dealer shares with the other signer.

**On a message**, the formatted string `M'` of FIPS 204:

1. Each signer takes the message, marks the attempt used, and sends the other its `(η, ω)` with the tag.
2. Each checks the tag, computes `w₁`, `c~`, `c` and the offsets `𝖦(id, ω_A, ω_B)`, and sends the coarse cells of its part. `E₁` sends
   `c~` to the dealer, with the `ω_B` that it received.
3. Each computes the band from the cells that it holds and received, and ends the attempt if the band passes the cap. Else
   it sends its fine cells on the band, *sealed* under a key that it derives from the coarse cells that it received. `E₁`
   sends the band to the dealer, again with `c~` and `ω_B`, since the dealer keeps no state. The dealer gives each signer a key for the other's sealed message, which it derives from
   this signer's true coarse cells. So the key fits only if this signer sent true cells at step 2. The dealer also *vouches*
   to each signer for the other's true coarse cells.
4. Each checks the coarse cells that it received against the dealer's word, opens the fine cells and runs the test. On a
   pass `E₂` sends the low bits of its part of `ψ`, sealed under a key that it derives from the band and the fine cells that it
   received. The dealer gives `E₁` a key for this message, which it derives from the band and the true fine cells of `E₁`, and
   vouches for the true fine cells and low bits of `E₂`.
5. If its own test passed, `E₁` opens the low bits, checks them and the fine cells against the dealer's word, and outputs
   the signature.

An attempt takes one message, once, and a signer that meets a failed check stops the attempt. Each key, salt and MAC of the
design also reads the attempt's name and `c~`. A corrupt `E₁` names `c~` to the dealer, so without this it could send cells that
are true at another challenge, get keys and words that fit, and open the low bits of a rejected attempt.

**The adversary** corrupts at most one party, before key generation, and runs the network: it decides which step an
honest signer takes next. A corrupt signer sends any values, and may send the dealer requests (below). A corrupt dealer gives any tags. The game
names one party
`P*`. If no party is corrupt, `P*` is any fixed party that follows the protocol. A message is signed once every honest signer
of some attempt has taken it.

**What is ideal.** The preprocessing, key generation and the draw of tag keys are ideal, and `𝖦` (no kin to the constant
`G = 2γ₂`) is a random oracle apart from
`H`. No claim here ties a protocol to the ideal preprocessing. The symmetric primitives are ideal too, and their terms are
outside the claim.
* *Links* are encrypted and authentic and cover the message. The adversary reads what goes to a corrupt party. Of the rest
  it learns that it was sent, the count of the band's members on `ψ` and on `ψ'`, and the verdicts.
* *Seals.* A sealed message opens only under the key of its point, which its sender derives from the values that it
  received. An honest dealer gives keys only at points that it derives from true values, at any `c~` that a request names
  (below). So a sealed message opens to a corrupt signer exactly if the values that it sent were true, whatever it asked
  the dealer and whenever it asked. Here and below, true means true at the honest signer's own challenge, since the keys
  read `c~`. A seal also *commits to its key*: a key other than the sender's fails to open it, even
  for a party that knows the sender's key and the sealed cells. A corrupt dealer is such a party, and it picks the key that
  the other signer gets. If a false key could open the seal to other cells, both signers could pass the test on false
  cells, and `E₁` would output the response of a rejected attempt. Authenticated encryption alone does not give this
  property.
* *The dealer's word* (a salted MAC in the design) binds, and hides what it covers while its salt is hidden (below). So with an honest dealer a check passes
  exactly on true values. Since seals commit to their keys, a corrupt dealer can only make a check fail between two honest
  signers, which the adversary gets by not delivering the step.

**Requests to the dealer.** The design's dealer keeps no state and answers requests any number of times, from true values.
The dealer here *tests roles*: the game fixes the roles of each attempt, only the attempt's dealer answers, and it answers
only the party in the role of the signer that the request names. A dealer that
tests no roles gives the key away, since a corrupt `E₁` can then ask an honest signer to answer as the dealer. A request
(`DealerRequest`) names the signer that sends it, an attempt, the string `ω` of the other signer, a `c~` and a band. The dealer
answers only a corrupt signer, since its answers to an honest signer are encrypted to that signer. It also *tests `ω`*: it
refuses a request unless its `ω` is the attempt's own. The other signer shows this string when it takes its message, which
*settles* the attempt, so an earlier request passes only on a guess of 48 bytes. The dealer makes this test before it gives any
of its values. Both tests are premises of every claim below. A corrupt signer may ask at any time and at
any `c~`, and under a fixed `H` it may know the `c~` of a later step in advance.

The dealer computes the challenge `c` of `c~` and the true parts of pieces `A` and `B` at `c`, which read the key and the nonce piece
that `P*` lacks. It gives the key and the word of step 3 at the point `(attempt, c~)`, and to `E₁` the key and the word of step 4
at that point and the band. In the design these are values of a PRF under the seed of the other signer's piece, at inputs
that hold true cells, and MAC values under salts from that PRF. Here each of the four is an ideal function of its point and
of the true parts: a uniform value, drawn when it is first asked for and kept, so that a repeated request gets the same
answer. The offsets of an attempt are fixed with its point of `𝖦`, so adding them would change no equality between points. A
key opens only the seal of its own point, by the rule on seals. These four values are independent and uniform, and no step
of the game reads them.

**Words and salts.** In the design a signer shows its salt at the attempt's own point: each signer at step 2, and `E₂` a second
one inside the seal of step 4. From then on the word must equal the MAC of the cells under that salt, so such a word binds
its cells from the time that it is given. The game has no salts, and gives more in their place. Wherever a salt can be shown
to a corrupt signer, the answer *opens* what the word covers (`Opened`). The forger can then draw the salt and compute the word itself, for any
function in place of the MAC.
* In a settled attempt, the own `c~` is that of the message and the true `w₁`. There the word of step 3 opens the true coarse cells
  of the other signer. The word of step 4 opens the true fine cells and low bits of `E₂`, if the true values pass the test and
  the request names the true band.
* Before the attempt is settled, any `c~` may become its own. So the answer opens the whole part of the other signer at the
  challenge of `c~`, and two such answers show `(c - c') s` for the hidden piece `s` of the key. Only the test of `ω`
  guards this, at `2^-384` a request.
* At all other points nothing opens. An honest signer shows a corrupt one a salt at such a point only after a false `(η, ω)` has passed its
  tag or a hidden `ω` was met (`Opens` in `Statement.Runs`). A word whose salt stays hidden is a uniform value, as a MAC under a
  hidden uniform salt is if it is a PRF. That term is outside the claims.

No claim writes the forger that turns the design's salted words into these openings. That forger makes one more query to `𝖦` for
each answer before an attempt is settled, since the whole part comes with no offsets. It also asks `𝖦` once an attempt for the offsets. A bound for the design
uses `Opens` and then `Reduces`, so it pays the
loss of this layer twice, where each claim below charges it once. The second payment leaves the figure `2^-131` of
`Statement.Total` as it is.

**Where the model gives the adversary more than the design does.** It names all that `P*` holds, corrupt or not: its pieces of
the key (after it has seen `ρ` and `t`), of nonces and of dithers, its `η` and `ω`, and the tag keys that it shares. It sees `g` in
every role, and both verdicts. Roles are chosen for each attempt. A corrupt `E₂` may send requests, with `ω_A`, where in the
design only `E₁` asks, and `E₂` gets its part of the answer to an honest `E₁`. `E₂` answers step 4 for each attempt whose step is
delivered, where the design answers the first that passes among parallel attempts.

**Limits of the design.** Two parties approve a message, but all three act for each signature, so one silent party stops
signing. The marks on attempts are perfect state here. A signer that is restored from a copy can answer two challenges on
one nonce, and this gives away the key. Signatures are stock signatures, but code/calc/variants/unsent_bits_costs.py computes their distance from a single
signer's as about 0.74, so they can be told apart.

**What is not covered:** a dealer that tests no roles or no `ω`, that a dealer with no state can keep the roles of an attempt,
more than one key, corruption after key generation, quantum queries to `𝖦`, and the variants with
opened seeds, explicit masks or an offline dealer. The strong game counts a signature as given before it opens, so a forgery
equal to the signature of an attempt that passed and was never finished is not covered either (`Unforgeable`). That honest
parties sign is the subject of `Statement.Completes`, `Statement.Rate` and `Statement.Runs`. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open scoped BigOperators

/-- A string `ω` of 48 bytes. -/
abbrev Omega := Fin 48 → Fin 256
/-- The one-time polynomial MAC on `(η, ω)`: a finite field, and an injective encoding as `blocks` elements of it. The design
takes the field with `2^256` elements and 26 blocks. -/
structure Mac where
  (F : Type) [field : Field F] [fin : Fintype F] (blocks : ℕ) (encode : Eta × Omega → Fin blocks → F)
  (inj : Injective encode)
attribute [instance] Mac.field Mac.fin
/-- The tag `β + Σ_j x_j Δ^j` under the key `(Δ, β)`, which is fresh for each attempt and signer. -/
def Mac.tag (M : Mac) (κ : M.F × M.F) (v : Eta × Omega) : M.F := κ.2 + ∑ j, M.encode v j * κ.1 ^ (j.val + 1)
/-- An input of `𝖦`: the number of an attempt, `ω_A` and `ω_B`. -/
abbrev Point := ℕ × (Signer → Omega)
/-- The values of `𝖦` drawn so far. -/
abbrev Table := Point → Option Offsets
/-- `𝖦` at a point: the value in the table, or a fresh uniform one. -/
def lookup {Q : Type} {R : Q → Type} (T : Table) (x : Point) : Prog Q R (Offsets × Table) :=
  match T x with
  | some ζ => pure (ζ, T)
  | none => (fun ζ => (ζ, update T x (some ζ))) <$> sample (unif Offsets)

/-- A request to the dealer from `signer`, for an attempt. It names the string `ω` of the other signer, a `c~`, and a band for the
answers of step 4. -/
structure DealerRequest where (signer : Signer) (attempt : ℕ) (omega : Omega) (ct : Bytes) (band : Places)
/-- What the words of an answer open: nothing, the coarse cells of the other signer with or without its fine cells and low
bits, or its whole part. -/
inductive Opened
  | nothing
  | cells (top : Top) (rest : Option (Fine × Low))
  | whole (v : ModPair)

variable (M : Mac)
/-- The message of step 1: `(η, ω)` and its tag. -/
abbrev Opening := (Eta × Omega) × M.F
/-- The asks. Attempts are counted from 0 in order of creation. Values are listed by the signer that sends them. The game
reads only what `P*` holds, tags only if the dealer is corrupt, and a message only if its sender is corrupt. -/
inductive Ask
  /-- A query to `𝖦`. -/
  | offsets (x : Point)
  /-- A new prepared attempt in the given roles, with the holdings of `P*` and the tags of a corrupt dealer. -/
  | prepare (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
      (keys : Signer → M.F × M.F) (tags : Signer → M.F)
  /-- The honest signer `i` takes a message for attempt `a`. -/
  | step1 (a : ℕ) (i : Signer) (msg : Bytes)
  /-- The honest signer `i` receives step 1. -/
  | step2 (a : ℕ) (i : Signer) (m : Opening M)
  /-- The honest signer `i` receives step 2. -/
  | step3 (a : ℕ) (i : Signer) (m : Top)
  /-- The honest signer `i` receives step 3. -/
  | step4 (a : ℕ) (i : Signer) (m : Fine)
  /-- An honest `E₁` receives step 4. -/
  | step5 (a : ℕ) (m : Low)
  /-- A request to the dealer. -/
  | request (r : DealerRequest)
variable {M}
/-- The answers, where `none` says that nothing is sent. A prepared attempt shows `g`, and to a corrupt signer `ŵ₁` and its tag.
Step 1 shows the opening to a corrupt signer. Step 2 shows the coarse cells to a corrupt signer and `c~` to a corrupt dealer.
At step 3 `some none` ends the attempt. Else it shows how many members the band has on `ψ` and on `ψ'` (the sealed fine cells
take 12 and 11 bits a member, so their length shows both counts), the fine cells if their seal opens, and the band to a
corrupt dealer. Step 4 shows the verdict, and the low bits if their seal opens. Step 5 shows the signature. A request
that the dealer answers shows what its words open. -/
abbrev Ask.Reply : Ask M → Type
  | .offsets .. => Offsets
  | .prepare .. => Vec 5 (ZMod 8) × Option (Eta × M.F)
  | .step1 .. => Option (Option (Opening M))
  | .step2 .. => Option (Option Top × Option Bytes)
  | .step3 .. => Option (Option ((ℕ × ℕ) × Option Fine × Option Places))
  | .step4 .. => Option (Bool × Option Low)
  | .step5 .. => Option Sig
  | .request .. => Option Opened
/-- The signing requests: the asks that give a message to an honest signer. Requests to the dealer are not among them. -/
def Ask.isRequest : Ask M → Bool
  | .step1 .. => true
  | _ => false
/-- The asks that can meet a hidden `ω`: the queries to `𝖦` and the requests to the dealer. -/
def Ask.isQuery : Ask M → Bool
  | .offsets .. => true
  | .request .. => true
  | _ => false
/-- The request that the dealer answered, if the ask is one. -/
def Ask.answered : (x : Ask M) → x.Reply → Option DealerRequest
  | .request r, some _ => some r
  | _, _ => none
/-- A key or a word that the dealer gives: 64 bytes. The design's words have this size, and its keys have 32 bytes. -/
abbrev Word := Fin 64 → Fin 256
/-- The key and the word of step 3, with those of step 4 for `E₁`. -/
abbrev Values := (Word × Word) × Option (Word × Word)
/-- All that the forger gets for an ask: the answer, and the dealer's keys and words if the dealer answered a request. -/
abbrev Ask.Full (x : Ask M) : Type := x.Reply × Option Values
/-- A forger in two stages. Having seen `ρ` and `t`, it names the pieces of the key, listed by the party that lacks them, of
which the game reads the two that `P*` holds. Then it runs the network and sends requests to the dealer. -/
structure Forger (W : World) (M : Mac) where
  (σ : Type) (first : Key → W.Prog ((Party → ModPair) × σ))
  (rest : σ → Prog (W.Q ⊕ Ask M) (Two W.R Ask.Full) (Bytes × Sig))
/-- The forger makes at most `N` signing requests, and at most `n` queries to `𝖦` and requests to the dealer in all. An attempt
takes one signing request if a signer is corrupt, and two if both are honest. -/
def Forger.Bounded {W : World} (B : Forger W M) (N n : ℕ) : Prop := ∀ x,
  (B.rest x).Calls (Sum.elim (fun _ => false) Ask.isRequest) N ∧ (B.rest x).Calls (Sum.elim (fun _ => false) Ask.isQuery) n
/-- A prepared attempt: its roles, rounding, pieces, values `(η, ω)`, `ŵ₁`, tag keys and tags, and the true offsets once it is
signed. For each signer: its message, its challenge and offsets, the coarse cells that it received, its band, the fine cells
that it received, its verdict, and whether it has stopped. -/
structure AttemptRec (M : Mac) where
  (roles : Roles) (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
  (maskedW1 : Eta) (key : Signer → M.F × M.F) (tag : Signer → M.F) (trueOffsets : Offsets)
  (message : Signer → Option Bytes) (seen : Signer → Option (Challenge × Offsets)) (topHeard : Signer → Option Top)
  (band : Signer → Option Places) (fineHeard : Signer → Option Fine) (verdict : Signer → Option Bool)
  (stopped : Signer → Bool)
/-- The state of a run: the table of `𝖦`, the attempts, and the log. Once every honest signer of an attempt has taken `M'`, the
log gets `M'`, with the attempt's signature if its true values pass the test. -/
structure State (M : Mac) where (table : Table) (attempts : List (AttemptRec M)) (log : Log)
/-- Stores attempt `a`. -/
def State.put (st : State M) (a : ℕ) (t : AttemptRec M) : State M := { st with attempts := st.attempts.set a t }
/-- Signer `i` stops the attempt. -/
def AttemptRec.stop (t : AttemptRec M) (i : Signer) : AttemptRec M := { t with stopped := update t.stopped i true }
/-- A new attempt. The adversary names the values `(η, ω)` and the tag keys that `P*` holds, and the others are uniform. An honest
dealer gives true tags. -/
def newAttempt (c : Corruption) (roles : Roles) (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (u : Piece → Dither)
    (named : Signer → Eta × Omega) (fresh : Eta × Omega) (maskedW1 : (Signer → Eta × Omega) → Eta)
    (keys uniform : Signer → M.F × M.F) (given : Signer → M.F) : AttemptRec M :=
  let own (i : Signer) := if pieceOf i = lackedBy (c.role roles) then fresh else named i
  let key := macKeys (c.role roles) keys uniform
  ⟨roles, g, X, u, own, maskedW1 own, key, fun i => if c.At roles 0 then given i else M.tag (key i) (own i), 0,
    fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => false⟩
section Values
variable (A : Mat) (tv : Vec 6 Fq) (piece : Party → ModPair) (t : AttemptRec M)
/-- The part of piece `K` at the challenge `c`, where `piece p` is the piece of the key that party `p` lacks. -/
def partAt (c : Fin 256 → ℤ) (K : Piece) : ModPair := part A t.g K (t.X K) (t.u K) c (keyPieceAt piece t.roles K)
/-- The true parts of pieces `A` and `B` at the challenge `c`. The points of the dealer's keys and words hold them. -/
def truthAt (c : Fin 256 → ℤ) : ModPair × ModPair := (partAt A piece t c 0, partAt A piece t c 1)
/-- The part that signer `i` sends, with its offset. -/
def sentAt (c : Fin 256 → ℤ) (ζ : Offsets) (i : Signer) : ModPair := partAt A piece t c (pieceOf i) + ζ i
/-- What a signer holds for the test, from its challenge and offsets. -/
def sharedAt (ch : Challenge) (ζ : Offsets) : Shared :=
  ⟨ch.1, scale ch.2.2 (low tv), partAt A piece t ch.2.2 2 - ζ 0 - ζ 1, ditherInt (t.u 2)⟩
/-- What the online game reads of an attempt. -/
def namedOf (J : Piece) (ζ : Offsets) : Named := ⟨J, t.g, t.X, t.u, keyPieceAt piece t.roles, ζ⟩
/-- The signature from `ψ`. The dither of piece `K` is found from `ψ + g - Σ u ≡ 0` modulo 8. -/
def assemble (ch : Challenge) (psi : Vec 5 Fq) (K : Piece) : Sig :=
  let d (K' : Piece) := dither (t.X K')
  let found : Vec 5 (ZMod 8) := fun i => ((psi i).val : ZMod 8) + t.g i - ∑ K' ∈ univ.erase K, d K' i
  signature A tv ch.2.1 ch.2.2 t.g (ch.1, 0, psi) (ditherSum (update d K found)) 0
end Values
/-- Two values listed by signer: `mine` for signer `i` and `other` for the other one. -/
def both {α : Type} (i : Signer) (mine other : α) : Signer → α := fun j => if j = i then mine else other

/-- A function drawn lazily: its value at `p` if it has one, or else a fresh uniform value, which it keeps. -/
def lazyAt {Q P : Type} {R : Q → Type} (D : P → Option Word) (p : P) : Prog Q R (Word × (P → Option Word)) :=
  match D p with
  | some w => pure (w, D)
  | none => (fun w => (w, update D p (some w))) <$> sample (unif Word)
/-- A point of the dealer's keys and words: which value (0 and 1 are the key and the word of step 3, 2 and 3 those of step 4), the
signer that asks, the attempt, `c~`, the band (empty for step 3), and the true parts of pieces `A` and `B` at the challenge of
`c~`. -/
abbrev DealerPoint := Fin 4 × Signer × ℕ × Bytes × Places × (ModPair × ModPair)
/-- The keys and words for a request, drawn lazily at the points `point k π` of value `k` with the band `π`. -/
def valuesAt {Q P : Type} {R : Q → Type} (r : DealerRequest) (point : Fin 4 → Places → P) (D : P → Option Word) :
    Prog Q R (Option Values × (P → Option Word)) := do
  let (k, D) ← lazyAt D (point 0 (∅, ∅))
  let (w, D) ← lazyAt D (point 1 (∅, ∅))
  if r.signer = 0 then do
    let (k', D) ← lazyAt D (point 2 r.band)
    let (w', D) ← lazyAt D (point 3 r.band)
    pure (some ((k, w), some (k', w')), D)
  else pure (some ((k, w), none), D)

/-! ## The game -/

section Game
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- The dealer of the attempt `t` tests a request, and this is what its words open. It answers only the corrupt party, and only
if that party holds the role of the signer that the request names: an answer to an honest signer is encrypted to it and
shows nothing. It refuses unless the request names the string `ω` of the other signer `o`. If `o` has taken no message, the
answer opens the part of `o` at the challenge of `c~`. If `o` has taken `M'`, the attempt's own `c~` is that of `M'` and the true `w₁`. At
this `c~` the answer opens the true coarse cells of `o`, and for `E₁` the true fine cells and low bits too, if the true values pass
the test and the request names the true band. At any other `c~` it opens nothing. -/
def dealer (t : AttemptRec M) (r : DealerRequest) : W.Prog (Option Opened) :=
  let o := r.signer.rev
  if c.At t.roles (roleOf r.signer) ∧ r.omega = (t.own o).2 then
    match t.message o with
    | none => do pure (some (.whole (partAt a.2 piece t (sampleInBall (← W.hash r.ct)) (pieceOf o))))
    | some msg => do
      let w1 := highOf a.2 t.X t.u
      let ch ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w1
      let v := sentAt a.2 piece t ch.2 t.trueOffsets
      let p := sharedAt a.2 (image a.2 s) piece t (w1, ch) t.trueOffsets
      let π := bandOf p fun k => topOf (v k)
      let pass := Accepts p (fun k => topOf (v k)) fun k => fineOf π (v k)
      pure (some (if r.ct = ch.1 then .cells (topOf (v o))
        (if r.signer = 0 ∧ r.band = π ∧ pass then some (fineOf π (v o), lowOf (v o)) else none) else .nothing))
  else pure none
/-- The ideal preprocessing, `𝖦` and the honest parties. In each step `i` is the signer that acts, `i.rev` is the other one, and
`bad` says that the other one is corrupt. The dealer's true values at a challenge read the true offsets. -/
def parties : (x : W.Q ⊕ Ask M) → State M → W.Prog (Two W.R Ask.Reply x × State M)
  | .inl y, st => (·, st) <$> call y
  | .inr (.offsets x), st => do
    let (ζ, T) ← lookup st.table x
    pure (ζ, { st with table := T })
  | .inr (.prepare roles X u own keys tags), st => do
    let J := lackedBy (c.role roles)
    let X := update X J (← sample (unif NoncePiece)); let u := update u J (← sample (unif Dither))
    let t := newAttempt c roles (gOf X) X u own (← sample (unif (Eta × Omega)))
      (fun own => highOf a.2 X u + (own 0).1 + (own 1).1) keys (← sample (unif (Signer → M.F × M.F))) tags
    pure ((t.g, (c.entry roles t.tag).map (t.maskedW1, ·)), { st with attempts := st.attempts ++ [t] })
  | .inr (.step1 j i msg), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      if ¬ c.At t.roles (roleOf i) ∧ t.message i = none then
        let t := { t with message := update t.message i (some msg) }
        let out := if bad then some (t.own i, t.tag i) else none
        if bad ∨ t.message i.rev = some msg then do
          let (ζ, T) ← lookup st.table (j, fun k => (t.own k).2)
          let J := lackedBy (c.role t.roles)
          let r ← settle W.hash a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (← digest W.hash (.of a (image a.2 s)) msg)
          pure (some out, ⟨T, st.attempts.set j { t with trueOffsets := ζ }, (msg, r.2) :: st.log⟩)
        else pure (some out, st.put j t)
      else pure (none, st)
  | .inr (.step2 j i named), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      match t.message i with
      | none => pure (none, st)
      | some msg =>
        if ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧ (bad ∨ t.message i.rev = some msg) then
          let m := if bad then named else (t.own i.rev, t.tag i.rev)
          if m.2 = M.tag (t.key i.rev) m.1 then do
            let w1 := t.maskedW1 - (t.own i).1 - m.1.1
            let ch ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w1
            let (ζ, T) ← lookup st.table (j, both i (t.own i).2 m.1.2)
            pure (some (if bad then some (topOf (sentAt a.2 piece t ch.2 ζ i)) else none,
                if i = 0 ∧ c.At t.roles 0 then some ch.1 else none),
              { st.put j { t with seen := update t.seen i (some ((w1, ch), ζ)) } with table := T })
          else pure (none, st.put j (t.stop i))
        else pure (none, st)
  | .inr (.step3 j i named), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      let heard := if bad then some named else (t.seen i.rev).map fun o => topOf (sentAt a.2 piece t o.1.2.2 o.2 i.rev)
      match t.seen i, heard with
      | some (ch, ζ), some h =>
        if t.topHeard i = none then
          let v := sentAt a.2 piece t ch.2.2 ζ i
          let π := bandOf (sharedAt a.2 (image a.2 s) piece t ch ζ) (both i (topOf v) h)
          let t := { t with topHeard := update t.topHeard i (some h) }
          if members π ≤ 190 then
            let opens := bad ∧ h = topOf (sentAt a.2 piece t ch.2.2 t.trueOffsets i.rev)
            pure (some (some ((#π.1, #π.2), if opens then some (fineOf π v) else none,
                if i = 0 ∧ c.At t.roles 0 then some π else none)),
              st.put j { t with band := update t.band i (some π) })
          else pure (some none, st.put j (t.stop i))
        else pure (none, st)
      | _, _ => pure (none, st)
  | .inr (.step4 j i named), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      let heard := if bad then some named else
        (t.seen i.rev).bind fun o => (t.band i.rev).map fun π => fineOf π (sentAt a.2 piece t o.1.2.2 o.2 i.rev)
      match t.seen i, t.topHeard i, t.band i, heard with
      | some (ch, ζ), some h, some π, some f =>
        if t.verdict i = none ∧ t.stopped i = false then
          let other := sentAt a.2 piece t ch.2.2 t.trueOffsets i.rev
          if h = topOf other then
            let v := sentAt a.2 piece t ch.2.2 ζ i
            let pass := Accepts (sharedAt a.2 (image a.2 s) piece t ch ζ) (both i (topOf v) h) (both i (fineOf π v) f)
            pure (some (decide pass, if i = 1 ∧ pass ∧ bad ∧ f = fineOf π other then some (lowOf v) else none),
              st.put j { t with fineHeard := update t.fineHeard i (some f), verdict := update t.verdict i (some (decide pass)) })
          else pure (none, st.put j (t.stop i))
        else pure (none, st)
      | _, _, _, _ => pure (none, st)
  | .inr (.step5 j named), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let heard := if c.At t.roles 2 then some named else
        if t.verdict 1 = some true then (t.seen 1).map fun o => lowOf (sentAt a.2 piece t o.1.2.2 o.2 1) else none
      match t.seen 0, t.topHeard 0, t.band 0, heard with
      | some (ch, ζ), some h, some π, some l =>
        if t.verdict 0 = some true ∧ t.stopped 0 = false then
          let other := sentAt a.2 piece t ch.2.2 t.trueOffsets 1
          if t.fineHeard 0 = some (fineOf π other) ∧ l = lowOf other then
            let psi : Vec 5 Fq := (partAt a.2 piece t ch.2.2 0 + partAt a.2 piece t ch.2.2 2 - ζ 1).1 +
              fun k => ((2 ^ 18 * (h.1 k).val + (l k).val : ℕ) : Fq)
            pure (some (assemble a.2 (image a.2 s) t ch psi 1), st.put j (t.stop 0))
          else pure (none, st.put j (t.stop 0))
        else pure (none, st)
      | _, _, _, _ => pure (none, st)
  | .inr (.request r), st =>
    match st.attempts[r.attempt]? with
    | none => pure (none, st)
    | some t => do pure (← dealer W c a s piece t r, st)
/-- The keys and words for a request that the dealer answered. The dealer computes the challenge of `c~` and the true parts at
it, and gives each value as an ideal function of its point with these parts, from the values `D` drawn so far. -/
def dealt (st : State M) : Option DealerRequest → (DealerPoint → Option Word) →
    W.Prog (Option Values × (DealerPoint → Option Word))
  | none, D => pure (none, D)
  | some r, D =>
    match st.attempts[r.attempt]? with
    | none => pure (none, D)
    | some t => do
      let v := truthAt a.2 piece t (sampleInBall (← W.hash r.ct))
      valuesAt r (fun k π => (k, r.signer, r.attempt, r.ct, π, v)) D
/-- The host of the game: the parties answer each ask, and the dealer adds its keys and words, which are kept beside the
parties' state. -/
def withDealer : (x : W.Q ⊕ Ask M) → State M × (DealerPoint → Option Word) →
    W.Prog (Two W.R Ask.Full x × (State M × (DealerPoint → Option Word)))
  | .inl y, u => (·, u) <$> call y
  | .inr x, u => do
    let (y, st) ← parties W c a s piece (.inr x) u.1
    let (v, D) ← dealt W a piece st (x.answered y) u.2
    pure ((y, v), st, D)
end Game
/-- The game. Key generation draws a stock key and shows `ρ` and `t`. The piece that `P*` lacks is the key less the two that the
adversary names. The forger must output a signature that the stock verifier accepts. In the ordinary game it wins if its
message is not signed. In the strong game it wins if no signed attempt on that message has true values that pass the test
and give that signature, whether or not the attempt went on to open it. The dealer's keys and words are drawn lazily beside
the parties' state. -/
def game (W : World) (M : Mac) (strong : Bool) (c : Corruption) (B : Forger W M) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let (named, x) ← B.first (a, image a.2 s)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let ((m, σ), st) ← (B.rest x).serve (withDealer W c a s piece) (⟨fun _ => none, [], []⟩, fun _ => none)
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
    if strong then (m, some σ) ∉ st.1.log else m ∉ st.1.log.map Prod.fst)

/-! ## The reduction to the online game -/

section Reduction
variable (W : World)
/-- A program of the online forger: it calls the oracles or asks the online game. -/
abbrev Online := Prog (W.Q ⊕ Band.Ask) (Two W.R fun _ => Shown)
/-- A program of the world, run by the online forger. -/
def lift {α : Type} (p : W.Prog α) : Online W α := p.via fun y => call (R := Two W.R fun _ => Shown) (Sum.inl y)
/-- The state of the simulator: the parties' state, in which no value of the piece that `P*` lacks is read, and for each
signed attempt what the online game showed. -/
structure SimState (M : Mac) where (st : State M) (online : ℕ → Option Shown)
/-- Stores attempt `a`. -/
def SimState.put (z : SimState M) (a : ℕ) (t : AttemptRec M) : SimState M := { z with st := z.st.put a t }
variable (c : Corruption) (a : Rho × Mat) (tv : Vec 6 Fq) (named : Party → ModPair)
/-- The simulator: the preprocessing, `𝖦` and the honest parties, played with no key from the answers of the online game. `g` and
`ŵ₁` are uniform. An attempt goes to the online game when it is signed. If `P*` deals, the simulator names the offsets from its
table of `𝖦`. Else the online game draws them, and they become the value of `𝖦` at the attempt's point unless the forger has
asked there before; the hidden `η` is then fixed by `w₁`. So the simulator keeps the table of `𝖦`, and for each attempt in which `P*`
is a signer it programs the table at one point, which holds a hidden `ω`. In the online game the value is uniform. In the
composed reduction it comes with the view that the simulation of the attempt keeps, so that reduction cannot run on a `𝖦`
from outside. `H` is left alone. A false `(η, ω)` from a corrupt signer is refused, whatever its tag. A request to the
dealer is refused until its attempt is signed. After that, the cells that its words open are among those that the online
game showed. -/
def simulator : (x : W.Q ⊕ Ask M) → SimState M → Online W (Two W.R Ask.Reply x × SimState M)
  | .inl y, z => (·, z) <$> call (R := Two W.R fun _ => Shown) (Sum.inl y)
  | .inr (.offsets x), z => do
    let (ζ, T) ← lookup z.st.table x
    pure (ζ, { z with st := { z.st with table := T } })
  | .inr (.prepare roles X u own keys tags), z => do
    let hat ← sample (unif Eta)
    let t := newAttempt c roles (← sample (unif (Vec 5 (ZMod 8)))) X u own (← sample (unif (Eta × Omega)))
      (fun _ => hat) keys (← sample (unif (Signer → M.F × M.F))) tags
    pure ((t.g, (c.entry roles t.tag).map (t.maskedW1, ·)), { z with st := { z.st with attempts := z.st.attempts ++ [t] } })
  | .inr (.step1 j i msg), z =>
    match z.st.attempts[j]? with
    | none => pure (none, z)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      if ¬ c.At t.roles (roleOf i) ∧ t.message i = none then
        let t := { t with message := update t.message i (some msg) }
        if bad ∨ t.message i.rev = some msg then do
          let J := lackedBy (c.role t.roles)
          let point : Point := (j, fun k => (t.own k).2)
          let (ζ, T) ← if J = 2 then lookup z.st.table point else pure (0, z.st.table)
          let x ← call (R := Two W.R fun _ => Shown) (Sum.inr (namedOf named t J ζ, msg))
          let own (k : Signer) :=
            if pieceOf k = J then (t.maskedW1 - x.1.w1 - (t.own k.rev).1, (t.own k).2) else t.own k
          let tag (k : Signer) := if pieceOf k = J then M.tag (t.key k) (own k) else t.tag k
          pure (some (if bad then some (own i, tag i) else none),
            ⟨⟨if T point = none then update T point (some x.1.offsets) else T,
              z.st.attempts.set j { t with own := own, tag := tag }, []⟩, update z.online j (some x)⟩)
        else pure (some none, z.put j t)
      else pure (none, z)
  | .inr (.step2 j i claimed), z =>
    match z.st.attempts[j]? with
    | none => pure (none, z)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      match t.message i, z.online j with
      | some msg, some x =>
        if ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧ (bad ∨ t.message i.rev = some msg) then
          let m := if bad then claimed else (t.own i.rev, t.tag i.rev)
          if m.2 = M.tag (t.key i.rev) m.1 ∧ m.1 = t.own i.rev then do
            let ch ← lift W (do challengeOf W.hash (← digest W.hash (.of a tv) msg) x.1.w1)
            pure (some (if bad then x.1.top else none, if i = 0 ∧ c.At t.roles 0 then some ch.1 else none),
              z.put j { t with seen := update t.seen i (some ((x.1.w1, ch), x.1.offsets)) })
          else pure (none, z.put j (t.stop i))
        else pure (none, z)
      | _, _ => pure (none, z)
  | .inr (.step3 j i claimed), z =>
    match z.st.attempts[j]? with
    | none => pure (none, z)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      match t.seen i, z.online j with
      | some (ch, ζ), some x =>
        if t.topHeard i = none ∧ (bad ∨ t.seen i.rev ≠ none) then
          let π := if bad then bandOf (sharedAt a.2 tv named t ch ζ) (both i (x.1.top.getD 0) claimed) else x.1.band
          let t := { t with topHeard := update t.topHeard i (some claimed) }
          if members π ≤ 190 then
            let opens := bad ∧ claimed = topOf (sentAt a.2 named t ch.2.2 ζ i.rev)
            pure (some (some ((#π.1, #π.2), if opens then x.1.fine else none,
                if i = 0 ∧ c.At t.roles 0 then some π else none)),
              z.put j { t with band := update t.band i (some π) })
          else pure (some none, z.put j (t.stop i))
        else pure (none, z)
      | _, _ => pure (none, z)
  | .inr (.step4 j i claimed), z =>
    match z.st.attempts[j]? with
    | none => pure (none, z)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      match t.seen i, t.topHeard i, t.band i, z.online j with
      | some (ch, ζ), some h, some π, some x =>
        if t.verdict i = none ∧ t.stopped i = false ∧ (bad ∨ t.band i.rev ≠ none) then
          let other := sentAt a.2 named t ch.2.2 ζ i.rev
          if bad → h = topOf other then
            let pass := if bad then Accepts (sharedAt a.2 tv named t ch ζ) (both i (x.1.top.getD 0) h)
              (both i (x.1.fine.getD (fun _ => none, fun _ => none)) claimed) else x.1.pass = true
            let low := x.2.map fun psi =>
              lowOf ((psi, 0) - partAt a.2 named t ch.2.2 0 - partAt a.2 named t ch.2.2 2 + ζ 1)
            pure (some (decide pass, if i = 1 ∧ pass ∧ bad ∧ claimed = fineOf π other then low else none),
              z.put j { t with
                fineHeard := update t.fineHeard i (some claimed), verdict := update t.verdict i (some (decide pass)) })
          else pure (none, z.put j (t.stop i))
        else pure (none, z)
      | _, _, _, _ => pure (none, z)
  | .inr (.step5 j claimed), z =>
    match z.st.attempts[j]? with
    | none => pure (none, z)
    | some t =>
      let bad := c.At t.roles 2
      match t.seen 0, t.band 0, z.online j with
      | some (ch, ζ), some π, some x =>
        if t.verdict 0 = some true ∧ t.stopped 0 = false ∧ (bad ∨ t.verdict 1 = some true) then
          let other := sentAt a.2 named t ch.2.2 ζ 1
          if bad → t.fineHeard 0 = some (fineOf π other) ∧ claimed = lowOf other then
            pure (x.2.map fun psi => assemble a.2 tv t ch psi (lackedBy (c.role t.roles)), z.put j (t.stop 0))
          else pure (none, z.put j (t.stop 0))
        else pure (none, z)
      | _, _, _ => pure (none, z)
  | .inr (.request r), z =>
    match z.st.attempts[r.attempt]? with
    | none => pure (none, z)
    | some t =>
      match t.message r.signer.rev, z.online r.attempt with
      | some msg, some x =>
        if c.At t.roles (roleOf r.signer) ∧ r.omega = (t.own r.signer.rev).2 then do
          let ch ← lift W (do challengeOf W.hash (← digest W.hash (.of a tv) msg) x.1.w1)
          let low := x.2.map fun psi =>
            lowOf ((psi, 0) - partAt a.2 named t ch.2 0 - partAt a.2 named t ch.2 2 + x.1.offsets 1)
          let rest := low.map (x.1.fine.getD (fun _ => none, fun _ => none), ·)
          pure (some (if r.ct = ch.1 then .cells (x.1.top.getD 0)
            (if r.signer = 0 ∧ r.band = x.1.band then rest else none) else .nothing), z)
        else pure (none, z)
      | _, _ => pure (none, z)
end Reduction
/-- A point at which the reduction draws a key or a word of the dealer: a point of the dealer without the true parts. -/
abbrev RequestPoint := Fin 4 × Signer × ℕ × Bytes × Places
/-- The reduction's keys and words. Each ask goes on unchanged. If it is a request that was answered, the reduction draws each
value uniformly at the request's point, once, and keeps it, as the dealer does. The point holds no true parts, so it reads
neither the key nor a nonce. -/
def answers {Q : Type} {R : Q → Type} : (x : Q ⊕ Ask M) → (RequestPoint → Option Word) →
    Prog (Q ⊕ Ask M) (Two R Ask.Reply) (Two R Ask.Full x × (RequestPoint → Option Word))
  | .inl y, D => (·, D) <$> call (R := Two R Ask.Reply) (.inl y)
  | .inr x, D => do
    let y ← call (R := Two R Ask.Reply) (.inr x)
    let (v, D) ← (x.answered y).elim (pure (none, D)) fun r =>
      valuesAt r (fun k π => (k, r.signer, r.attempt, r.ct, π)) D
    pure ((y, v), D)
/-- The forger's program with the dealer's keys and words drawn by `answers`. -/
def answered {Q α : Type} {R : Q → Type} (p : Prog (Q ⊕ Ask M) (Two R Ask.Full) α) :
    Prog (Q ⊕ Ask M) (Two R Ask.Reply) α :=
  Prod.fst <$> p.serve answers fun _ => none
/-- The forger of the online game. It runs the forger of the protocol once, draws the dealer's keys and words by `answers`,
plays the preprocessing, `𝖦` and the honest parties by `simulator`, and passes the forgery on. -/
def toOnline (W : World) (c : Corruption) (B : Forger W M) : Band.Forger W := fun pk => do
  let (named, x) ← lift W (B.first pk)
  Prod.fst <$> (answered (B.rest x)).serve (simulator W c pk.1 pk.2 named) ⟨⟨fun _ => none, [], []⟩, fun _ => none⟩

/-! ## The claims

`N` counts signing requests, one for an attempt if a signer is corrupt and two if both are honest, and `n` counts queries to
`𝖦` and requests to the dealer in all. Each term with the factor `N` is charged for each signing request, so up to twice for an
attempt, and once more for each request whose message no signer takes, where the design counts attempts.
`W.euf65 true L` and `W.suf65 true L` are the ordinary and the strong unforgeability games of the stock signer, with all of `t`
given and at most `L` passes a call. -/

/-- The loss of the protocol layer. A false `(η, ω)` passes under a tag with chance at most the count of blocks over the size
of the field. The bound charges this term `N` times, once for each signing request. A query to `𝖦` or a request to the dealer meets
a hidden `ω` with chance `2^-384`. -/
def Mac.loss (M : Mac) (N n : ℕ) : ℝ := N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384
/-- **The protocol reduces to the online game**, in the ordinary and in the strong form, whichever party is corrupt, or if none
is, with ideal links, seals and word of the dealer. The dealer tests roles and `ω`. Its keys and words are independent uniform
values, and its answers open what a word covers wherever the design can show the word's salt. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (strong : Bool) (c : Corruption) (N n : ℕ)
    (B : Forger (.plain H expandA) M), B.Bounded N n →
  let W : World := .plain H expandA
  W.Pr (game W M strong c B) ≤ W.Pr (Band.game W strong (toOnline W c B)) + M.loss N n
/-- The online forger starts at most one attempt for each signing request. -/
def AttemptsBounded : Prop := ∀ (W : World) (M : Mac) (c : Corruption) (N n : ℕ) (B : Forger W M), B.Bounded N n →
  Starts W (toOnline W c B) N
/-- **Unforgeability of the protocol.** For every function in place of the hash and of ExpandA, a forger of the protocol gives
a forger of the stock signer with `L ≥ 6` passes and all of `t` shown, in the ordinary and in the strong game. No lattice term
appears: the loss is statistical, beside the ideal primitives. It reads the true distances of the views (`lossOf`), so this
claim gives it no size, and says nothing where `N · lossOf ≥ 1`. The size comes from `SmallSigner`, `SmallDealer` and
`Common.Regularity.MeanFine`, by `Sizes` and `UniformLoss`. In the strong game a signature counts as given once every honest signer of its
attempt has taken the message and the attempt's true values pass the test, which is before anyone can compute it. So the
claim says nothing of a forgery equal to the signature of an attempt that passed on its true values and was never finished,
for instance because a corrupt `E₂` withheld its low bits or step 5 was not delivered. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (c : Corruption) (N n L : ℕ)
    (B : Forger (.plain H expandA) M), B.Bounded N n → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * lossOf (expandA rho))) + N / 2 ^ 299 + M.loss N n
  W.Pr (game W M false c B) ≤ W.euf65 true L (toStock W L (toOnline W c B)) + loss ∧
  W.Pr (game W M true c B) ≤ W.suf65 true L (toStock W L (toOnline W c B)) + loss + N * L / 2 ^ 25600
end Nunatak.Band.Protocol
