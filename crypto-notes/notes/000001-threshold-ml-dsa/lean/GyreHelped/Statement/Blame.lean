import GyreHelped.Statement.Layer
/-! # Public blame: MAC keys that open

This file states a second signing protocol for helped Gyre, beside the signing layer of `GyreHelped.Layer`. There,
every message carries a pad that sums to zero with the others, a lie is caught by a lock on a seed, and nobody can be named.
Here each message is a fresh share, bound by tags under MAC keys, and a checker whose test fails opens the seed of its key,
so that its private test becomes a public one: a lie after the preprocessing that a test catches leaves a certificate that
anyone can check. *The design* is the protocol that `ideas/across/certificates.md` describes, and Definition 1 is that of `proofs/certificates.md`.

**Setting.** `N` *holders* keep Shamir shares `Sⱼ` of degree `T - 1` of `s₁` at the points `1, …, N`, which must be distinct
and nonzero modulo `q`, hence `N < q`. `λⱼ` is the Lagrange weight of holder `j` in a set `S` of `T` signers. An attempt of
helped Gyre (`GyreHelped.attempt`) opens one value `D` before the message: the value `x` that it rounds, less a
uniform mask. Its high bits are `w₁ = (-D - E) mod 16` for its digits `E`, and its challenge `c` is computed
from `w₁` and the message.

**Batches.** A batch serves one set `S` of `T` signers and one coordinator, and holds any number of attempts. An attempt has
four *rows*: the digits `E`, the nonce `ξ`, the value `X₃ = x - 2 A ξ`, and the mask `m`. Only `ψ = ξ + 8 c s₁` reads the
key, since `ψ' = X₃ + 2 A ψ - 16 c t`. Each signer `j` deals a mask `Rⱼ` for each row, a *key mask* `ρⱼ` for the batch, and
tag shares on both for every *checker*, that is, every signer and the coordinator. A checker's seed gives its key (`r` rows
over `ℤ/q`) and a fresh *pad* `π` for each tag. The helpers open the hand-off `Δ = X - ∑ⱼ Rⱼ` of each row `X` and the
*corrections* `g` that tie the tag shares to the keys, and each signer opens `δⱼ = Sⱼ - ρⱼ`.

**Two levels of keys.** Signer `i` holds a key `Kᵢ` on the sums of the rows. The coordinator holds a key `(K₀, K₀')` on each
signer's whole message, tag shares included. So an honest coordinator forwards a false sum only if a false message passed
its key, which has chance `q^-r`, and a false sum that reaches a signer convicts the coordinator, but for chance `q^-r`.

**Signing.** Every message is signed.
0. On the coordinator's request, a signer signs a *binding*: the formatted message `M'`, a counter that rises, and a first
   index above all attempts that it has spent.
1. On the coordinator's start, with one binding from all of `S` and under its latest binding alone, it spends an attempt at
   or above that index and sends its mask of the digits, with tag shares.
2. It tests the coordinator's sum of the digits under its key, computes `c`, and sends the nonce row, with `8 c λⱼ Sⱼ` added,
   and the row `X₃`.
3. It tests both sums and runs the public test. On a pass it sends the mask row.
4. It tests the sum of the mask row and forms the signature, which the coordinator forms too from the same sums.
A checker whose test fails drops the batch and publishes the signed statement with its seed. The judge evaluates the same
test, and names the statement's author if it fails. A checker tests a message only under its own challenge: one under
another challenge is ignored, and counts as silence.

**The adversary** runs the network. Having seen the matrix and `t`, it names at most `T - 1` corrupt holders. For each
batch it says whether the coordinator is honest. It names `D` for each attempt and all coins of corrupt parties, their
checkers' keys among them. It decides which step an honest party takes next, and it stops when it likes, from what it sees.
A message is *signed* once every honest signer of some batch has signed one binding on it.

**What is ideal.** Key generation. The helpers' work, so that the hand-off and the corrections are true for the coins that
the parties dealt, and corrupt helpers see none of the points of masks, keys, rows or shares. In the design this work is the
batch of helped Gyre, with its circuit at every number `k` of lanes, and the check of that batch also covers the hand-off and
the corrections. The design's tests of degree and of equal slots and layouts, so that a checker
has one key for the row tags and the key tags, in all slots. The loading of the key, so that each `δⱼ` is true and shows no
rows, coin pieces or complaints. Message signatures, the commitment to each checker's seed, and the hashes and digests under which the design signs each
message. So no game here holds a helper, and helpers are never named. The check of
this batch is not proved: `GyreHelped.Engine.Correct` covers the batch of helped Gyre itself, which has no checkers'
keys, tag shares or corrections, and no claim joins it to this file. The claims hold for any `N < q`, `N = T` among them
(the design needs `2(T + k) - 3` helpers for `k` lanes), and the certificates of the design that arise before signing (a
replay of a failed batch, and a complaint, a false coin piece or a row on another coin at the loading) are outside this file.

**Most of the design's small rules lie outside the model.** Each of them prevents a fault. The model holds the rules of signing. The others belong to the
preprocessing, the loading and the labels of signatures, which are ideal here, and no row
is packed and no slot is void. So the faults that they prevent reach no claim, and no claim shows that these rules are sound.
Some of the faults give the key or a mask. Others frame: the judge names an honest party. Against these the model holds that a statement names its challenge,
and that a statement of signing names its attempt, row and receiver. A batch has one record, which all
parties and the judge read. The zero in `Soundness` therefore says nothing on framing through the steps before signing.

**The judge reads the state of the game.** It takes `S`, the corrections, each `δⱼ` and the checker's seed from the batch's
record. The design's judge reads only the group's public file and the certificate, and it checks the opened seed against a root that all parties signed.
The judge here takes the validity of a signature from the list of corrupt holders, the record of what honest signers sent
and the honest coordinator's sums, with the hand-off. With these values true, that no certificate names an honest holder and
that each published statement names its author are algebra. A corrupt party counts as having signed every statement, so the
judge names a corrupt coordinator or signer on any statement of it that fails the test, also on one that it never sent. That
the judge names a corrupt party therefore does not show that it lied; the two claims on certificates name the value and the
tag that the honest checker received and published. An ask carries no label: the game reads each sum or message that a
corrupt party hands to an honest checker as signed under the checker's own challenge, which the published statement names.
One that is signed under another challenge counts as silence, and here it is an ask that the adversary does not make.

**The bounds.** The bounds drop the terms for what is ideal here: the error of helped Gyre's check and of the test of
degree, and the symmetric terms (ML-KEM, forgery of message signatures and of the tags of echoes, collisions, repeated
nonces, and calls of the design's random oracle at unopened seeds, salts and coins). The design's whole MAC term for a
forgery is `(T + 2) q^-r` for each batch: `q^-r` for each of the `T + 1` checkers (a false value passes an honest checker's
key, or a corrupt checker's malformed key passes the test of layouts) and `q^-r` for the loading. This file keeps `T q^-r`
of it, for a sum that passes an honest signer's key while it is false or before its last honest message is sent. The test
of layouts and the loading are ideal, and the coordinator's key needs no term since each honest signer tests every sum, so
the two bounds differ by `2 q^-r`. For completeness under an honest coordinator this file keeps `q^-r` and drops the term `q^-r` for the loading. At the
design's `r = 6`, `q^-r` is `2^-138.0`. Over `2^59` batches it sums to `2^-79.0`,
and `T q^-r` at `T = 13` sums to `2^-75.3` (`2^-144.3` at `r = 9`). In full batches of 68 attempts at a pass rate of 0.181, both taken as given, `2^64` signatures
take `2^60.4` batches, and `T q^-r` then sums to `2^-73.9`. Every batch that starts counts, and over `2^64` of them the sum is `2^-70.3`.

**What is left out.** The design is built for adaptive corruption of `T - 1` parties, which is the reason for round 0. Corruption here is static. Definition 1's
public test of a debt and its bounded count of debts are not
stated. `Forger.Bounds` counts no requests. So the adversary may
supersede every attempt of an honest coordinator, and a corrupt signer may stay silent or sign under another challenge, and
`Final.Good` then holds with nothing signed and nobody named. A corrupt coordinator may likewise stay silent or sign a sum
under another challenge, and an honest signer then waits with no certificate. Strong unforgeability is not stated.

**Where the model gives the adversary more than the design does.** Corrupt coins are named and not drawn from seeds, those
of an attempt after the batch's public values are seen. An honest coordinator starts the attempts that the adversary names,
in parallel under one binding, with no wait for a rejection. Each `δⱼ` shows before the batch's
attempts are prepared. The judge may read a seed that its checker has not opened.

**Further points.** The model holds the request and the binding on `M'` in
round 0, the start in round 1, counters and bindings that belong to one batch, the honest coordinator's rules on counters,
first indices and starts, the five states of Definition 1, and round 4, where a signer tests the sum and forms the signature
itself. A statement here names its batch, attempt, row and challenge, but not its binding. The
honest signers of an attempt share one binding (`OneBinding`).

**Encodings.** Rows hold one value in each element and are filled with zeros to 1,536 values, so no claim covers rows that pack several values into one element.
`ξ`, `Sⱼ` and `ρⱼ` are in coefficients, and the tags on the key mask are listed by the products of `ρ` with the monomials. The NTT form of these values and a
listing of the tags by NTT position are fixed invertible linear changes; packing is not.

**The claims.** No certificate names an honest holder, and one names an honest coordinator with chance `q^-r` for each
batch (`Soundness`). With an honest coordinator, but for `q^-r` for each batch, each message that the coordinator takes is
true, each sum is true, the coordinator's signature verifies, and an honest signer sends what it owes when asked. Each
started attempt is then signed, rejected on true values, closed by a certificate against a corrupt holder, superseded by a
newer binding that the coordinator requested, or waiting for a message that a signer owes (that one of these holds follows
from the definitions; the content is in the rest). Under any coordinator each published statement is a certificate against
its author, an honest signer accepts a false sum with chance at most `T q^-r` for each batch, and each honest signer ends
each attempt that it spends with a signature that verifies, rejected by its public test (on true values, but for the same
chance), with a certificate, or waiting for a sum (`Completeness`). A corrupt coordinator owes that sum; an honest one is
waiting for the signers' messages, or has closed the batch or superseded the attempt. A lie that a test catches leaves a
certificate. A due sum that a corrupt coordinator signs under the signer's challenge, with a tag that fails, makes the signer
publish that sum (in round 3 the first that fails), on which the judge names the coordinator (`FalseSumCertifies`). A due
message that a corrupt signer signs under the coordinator's challenge, with a tag that fails, makes an honest coordinator
publish that message, on which the judge names that signer (`FalseShareCertifies`). `Statement/BlameCaught.lean` joins these
two claims to `Completeness` within one run. The honest signers of an attempt send round 1 under one binding (`OneBinding`).
A forger gives a forger of the wrapped game of `GyreHelped.prep` (`Wrapped`, on attempts that
helped Gyre prepares) that wins as often, but for `T q^-r` for each batch (`Simulation`), and that starts
at most one wrapped attempt for each prepared attempt (`StartsFew`). A signer tests the digits before it computes `c`, so no
response opens at a false challenge, and the bound has one MLWE term for each prepared attempt, where the signing layer with
locks has three (`Unforgeable`, and `Unforgeable65` onto ML-DSA-65's own MLWE). The reduction to the
stock signer asks for one signature at most for each prepared attempt (`Asks`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Layer (shamir weight)
open scoped BigOperators

/-! ## Rows, keys and tags -/

/-- The four rows of an attempt: the digits `E`, the nonce `ξ`, the value `x - 2 A ξ`, and the mask `m`. -/
inductive Row | digits | nonce | rounding | mask deriving DecidableEq
instance : Fintype Row := ⟨{.digits, .nonce, .rounding, .mask}, fun x => by cases x <;> simp⟩
/-- A vector of 1,280 values as a row of 1,536 values, with zeros at the end. -/
def toRow (v : Vec 5 Fq) : Vec 6 Fq := fun k => if h : k.val < 5 * 256 then v ⟨k.val, h⟩ else 0
/-- The first 1,280 values of a row. -/
def ofRow (v : Vec 6 Fq) : Vec 5 Fq := fun i => v (Fin.castLE (by norm_num) i)
/-- The challenge that a row reads: only the nonce row reads the key, so the challenge is zero on the others. -/
def rowChal (row : Row) (c : Fin 256 → ℤ) : Fin 256 → ℤ := if row = .nonce then c else 0
/-- A tag: `r` elements of `ℤ/q`. The design takes `r = 6`. -/
abbrev Tag (r : ℕ) := Fin r → Fq
/-- A checker's key on rows: an `r × 1536` matrix. -/
abbrev Key (r : ℕ) := Fin r → Vec 6 Fq
/-- `K x`. -/
def mac {r : ℕ} (K : Key r) (x : Vec 6 Fq) : Tag r := fun l => ∑ k, K l k * x k
/-- `K' (tᵢ)_{i ∈ S}`: the coordinator's second key, on the tag shares that a signer sends for the signers of `S`. -/
def macTags {N r : ℕ} (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (t : Fin N → Tag r) : Tag r :=
  fun l => ∑ i ∈ S, ∑ l', K' l i l' * t i l'
/-- `∑ₖ cₖ Uₖ`. -/
def combine {r : ℕ} (c : Fin 256 → ℤ) (U : Fin 256 → Tag r) : Tag r := ∑ k, c k • U k
/-- What a signer deals or sends for one row: a share of the row, a tag share for each signer, and a tag for the
coordinator. -/
abbrev Msg (N r : ℕ) := Vec 6 Fq × (Fin N → Tag r) × Tag r

/-! ## The coins of a batch and its public values -/

/-- A signer's coins for a batch. It deals a key mask `ρ` with tag shares on the product of `ρ` with each monomial, and its
checker's seed gives a key and pads for those tags. -/
structure SignerBatch (N r : ℕ) where
  (rho : Vec 5 Fq) (keyTags : Fin 256 → (Fin N → Tag r) × Tag r) (key : Key r) (keyPads : Fin 256 → Tag r)
/-- The coordinator's coins for a batch, from its checker's seed: its two keys, and pads for each signer's key tags. -/
structure CoordBatch (N r : ℕ) where
  (key : Key r) (tagKey : Fin r → Fin N → Tag r) (keyPads : Fin N → Fin 256 → Tag r)
/-- A signer's coins for one attempt. It deals a mask and tag shares for each row, and its checker's seed gives a pad for
each row. -/
structure SignerAtt (N r : ℕ) where
  (dealt : Row → Msg N r) (pads : Row → Tag r)
/-- The coordinator's pads for one attempt, one for each signer and row. -/
abbrev CoordAtt (N r : ℕ) := Fin N → Row → Tag r
/-- Uniform coins of all signers for a batch. -/
def SignerBatch.draw (N r : ℕ) : PMF (Fin N → SignerBatch N r) := do
  let rho ← unif (Fin N → Vec 5 Fq); let tags ← unif (Fin N → Fin 256 → (Fin N → Tag r) × Tag r)
  let key ← unif (Fin N → Key r); let pads ← unif (Fin N → Fin 256 → Tag r)
  pure fun j => ⟨rho j, tags j, key j, pads j⟩
/-- Uniform coins of the coordinator for a batch. -/
def CoordBatch.draw (N r : ℕ) : PMF (CoordBatch N r) := do
  pure ⟨← unif (Key r), ← unif (Fin r → Fin N → Tag r), ← unif (Fin N → Fin 256 → Tag r)⟩
/-- Uniform coins of all signers for an attempt. -/
def SignerAtt.draw (N r : ℕ) : PMF (Fin N → SignerAtt N r) := do
  let dealt ← unif (Fin N → Row → Msg N r); let pads ← unif (Fin N → Row → Tag r)
  pure fun j => ⟨dealt j, pads j⟩
/-- The public values of a batch: each signer's loaded share `δⱼ = Sⱼ - ρⱼ`, and the corrections of the key tags, for each
signer as a checker and for the coordinator on each signer. -/
structure BatchPub (N r : ℕ) where
  (delta : Fin N → Vec 5 Fq) (keyCorr : Fin N → Fin 256 → Tag r) (keyCorr0 : Fin N → Fin 256 → Tag r)
/-- The public values of an attempt: the hand-off `Δ = X - ∑ⱼ Rⱼ` of each row, and the corrections of its tags. -/
structure AttPub (N r : ℕ) where
  (handed : Row → Vec 6 Fq) (corr : Fin N → Row → Tag r) (corr0 : Fin N → Row → Tag r)
/-- The true public values of a batch for the signers `S` with the key shares `share` (zero outside `S`). Write `ρ = ∑ⱼ λⱼ ρⱼ`
and `ρ⁽ᵏ⁾` for its product with the `k`-th monomial. The `k`-th correction for signer `i` is `Kᵢ ρ⁽ᵏ⁾ + πᵢₖ - ∑ⱼ τⱼᵢₖ`, with
`π` the pad and `τ` the tag shares, and the coordinator's on signer `j` is `K₀ (λⱼ ρⱼ)⁽ᵏ⁾ + K₀' (τⱼᵢₖ)ᵢ + π₀ⱼₖ - τⱼ₀ₖ`. -/
def loadPub {N r : ℕ} (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (share : Fin N → Vec 5 Fq) :
    BatchPub N r where
  delta j := if j ∈ S then share j - (sg j).rho else 0
  keyCorr i k := if i ∈ S then mac (sg i).key (toRow (scale (Pi.single k 1) (∑ j ∈ S, weight S j • (sg j).rho))) +
    (sg i).keyPads k - ∑ j ∈ S, ((sg j).keyTags k).1 i else 0
  keyCorr0 j k := if j ∈ S then mac co.key (toRow (scale (Pi.single k 1) (weight S j • (sg j).rho))) +
    macTags co.tagKey S ((sg j).keyTags k).1 + co.keyPads j k - ((sg j).keyTags k).2 else 0

/-! ## The state of a run -/

/-- A binding, signed in round 0: the formatted message `M'` (not its `μ`), a counter, and the first index of an attempt that
it may use. -/
structure Binding where (msg : Bytes) (counter first : ℕ)
/-- A signed statement. Batches and attempts are counted from 0. -/
inductive Stmt (N r : ℕ)
  /-- Signer `j`'s message for a row, under the challenge `c`. The coordinator checks it. -/
  | share (b a : ℕ) (row : Row) (c : Fin 256 → ℤ) (j : Fin N) (m : Msg N r)
  /-- The coordinator's sum of a row for signer `i`, under the challenge `c`, with the sum of the tag shares for `i`. Signer `i`
  checks it. -/
  | sum (b a : ℕ) (row : Row) (c : Fin 256 → ℤ) (i : Fin N) (M : Vec 6 Fq) (tag : Tag r)
/-- A party: a holder, or `none` for the coordinator of the statement's batch. -/
abbrev Party (N : ℕ) := Option (Fin N)
/-- Who signs a statement. -/
def Stmt.author {N r : ℕ} : Stmt N r → Party N
  | .share _ _ _ _ j _ => some j
  | .sum .. => none
/-- The batch that a statement names. -/
def Stmt.batch {N r : ℕ} : Stmt N r → ℕ
  | .share b .. => b
  | .sum b .. => b
/-- An attempt: its `D`, coins and public values; the binding under which an honest coordinator started it; for each honest
signer the binding of its round 1, the messages that it signed and the sums that it accepted; and the messages that an
honest coordinator accepted. -/
structure Attempt (N r : ℕ) where
  (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (pub : AttPub N r)
  (started : Option Binding) (under : Fin N → Option Binding)
  (sent : Fin N → Row → Option (Msg N r)) (took : Fin N → Row → Option (Vec 6 Fq)) (got : Fin N → Row → Option (Msg N r))
/-- A batch: its signers, whether its coordinator is honest, coins, public values and attempts; the bindings that an honest
coordinator requested, newest first; for each honest signer its bindings, newest first, and an index above all attempts
that it has spent; and for each honest checker that dropped the batch the statement that it published with its seed. -/
structure Batch (N r : ℕ) where
  (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (pub : BatchPub N r)
  (attempts : List (Attempt N r)) (requests : List Binding) (bindings : Fin N → List Binding) (top : Fin N → ℕ)
  (cert : Party N → Option (Stmt N r))
/-- The batches in order of creation. -/
abbrev State (N r : ℕ) := List (Batch N r)
/-- Attempt `a` of batch `b`, with its batch. -/
def find {N r : ℕ} (st : State N r) (b a : ℕ) : Option (Batch N r × Attempt N r) :=
  st[b]?.bind fun B => B.attempts[a]?.map (B, ·)
/-- Stores attempt `a` in its batch. -/
def Batch.put {N r : ℕ} (B : Batch N r) (a : ℕ) (t : Attempt N r) : Batch N r := { B with attempts := B.attempts.set a t }
/-- The true public values of an attempt with the rows `X` (zero outside the batch's signers): `Δ = X - ∑ⱼ Rⱼ`, the correction
`Kᵢ X + πᵢ - ∑ⱼ τⱼᵢ` for signer `i`, and the coordinator's `K₀ Rⱼ + K₀' (τⱼᵢ)ᵢ + π₀ⱼ - τⱼ₀` on signer `j`. -/
def attPub {N r : ℕ} (B : Batch N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) : AttPub N r where
  handed row := X row - ∑ j ∈ B.S, ((sg j).dealt row).1
  corr i row := if i ∈ B.S then mac (B.sg i).key (X row) + (sg i).pads row - ∑ j ∈ B.S, ((sg j).dealt row).2.1 i else 0
  corr0 j row := if j ∈ B.S then mac B.co.key ((sg j).dealt row).1 + macTags B.co.tagKey B.S ((sg j).dealt row).2.1 +
    co j row - ((sg j).dealt row).2.2 else 0

/-! ## Messages, tests and the judge -/

/-- What is fixed in a run: the hash, the seed with its matrix, `t`, the threshold and the corrupt holders. -/
structure Setting (N : ℕ) where
  (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (T : ℕ) (C : Finset (Fin N))
variable {N r : ℕ}
/-- `μ` of a formatted message. -/
def Setting.mu (Γ : Setting N) (msg : Bytes) : Bytes := take 64 (Γ.H (take 64 (Γ.H (PK.of Γ.a Γ.t).encode) ++ msg))
/-- The challenge that a binding and a sum of the digits give (zero if one is missing). -/
def Setting.chal (Γ : Setting N) (d : Vec 6 Fq) : Option Binding → Option (Vec 6 Fq) → Fin 256 → ℤ
  | some β, some E => Wrapped.chal Γ.H (Γ.mu β.msg) (highOf d E)
  | _, _ => 0
/-- The view `(w₁, ψ, ψ')` from sums of the first three rows: `ψ' = X₃ + 2 A ψ - 16 c t`. -/
def Setting.view (Γ : Setting N) (d : Vec 6 Fq) (c : Fin 256 → ℤ) (E M₂ M₃ : Vec 6 Fq) : Gyre.Online.View :=
  (highOf d E, ofRow M₂, M₃ + 2 • Γ.a.2.app (ofRow M₂) - 16 • scale c Γ.t)
/-- The signature on `msg` from a view under the challenge `c` and the sum of the mask row, as Gyre's signers form it. -/
def Setting.sign (Γ : Setting N) (msg : Bytes) (c : Fin 256 → ℤ) (v : Gyre.Online.View) (M₄ : Vec 6 Fq) : Bytes × Sig :=
  (msg, Gyre.Online.signature Γ.a.2 Γ.t (take 48 (Γ.H (Γ.mu msg ++ w1Encode v.1))) c v (centred (ofRow M₄)))
/-- The true message of signer `j` for a row under the challenge `c`: what it dealt, with `8 c λⱼ Sⱼ` added to the share and
`8 ∑ₖ cₖ τⱼₖ` to each tag on the nonce row. Its key share is `Sⱼ = δⱼ + ρⱼ`. -/
def message (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) : Msg N r :=
  let c := rowChal row c
  let m := (t.sg j).dealt row
  (m.1 + toRow (8 • scale c (weight B.S j • (B.pub.delta j + (B.sg j).rho))),
    fun i => if i ∈ B.S then m.2.1 i + 8 • combine c fun k => ((B.sg j).keyTags k).1 i else 0,
    m.2.2 + 8 • combine c fun k => ((B.sg j).keyTags k).2)
/-- The tag that the coordinator expects from signer `j` on a share `M` and its tag shares `(tᵢ)ᵢ`:
`K₀ (M - 8 c λⱼ δⱼ) + K₀' (tᵢ)ᵢ + π₀ - g₀ + 8 ∑ₖ cₖ (π₀ₖ - g₀ₖ)`, with the coordinator's pads `π₀` and the corrections `g₀` on
`j`. It reads the coordinator's seed and public values alone. -/
def shareTag (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq)
    (tags : Fin N → Tag r) : Tag r :=
  let c := rowChal row c
  mac B.co.key (M - toRow (8 • scale c (weight B.S j • B.pub.delta j))) + macTags B.co.tagKey B.S tags +
    t.co j row - t.pub.corr0 j row + 8 • combine c (B.co.keyPads j - B.pub.keyCorr0 j)
/-- The tag that signer `i` expects on a sum `M`: `Kᵢ (M - 8 c δ) + πᵢ - gᵢ + 8 ∑ₖ cₖ (πᵢₖ - gᵢₖ)` with `δ = ∑ⱼ λⱼ δⱼ`,
`i`'s pads `πᵢ` and the corrections `gᵢ` for `i`. It reads `i`'s checker's seed and public values alone. -/
def sumTag (B : Batch N r) (t : Attempt N r) (i : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) : Tag r :=
  let c := rowChal row c
  mac (B.sg i).key (M - toRow (8 • scale c (∑ j ∈ B.S, weight B.S j • B.pub.delta j))) + (t.sg i).pads row -
    t.pub.corr i row + 8 • combine c ((B.sg i).keyPads - B.pub.keyCorr i)
/-- The honest coordinator's sum of a row, `Δ + ∑ⱼ Mⱼ` with the sums of tag shares, once it has accepted a message from every
signer. -/
def Attempt.sum (t : Attempt N r) (S : Finset (Fin N)) (row : Row) : Option (Vec 6 Fq × (Fin N → Tag r)) :=
  if ∀ j ∈ S, (t.got j row).isSome then
    some (t.pub.handed row + ∑ j ∈ S, ((t.got j row).getD 0).1, ∑ j ∈ S, ((t.got j row).getD 0).2.1)
  else none
/-- The challenge of honest signer `j`, from its binding and the sum of the digits that it accepted. -/
def Attempt.chalOf (Γ : Setting N) (t : Attempt N r) (j : Fin N) : Fin 256 → ℤ := Γ.chal t.d (t.under j) (t.took j .digits)
/-- The challenge of the honest coordinator. -/
def Attempt.chal0 (Γ : Setting N) (t : Attempt N r) (S : Finset (Fin N)) : Fin 256 → ℤ :=
  Γ.chal t.d t.started ((t.sum S .digits).map Prod.fst)
/-- The honest coordinator's view, once it has the sums of the first three rows. -/
def Attempt.view0 (Γ : Setting N) (t : Attempt N r) (S : Finset (Fin N)) : Option Gyre.Online.View := do
  pure (Γ.view t.d (t.chal0 Γ S) (← t.sum S .digits).1 (← t.sum S .nonce).1 (← t.sum S .rounding).1)
/-- Honest signer `i`'s view, once it has accepted the sums of the first three rows. -/
def Attempt.viewOf (Γ : Setting N) (t : Attempt N r) (i : Fin N) : Option Gyre.Online.View := do
  pure (Γ.view t.d (t.chalOf Γ i) (← t.took i .digits) (← t.took i .nonce) (← t.took i .rounding))
/-- A row is due at the honest coordinator: the digits once it has started the attempt, the next two rows once the digits
are summed, and the mask once its view passes the public test. -/
def Attempt.Due (Γ : Setting N) (t : Attempt N r) (S : Finset (Fin N)) : Row → Prop
  | .digits => t.started.isSome
  | .nonce | .rounding => (t.sum S .digits).isSome
  | .mask => ∃ v, t.view0 Γ S = some v ∧ Passes t.d Γ.t (t.chal0 Γ S) v
/-- The honest coordinator's signature, once it has all four sums. -/
def Attempt.signature (Γ : Setting N) (t : Attempt N r) (S : Finset (Fin N)) : Option (Bytes × Sig) := do
  let β ← t.started; let v ← t.view0 Γ S; let m ← t.sum S .mask
  pure (Γ.sign β.msg (t.chal0 Γ S) v m.1)
/-- Honest signer `i`'s signature, once it has accepted all four sums. -/
def Attempt.output (Γ : Setting N) (t : Attempt N r) (i : Fin N) : Option (Bytes × Sig) := do
  let β ← t.under i; let v ← t.viewOf Γ i; let m ← t.took i .mask
  pure (Γ.sign β.msg (t.chalOf Γ i) v m)
/-- Honest signer `i`'s public test rejects its view. -/
def Attempt.Rejects (Γ : Setting N) (t : Attempt N r) (i : Fin N) : Prop :=
  ∃ v, t.viewOf Γ i = some v ∧ ¬ Passes t.d Γ.t (t.chalOf Γ i) v
/-- The author's signature on a statement is valid. Signatures are ideal: a corrupt author signs anything, and an honest one
has signed exactly what it sent. -/
def Valid (Γ : Setting N) (st : State N r) : Stmt N r → Prop
  | .share b a row c j m => j ∈ Γ.C ∨ ∃ B t, find st b a = some (B, t) ∧ t.sent j row = some m ∧
      c = rowChal row (t.chalOf Γ j)
  | .sum b a row c i M tag => ∀ B t, find st b a = some (B, t) → B.honest = true →
      ∃ tags, t.sum B.S row = some (M, tags) ∧ tag = tags i ∧ c = rowChal row (t.chal0 Γ B.S)
/-- The statement fails its checker's test, under the seed to which that checker is bound. -/
def Fails (st : State N r) : Stmt N r → Prop
  | .share b a row c j m => ∃ B t, find st b a = some (B, t) ∧ j ∈ B.S ∧ m.2.2 ≠ shareTag B t j row c m.1 m.2.1
  | .sum b a row c i M tag => ∃ B t, find st b a = some (B, t) ∧ i ∈ B.S ∧ tag ≠ sumTag B t i row c M
/-- **The judge.** A certificate is a signed statement with its checker's seed. The commitment to the seed, the digests and
the signatures are ideal, so the judge reads the state of the game: the one seed that the batch recorded, `S`, the corrections
and each `δⱼ` for the test, and what honest parties sent for the signature. It names the author if the signature is valid
and the test fails. A corrupt author's signature is valid on every statement, also on one that it never sent. -/
def judge (Γ : Setting N) (st : State N r) (x : Stmt N r) : Option (Party N) :=
  if Valid Γ st x ∧ Fails st x then some x.author else none

/-! ## The parties -/

/-- What the adversary asks. In each ask the game reads only the coins of corrupt parties, and a message or a sum only if its
sender is corrupt. Such a message or sum counts as signed under its checker's own challenge. -/
inductive Ask (N r : ℕ)
  /-- A new batch for the signers `S`, with an honest coordinator or not, and the coins of the corrupt parties. It is refused
  unless `S` has `T` members. -/
  | batch (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
  /-- A new attempt in batch `b` after the opened value `D`, with the coins of the corrupt parties. It is refused once a signer
  has signed a binding in the batch. -/
  | prepare (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
  /-- Round 0: the honest coordinator of batch `b` requests the binding `β`. It does so only with a counter above those of
  its earlier requests and a first index above every attempt that it has started. -/
  | request (b : ℕ) (β : Binding)
  /-- Round 0: honest signer `j` signs a binding. -/
  | bind (b : ℕ) (j : Fin N) (β : Binding)
  /-- The honest coordinator starts attempt `a` under its latest request, once all signers have signed it. -/
  | start (b a : ℕ) (β : Binding)
  /-- Round 1: honest signer `j` spends attempt `a` and sends its message for the digits. -/
  | first (b a : ℕ) (j : Fin N)
  /-- Round 2: honest signer `i` receives the sum of the digits with its tag. -/
  | second (b a : ℕ) (i : Fin N) (s₁ : Vec 6 Fq × Tag r)
  /-- Round 3: honest signer `i` receives the sums of the next two rows with their tags. -/
  | third (b a : ℕ) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r)
  /-- Round 4: honest signer `i` receives the sum of the mask row with its tag. -/
  | fourth (b a : ℕ) (i : Fin N) (s₄ : Vec 6 Fq × Tag r)
  /-- The honest coordinator receives signer `j`'s message for a row. -/
  | deliver (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r)
/-- What a step shows. -/
inductive Step (N r : ℕ)
  /-- The party does nothing. -/
  | nothing
  /-- The party takes the request, the binding or the message. -/
  | taken
  /-- The signer sends these messages. -/
  | sends (ms : List (Msg N r))
  /-- The signer's tests of tags pass, and the public test rejects the attempt. -/
  | rejects
  /-- The signer's test of the mask sum passes, and it outputs this signature. -/
  | outputs (x : Bytes × Sig)
  /-- The signer drops the batch and opens its checker's seed: its key, and its pads for the batch and for each attempt. -/
  | opens (key : Key r) (keyPads : Fin 256 → Tag r) (pads : List (Row → Tag r))
  /-- The coordinator drops the batch and opens its seed. -/
  | opens0 (co : CoordBatch N r) (pads : List (CoordAtt N r))
/-- The answer to each ask: public values for a new batch or attempt, and else what the step shows. -/
abbrev Ask.Reply : Ask N r → Type
  | .batch .. => Option (BatchPub N r)
  | .prepare .. => Option (AttPub N r)
  | .request .. | .bind .. | .start .. | .first .. | .second .. | .third .. | .fourth .. | .deliver .. => Step N r
/-- The asks that make a batch. -/
def Ask.isBatch : Ask N r → Bool
  | .batch .. => true
  | _ => false
/-- The asks that prepare an attempt. -/
def Ask.isPrepare : Ask N r → Bool
  | .prepare .. => true
  | _ => false
/-- The four places where the parties meet secrets, with a state `σ` of their own. An attempt is named by its batch and index.
The game fills them with the true values (`trueEngine`), and the reduction fills them with no secret (`simEngine`). -/
structure Engine (Q : Type) (R : Q → Type) (N r : ℕ) (σ : Type) where
  /-- The public values of a new batch. -/
  load : Finset (Fin N) → (Fin N → SignerBatch N r) → CoordBatch N r → Prog Q R (BatchPub N r)
  /-- The public values of a new attempt after `D`. -/
  prepare : ℕ × ℕ → Batch N r → Vec 6 Fq → (Fin N → SignerAtt N r) → CoordAtt N r → σ → Prog Q R (AttPub N r × σ)
  /-- What an honest signer sends for a row, on a message and under a challenge. -/
  send : ℕ × ℕ → Batch N r → Attempt N r → Fin N → Row → Bytes → (Fin 256 → ℤ) → σ → Prog Q R (Msg N r × σ)
  /-- A further condition under which an honest signer accepts a sum. -/
  accepts : ℕ × ℕ → Row → Vec 6 Fq → σ → Prop
/-- Every honest signer of the batch has signed the binding. The adversary signs for the corrupt ones. -/
def Batch.Bound (B : Batch N r) (Γ : Setting N) (β : Binding) : Prop := ∀ j ∈ B.S \ Γ.C, β ∈ B.bindings j
/-- The sum that signer `i` receives: the honest coordinator's, once it has it, or what a corrupt coordinator names. -/
def received (B : Batch N r) (t : Attempt N r) (row : Row) (i : Fin N) (named : Vec 6 Fq × Tag r) :
    Option (Vec 6 Fq × Tag r) :=
  if B.honest then (t.sum B.S row).map fun s => (s.1, s.2 i) else some named
/-- Records a signed message. -/
def Attempt.send (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r) : Attempt N r :=
  { t with sent := update t.sent j (update (t.sent j) row (some m)) }
/-- Records an accepted sum. -/
def Attempt.take (t : Attempt N r) (i : Fin N) (row : Row) (M : Vec 6 Fq) : Attempt N r :=
  { t with took := update t.took i (update (t.took i) row (some M)) }
/-- Signer `i` drops batch `b`: it publishes the statement `x` and opens its checker's seed. -/
def drop (st : State N r) (b : ℕ) (B : Batch N r) (i : Fin N) (x : Stmt N r) : Step N r × State N r :=
  (.opens (B.sg i).key (B.sg i).keyPads (B.attempts.map fun t => (t.sg i).pads),
    st.set b { B with cert := update B.cert (some i) (some x) })

section Host
variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
  (E : Engine Q R N r σ)
/-- The ideal preprocessing, the honest signers and each honest coordinator, as one host. -/
def parties : (x : Q₀ ⊕ Ask N r) → State N r × σ → Prog Q R (Two R₀ Ask.Reply x × (State N r × σ))
  | .inl y, z => (·, z) <$> up y
  | .inr (.batch S honest sg co), z => if S.card ≠ Γ.T then pure (none, z) else do
      let sg₀ ← sample (SignerBatch.draw N r); let co₀ ← sample (CoordBatch.draw N r)
      let sg := fun j => if j ∈ Γ.C then sg j else sg₀ j
      let co := if honest then co₀ else co
      let pub ← E.load S sg co
      pure (some pub, z.1 ++ [⟨S, honest, sg, co, pub, [], [], fun _ => [], 0, fun _ => none⟩], z.2)
  | .inr (.prepare b d sg co), z =>
    match z.1[b]? with
    | some B => if ∀ j, B.bindings j = [] then do
        let sg₀ ← sample (SignerAtt.draw N r); let co₀ ← sample (unif (CoordAtt N r))
        let sg := fun j => if j ∈ Γ.C then sg j else sg₀ j
        let co := if B.honest then co₀ else co
        let (pub, e) ← E.prepare (b, B.attempts.length) B d sg co z.2
        let t : Attempt N r := ⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩
        pure (some pub, z.1.set b { B with attempts := B.attempts ++ [t] }, e)
      else pure (none, z)
    | none => pure (none, z)
  | .inr (.request b β), z =>
    match z.1[b]? with
    | some B =>
      if B.honest ∧ B.cert none = none ∧ (∀ β' ∈ B.requests, β'.counter < β.counter) ∧
          ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first then
        pure (.taken, z.1.set b { B with requests := β :: B.requests }, z.2)
      else pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.bind b j β), z =>
    match z.1[b]? with
    | some B =>
      if j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ (B.honest → β ∈ B.requests) ∧
          (∀ β' ∈ B.bindings j, β'.counter < β.counter) ∧ B.top j ≤ β.first then
        pure (.taken, z.1.set b { B with bindings := update B.bindings j (β :: B.bindings j) }, z.2)
      else pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.start b a β), z =>
    match find z.1 b a with
    | some (B, t) => if B.honest ∧ B.cert none = none ∧ t.started = none ∧ B.requests.head? = some β ∧ B.Bound Γ β ∧
          β.first ≤ a then
        pure (.taken, z.1.set b (B.put a { t with started := some β }), z.2)
      else pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.first b a j), z =>
    match find z.1 b a with
    | some (B, t) =>
      match (B.bindings j).head? with
      | some β => if j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧ B.Bound Γ β ∧
            (B.honest → t.started = some β) then do
          let (m, e) ← E.send (b, a) B t j .digits β.msg 0 z.2
          let t := { t.send j .digits m with under := update t.under j (some β) }
          pure (.sends [m], z.1.set b { B.put a t with top := update B.top j (max (B.top j) (a + 1)) }, e)
        else pure (.nothing, z)
      | none => pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.second b a i s₁), z =>
    match find z.1 b a with
    | some (B, t) =>
      match t.under i, received B t .digits i s₁ with
      | some β, some s₁ => if B.cert (some i) = none ∧ t.took i .digits = none then
          if s₁.2 = sumTag B t i .digits 0 s₁.1 ∧ E.accepts (b, a) .digits s₁.1 z.2 then do
            let t := t.take i .digits s₁.1
            let c := t.chalOf Γ i
            let (m₂, e) ← E.send (b, a) B t i .nonce β.msg c z.2
            let (m₃, e) ← E.send (b, a) B (t.send i .nonce m₂) i .rounding β.msg c e
            pure (.sends [m₂, m₃], z.1.set b (B.put a ((t.send i .nonce m₂).send i .rounding m₃)), e)
          else let o := drop z.1 b B i (.sum b a .digits 0 i s₁.1 s₁.2); pure (o.1, o.2, z.2)
        else pure (.nothing, z)
      | _, _ => pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.third b a i s₂ s₃), z =>
    match find z.1 b a with
    | some (B, t) =>
      match t.under i, t.took i .digits, received B t .nonce i s₂, received B t .rounding i s₃ with
      | some β, some E₁, some s₂, some s₃ => if B.cert (some i) = none ∧ t.took i .nonce = none then
          let c := t.chalOf Γ i
          if s₂.2 = sumTag B t i .nonce c s₂.1 ∧ s₃.2 = sumTag B t i .rounding c s₃.1 ∧
              E.accepts (b, a) .nonce s₂.1 z.2 ∧ E.accepts (b, a) .rounding s₃.1 z.2 then
            let t := (t.take i .nonce s₂.1).take i .rounding s₃.1
            if Passes t.d Γ.t c (Γ.view t.d c E₁ s₂.1 s₃.1) then do
              let (m₄, e) ← E.send (b, a) B t i .mask β.msg c z.2
              pure (.sends [m₄], z.1.set b (B.put a (t.send i .mask m₄)), e)
            else pure (.rejects, z.1.set b (B.put a t), z.2)
          else
            let o := drop z.1 b B i (if s₂.2 = sumTag B t i .nonce c s₂.1 then .sum b a .rounding 0 i s₃.1 s₃.2
              else .sum b a .nonce c i s₂.1 s₂.2)
            pure (o.1, o.2, z.2)
        else pure (.nothing, z)
      | _, _, _, _ => pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.fourth b a i s₄), z =>
    match find z.1 b a with
    | some (B, t) =>
      match t.under i, t.sent i .mask, t.viewOf Γ i, received B t .mask i s₄ with
      | some β, some _, some v, some s₄ => if B.cert (some i) = none ∧ t.took i .mask = none then
          if s₄.2 = sumTag B t i .mask 0 s₄.1 ∧ E.accepts (b, a) .mask s₄.1 z.2 then
            pure (.outputs (Γ.sign β.msg (t.chalOf Γ i) v s₄.1), z.1.set b (B.put a (t.take i .mask s₄.1)), z.2)
          else let o := drop z.1 b B i (.sum b a .mask 0 i s₄.1 s₄.2); pure (o.1, o.2, z.2)
        else pure (.nothing, z)
      | _, _, _, _ => pure (.nothing, z)
    | none => pure (.nothing, z)
  | .inr (.deliver b a row j m), z =>
    match find z.1 b a with
    | some (B, t) =>
      let c := rowChal row (t.chal0 Γ B.S)
      match (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = c then t.sent j row else none) with
      | some m => if B.honest ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none then
          if m.2.2 = shareTag B t j row c m.1 m.2.1 then
            pure (.taken, z.1.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), z.2)
          else pure (.opens0 B.co (B.attempts.map (·.co)),
            z.1.set b { B with cert := update B.cert none (some (.share b a row c j m)) }, z.2)
        else pure (.nothing, z)
      | none => pure (.nothing, z)
    | none => pure (.nothing, z)
end Host

/-! ## The game -/

/-- The hidden rows of each attempt, by batch and index. -/
abbrev Hidden := ℕ × ℕ → Row → Vec 6 Fq
/-- The true preprocessing, for the matrix `A` and the holders' shares of `s₁`. An attempt draws `ξ`, `u` and its masks as in
`GyreHelped.attempt`, an honest signer sends its true message, and it accepts every sum whose tag passes. -/
def trueEngine {Q : Type} {R : Q → Type} (A : Mat) (share : Fin N → Vec 5 Fq) : Engine Q R N r Hidden where
  load S sg co := pure (loadPub S sg co share)
  prepare id B d sg co X := do
    let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16))); let e ← sample maskKey
    let x := scaled A xi (image A e) u
    let rows : Row → Vec 6 Fq
      | .digits => digits d (rounded d x u)
      | .nonce => toRow xi
      | .rounding => x - 2 • A.app xi
      | .mask => toRow (modq e.1)
    pure (attPub B sg co rows, update X id rows)
  send _ B t j row _ c X := pure (message B t j row c, X)
  accepts _ _ _ _ := True

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The world of fixed functions `H` and ExpandA. -/
abbrev W : World := .plain H expandA
/-- An adversary in two stages. Having seen the matrix's seed, the matrix `A` and `t`, it names the corrupt holders.
Shown their shares of `s₁`, it runs the network, and outputs a message and a signature. -/
structure Forger (N r : ℕ) where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → (W H expandA).Prog (Finset (Fin N) × σ))
  (rest : σ → (Fin N → Option (Vec 5 Fq)) →
    Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
variable {H expandA}
/-- The adversary makes at most `nb` batches and prepares at most `n` attempts. -/
def Forger.Bounds (F : Forger H expandA N r) (nb n : ℕ) : Prop :=
  ∀ x held, (F.rest x held).Calls (Sum.elim (fun _ => false) Ask.isBatch) nb ∧
    (F.rest x held).Calls (Sum.elim (fun _ => false) Ask.isPrepare) n
/-- The end of a run: the setting, the key, the holders' shares of `s₁`, the adversary's output, the state and the hidden
rows. -/
structure Final (N r : ℕ) where
  (Γ : Setting N) (s : Pair) (share : Fin N → Vec 5 Fq) (out : Bytes × Sig) (st : State N r) (X : Hidden)
/-- A run under a key with the distribution of FIPS 204, shared by a uniform polynomial of degree `T - 1`, and the event
`goal` at its end. An adversary that names `T` or more corrupt holders reaches no goal. The adversary stops when it likes,
from what it sees, so the end of a run is any time that it chooses. -/
def play (T : ℕ) (F : Forger H expandA N r) (goal : Final N r → Prop) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s
  let (C, x) ← F.first (a, t)
  if T ≤ C.card then pure False else do
    let coef ← sample (unif (Fin (T - 1) → Vec 5 Fq))
    let share : Fin N → Vec 5 Fq := shamir (modq s.1) coef
    let Γ : Setting N := ⟨H, a, t, T, C⟩
    let (out, st, X) ← (F.rest x fun j => if j ∈ C then some (share j) else none).serve
      (parties (fun y => call y) Γ (trueEngine a.2 share)) ([], 0)
    pure (goal ⟨Γ, s, share, out, st, X⟩)
end Game

namespace Final
variable (f : Final N r)
/-- The stock verifier accepts the signature on the message. -/
def Verifies (x : Bytes × Sig) : Prop := law (accepts (fixedHash f.Γ.H) 55 (PK.of f.Γ.a f.Γ.t) x.1 x.2) = PMF.pure True
/-- A message is signed once every honest signer of some batch has signed one binding on it. -/
def Signed (msg : Bytes) : Prop := ∃ B ∈ f.st, ∃ β : Binding, β.msg = msg ∧ B.Bound f.Γ β
/-- The adversary forges: the stock verifier accepts its signature on a message that is not signed. -/
def Forged : Prop := f.Verifies f.out ∧ ¬ f.Signed f.out.1
/-- Some certificate names an honest holder. -/
def FramesHolder : Prop := ∃ x j, j ∉ f.Γ.C ∧ judge f.Γ f.st x = some (some j)
/-- Some certificate names the coordinator of a batch whose coordinator is honest. -/
def FramesCoord : Prop := ∃ x B, f.st[x.batch]? = some B ∧ B.honest = true ∧ judge f.Γ f.st x = some none
/-- The true sum of a row under the challenge `c`: the hidden row, which on the nonce row is `ψ = ξ + 8 c s₁`. -/
def truth (b a : ℕ) (row : Row) (c : Fin 256 → ℤ) : Vec 6 Fq := f.X (b, a) row + toRow (8 • scale (rowChal row c) (modq f.s.1))
/-- The ask `x`, made next, makes the party show `o`. -/
def Shows (x : Ask N r) (o : x.Reply → Prop) : Prop :=
  ∀ y ∈ (law (parties (R₀ := fun _ : Empty => Unit) (fun y => call y) f.Γ (trueEngine f.Γ.a.2 f.share) (.inr x)
    (f.st, f.X))).support, o y.1
/-- The ask `x`, made next, makes the party show `o` and makes the checker `v` of batch `b` publish the statement `s`, on which
the judge names `p`. -/
def Certifies (x : Ask N r) (o : x.Reply) (b : ℕ) (v : Party N) (s : Stmt N r) (p : Party N) : Prop :=
  ∀ y ∈ (law (parties (R₀ := fun _ : Empty => Unit) (fun y => call y) f.Γ (trueEngine f.Γ.a.2 f.share) (.inr x)
    (f.st, f.X))).support, y.1 = o ∧ ∃ B, y.2.1[b]? = some B ∧ B.cert v = some s ∧ judge f.Γ y.2.1 s = some p
/-- Each statement that an honest checker published is a certificate against its author. -/
def Convicts : Prop := ∀ B ∈ f.st, ∀ v x, B.cert v = some x → judge f.Γ f.st x = some x.author
/-- Each sum that an honest signer accepted is true. -/
def TookTrue : Prop := ∀ b a B t, find f.st b a = some (B, t) → ∀ i row M, t.took i row = some M →
  M = f.truth b a row (t.chalOf f.Γ i)
/-- One attempt of a batch whose coordinator is honest is in good order. Each message that the coordinator took is the true
one on the share and on the tag shares for the signers, and each of its sums is true. Once started, the attempt is signed,
rejected by the public test, closed by the coordinator's certificate, superseded by a newer request of the coordinator, or
waiting for a message that a signer owes; that one of these holds follows from the definitions, even without the third and
fourth case. Its signature verifies. An honest signer that owes a message sends it when asked, whatever else the ask names
(in round 1, unless the attempt is superseded), and the coordinator takes it unless it has closed the batch. -/
def InOrder (b a : ℕ) (B : Batch N r) (t : Attempt N r) : Prop :=
  let c := t.chal0 f.Γ B.S
  (∀ j row m, t.got j row = some m →
    m.1 = (message B t j row c).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row c).2.1 i) ∧
  (∀ row M tags, t.sum B.S row = some (M, tags) → M = f.truth b a row c) ∧
  (t.started.isSome → (t.signature f.Γ B.S).isSome ∨ (∃ v, t.view0 f.Γ B.S = some v ∧ ¬ Passes t.d f.Γ.t c v) ∨
    (B.cert none).isSome ∨ t.started ≠ B.requests.head? ∨ ∃ j ∈ B.S, ∃ row, t.Due f.Γ B.S row ∧ t.got j row = none) ∧
  (∀ x, t.signature f.Γ B.S = some x → f.Verifies x) ∧
  ∀ i ∈ B.S \ f.Γ.C,
    (∀ β, t.started = some β → B.requests.head? = some β → β ∈ B.bindings i → t.sent i .digits = none →
      f.Shows (.first b a i) fun o => ∃ ms, o = .sends ms) ∧
    (t.Due f.Γ B.S .nonce → t.sent i .nonce = none → ∀ s, f.Shows (.second b a i s) fun o => ∃ ms, o = .sends ms) ∧
    (t.Due f.Γ B.S .mask → t.sent i .mask = none → ∀ s s', f.Shows (.third b a i s s') fun o => ∃ ms, o = .sends ms) ∧
    ((t.sum B.S .mask).isSome → t.took i .mask = none → ∀ s, f.Shows (.fourth b a i s) fun o => ∃ x, o = .outputs x) ∧
    ∀ row, t.Due f.Γ B.S row → (t.sent i row).isSome → t.got i row = none → B.cert none = none →
      ∀ m, f.Shows (.deliver b a row i m) (· = .taken)
/-- All is in good order in each batch whose coordinator is honest: no honest signer has dropped it, each certificate of the
coordinator names a corrupt holder, an honest signer binds the coordinator's latest request when asked, and each attempt is
in good order. -/
def Good : Prop :=
  ∀ b B, f.st[b]? = some B → B.honest = true →
    (∀ i, B.cert (some i) = none) ∧ (∀ x, B.cert none = some x → ∃ j ∈ f.Γ.C, judge f.Γ f.st x = some (some j)) ∧
    (∀ i ∈ B.S \ f.Γ.C, ∀ β, B.requests.head? = some β → β ∉ B.bindings i → f.Shows (.bind b i β) (· = .taken)) ∧
    ∀ a t, B.attempts[a]? = some t → f.InOrder b a B t
/-- Under any coordinator, each honest signer ends each attempt that it has spent with a signature that verifies, rejected by
its public test, with a certificate, or waiting for a sum. A corrupt coordinator owes that sum; an honest one is waiting for
the signers' messages, or has closed the batch or superseded the attempt. That one of the last three holds follows from the
definitions, so the content is that the signature verifies. A signer that dropped the batch also counts as waiting, so that
it then holds a certificate is `FalseSumCertifies`. -/
def Ends : Prop := ∀ b a B t, find f.st b a = some (B, t) → ∀ i ∈ B.S \ f.Γ.C, (t.under i).isSome →
  (∃ x, t.output f.Γ i = some x ∧ f.Verifies x) ∨ t.Rejects f.Γ i ∨ (B.cert (some i)).isSome ∨
    ∃ row, (t.sent i row).isSome ∧ t.took i row = none
end Final

/-! ## The reduction -/

/-- What the reduction keeps: the counts of wrapped nonces and of wrapped attempts, their indices for each attempt here, and
the rows that the wrapped game has shown. -/
structure Kept where
  (nonces attempts : ℕ) (nonceOf attemptOf : ℕ × ℕ → ℕ) (opened : ℕ × ℕ → Row → Option (Vec 6 Fq))

section Reduction
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The answers to the reduction's calls: those of the world, and those of the wrapped game. -/
abbrev Below := Two (W H expandA).R (Wrapped.Prep.Ask.Reply (P := prep))
/-- What the reduction learns when the last honest message of a row is due. On the digits it starts the wrapped attempt on the
message and reads `w₁`. On the nonce row it opens that attempt and reads `ψ`, `ψ'` and, on a pass, `m`. -/
def learn (Γ : Setting N) (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (k : Kept) :
    Row → Prog ((W H expandA).Q ⊕ prep.Ask) (Below H expandA) Kept
  | .digits => do
    match ← call (R := Below H expandA) (Sum.inr (.attempt (k.nonceOf id) () msg)) with
    | some w1 => pure { k with
        attempts := k.attempts + 1, attemptOf := update k.attemptOf id k.attempts,
        opened := update k.opened id (update (k.opened id) .digits (some (digits d w1))) }
    | none => pure k
  | .nonce => do
    match ← call (R := Below H expandA) (Sum.inr (.reveal (k.attemptOf id))) with
    | some ((psi, psi'), m) => pure { k with opened := update k.opened id fun
        | .digits => k.opened id .digits
        | .nonce => some (toRow psi)
        | .rounding => some (psi' - 2 • Γ.a.2.app psi + 16 • scale c Γ.t)
        | .mask => m.map fun m => toRow (modq m) }
    | none => pure k
  | _ => pure k
/-- The preprocessing with no secret, where `held` gives the corrupt holders' shares of `s₁`.
* Public values are uniform, apart from those that the coins of corrupt signers and of the coordinator fix.
* An honest message that is not the last of its row has a uniform share and uniform tag shares. The last one makes the sum of
  the true messages equal to the row that the wrapped game shows, and the sums of tag shares equal to what each signer
  expects. Each carries the tag that the coordinator expects.
* An honest signer accepts only the sum that the wrapped game has shown. -/
def simEngine (Γ : Setting N) (held : Fin N → Vec 5 Fq) :
    Engine ((W H expandA).Q ⊕ prep.Ask) (Below H expandA) N r Kept where
  load S sg co := do
    let P := loadPub S sg co held
    let δ ← sample (unif (Fin N → Vec 5 Fq))
    let g ← sample (unif (Fin N → Fin 256 → Tag r)); let g₀ ← sample (unif (Fin N → Fin 256 → Tag r))
    pure ⟨fun j => if j ∈ S \ Γ.C then δ j else P.delta j, fun i => if i ∈ S then g i else 0,
      fun j => if j ∈ S \ Γ.C then g₀ j else P.keyCorr0 j⟩
  prepare id B d sg co k := do
    let _ ← call (R := Below H expandA) (Sum.inr (.nonce d))
    let P := attPub B sg co 0
    let Δ ← sample (unif (Row → Vec 6 Fq))
    let g ← sample (unif (Fin N → Row → Tag r)); let g₀ ← sample (unif (Fin N → Row → Tag r))
    pure (⟨Δ, fun i => if i ∈ B.S then g i else 0, fun j => if j ∈ B.S \ Γ.C then g₀ j else P.corr0 j⟩,
      { k with nonces := k.nonces + 1, nonceOf := update k.nonceOf id k.nonces })
  send id B t j row msg c k := do
    let others := B.S.erase j
    let ((M, tags), k) ← if ∀ i ∈ others \ Γ.C, (t.sent i row).isSome then do
        let k ← learn H expandA Γ id t.d msg c k row
        let X := (k.opened id row).getD 0
        let other (i : Fin N) : Msg N r := if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0
        pure ((X - t.pub.handed row - ∑ i ∈ others, (other i).1,
          fun v => sumTag B t v row c X - ∑ i ∈ others, (other i).2.1 v), k)
      else do pure (← sample (unif (Vec 6 Fq × (Fin N → Tag r))), k)
    let tags : Fin N → Tag r := fun v => if v ∈ B.S then tags v else 0
    pure ((M, tags, shareTag B t j row c M tags), k)
  accepts id row M k := k.opened id row = some M
variable {H expandA}
/-- The forger of the wrapped game. It runs the adversary once, draws the corrupt holders' shares uniformly, and plays the
parties with `simEngine`. It draws the seeds of the honest checkers itself, and reads neither the key nor a hidden row. -/
def toWrapped (T : ℕ) (F : Forger H expandA N r) : prep.Forger H expandA := fun pk => do
  let (C, x) ← (F.first pk).via fun y => call (R := Below H expandA) (Sum.inl y)
  if T ≤ C.card then pure ([], ⟨[], 0, fun _ => false⟩) else do
    let held ← sample (unif (Fin N → Vec 5 Fq))
    let Γ : Setting N := ⟨H, pk.1, pk.2, T, C⟩
    Prod.fst <$> (F.rest x fun j => if j ∈ C then some (held j) else none).serve
      (parties (fun y => call (R := Below H expandA) (Sum.inl y)) Γ (simEngine H expandA Γ held))
      ([], ⟨0, 0, 0, 0, fun _ _ => none⟩)
end Reduction

/-! ## The claims -/

/-- **Soundness.** No certificate names an honest holder. A certificate names an honest coordinator with chance at most
`q^-r` for each batch: a false message must pass the coordinator's test, and the first failure ends its key. -/
def Soundness : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r), F.Bounds nb n →
  (W H expandA).Pr (play T F Final.FramesHolder) = 0 ∧ (W H expandA).Pr (play T F Final.FramesCoord) ≤ nb / (q : ℝ) ^ r
/-- **Completeness.** In each batch whose coordinator is honest all is in good order (`Final.Good`), but for `q^-r` for each
batch. Under any coordinator, each statement that an honest checker publishes is a certificate against its author, an honest
signer accepts a false sum with chance at most `T q^-r` for each batch, and each honest signer ends each attempt that it
spends as `Final.Ends` says, but for the same chance. That a value which fails a test is published is in the next two
claims. -/
def Completeness : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q →
  (W H expandA).Pr (play T F fun f => ¬ f.Good) ≤ nb / (q : ℝ) ^ r ∧
  (W H expandA).Pr (play T F fun f => ¬ f.Convicts) = 0 ∧
  (W H expandA).Pr (play T F fun f => ¬ f.TookTrue) ≤ nb * T / (q : ℝ) ^ r ∧
  (W H expandA).Pr (play T F fun f => ¬ f.Ends) ≤ nb * T / (q : ℝ) ^ r
/-- **A false sum that a test catches leaves a certificate.** Under a corrupt coordinator, let honest signer `i` have spent an
attempt and not have dropped the batch. If a sum that is due at `i`, signed under `i`'s challenge, comes with a tag that
fails `i`'s test (the digits in round 2, the nonce row or `X₃` in round 3, the mask row in round 4), then `i` opens its seed
and publishes that sum with its tag, and on this statement the judge names the coordinator. In round 3 the statement is the
nonce sum if it fails, and otherwise the sum of `X₃`. This holds in every state. The claim reads the tag alone: how often a
false sum comes with a tag that passes is bounded in `Completeness`, and `FalseSumCaught` joins the two. -/
def FalseSumCertifies : Prop := ∀ (N r : ℕ) (f : Final N r) (b a : ℕ) B t, find f.st b a = some (B, t) → B.honest = false →
  ∀ i ∈ B.S \ f.Γ.C, (t.under i).isSome → B.cert (some i) = none →
  let fails (row : Row) (s : Vec 6 Fq × Tag r) : Prop := s.2 ≠ sumTag B t i row (t.chalOf f.Γ i) s.1
  let seed : Step N r := .opens (B.sg i).key (B.sg i).keyPads (B.attempts.map fun u => (u.sg i).pads)
  let told (row : Row) (s : Vec 6 Fq × Tag r) : Stmt N r := .sum b a row (rowChal row (t.chalOf f.Γ i)) i s.1 s.2
  (∀ s, t.took i .digits = none → fails .digits s → f.Certifies (.second b a i s) seed b (some i) (told .digits s) none) ∧
  (∀ s s', (t.took i .digits).isSome → t.took i .nonce = none →
    (fails .nonce s → f.Certifies (.third b a i s s') seed b (some i) (told .nonce s) none) ∧
    (¬ fails .nonce s → fails .rounding s' → f.Certifies (.third b a i s s') seed b (some i) (told .rounding s') none)) ∧
  (∀ s, (t.sent i .mask).isSome → (t.viewOf f.Γ i).isSome → t.took i .mask = none → fails .mask s →
    f.Certifies (.fourth b a i s) seed b (some i) (told .mask s) none)
/-- **A false message that a test catches leaves a certificate.** Let an honest coordinator not have closed the batch, and
let a row be due from corrupt signer `j`. If `j`'s message, signed under the coordinator's challenge, fails the coordinator's
test, then the coordinator opens its seed and publishes that message under its challenge, and on this statement the judge
names `j`. This holds in every state. -/
def FalseShareCertifies : Prop := ∀ (N r : ℕ) (f : Final N r) (b a : ℕ) B t, find f.st b a = some (B, t) →
  B.honest = true → B.cert none = none → ∀ j ∈ B.S ∩ f.Γ.C, ∀ row m, t.Due f.Γ B.S row → t.got j row = none →
  m.2.2 ≠ shareTag B t j row (t.chal0 f.Γ B.S) m.1 m.2.1 →
  f.Certifies (.deliver b a row j m) (.opens0 B.co (B.attempts.map (·.co))) b none
    (.share b a row (rowChal row (t.chal0 f.Γ B.S)) j m) (some j)
/-- **One message for an attempt.** The honest signers that send round 1 of an attempt do so under one binding. -/
def OneBinding : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T : ℕ) (F : Forger H expandA N r),
  (W H expandA).Pr (play T F fun f => ∃ b a B t i j β β', find f.st b a = some (B, t) ∧ t.under i = some β ∧
    t.under j = some β' ∧ β ≠ β') = 0
/-- **Simulation.** A forger gives a forger of the wrapped game that wins as often, but for `T q^-r` for each batch: the chance
that an honest signer's test passes on a sum that is false, or whose last honest message has not yet been sent. -/
def Simulation : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q →
  (W H expandA).Pr (play T F Final.Forged) ≤ (W H expandA).Pr (prep.game H expandA (toWrapped T F)) + nb * T / (q : ℝ) ^ r
/-- The wrapped forger starts at most one attempt for each prepared attempt. -/
def StartsFew : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → prep.Starts H expandA (toWrapped T F) n
/-- **Unforgeability**, for every function in place of the hash and of ExpandA. A forger with at most `nb` batches and `n`
prepared attempts gives a forger of the stock signer with `L ≥ 6` passes and `t` given. The loss is one term of decision MLWE
at the masks' distribution for each prepared attempt, `n` times Gyre's statistical term (its mean over a uniform matrix is under
`2^-394`; for a fixed ExpandA its size is a premise on that function), `n/2^299` for capped loops and `nb T q^-r`. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n L : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q → 6 ≤ L →
  let W : World := .plain H expandA
  let F' := toWrapped T F
  W.Pr (play T F Final.Forged) ≤ W.euf65 true L (prep.toStock H expandA L F') +
    ∑ τ ∈ range n, W.mlwe maskKey (prep.test H expandA L F' τ) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + nb * T / (q : ℝ) ^ r
/-- **The same onto ML-DSA-65's own MLWE** (rung 2): each MLWE term is one of ML-DSA-65's own instance, for the distinguisher
that adds a fresh widening to its sample. -/
def Unforgeable65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n L : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q → 6 ≤ L →
  let W : World := .plain H expandA
  let F' := toWrapped T F
  W.Pr (play T F Final.Forged) ≤ W.euf65 true L (prep.toStock H expandA L F') +
    ∑ τ ∈ range n, W.mlwe65 (Ladder.widenM widening (prep.test H expandA L F' τ)) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + nb * T / (q : ℝ) ^ r
/-- **One signing call for each prepared attempt.** The reduction to the stock signer asks for at most `n` signatures. -/
def Asks : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n L : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → ∀ pk, (prep.toStock H expandA L (toWrapped T F) pk).Calls Sum.isRight n
end GyreHelped.Blame
