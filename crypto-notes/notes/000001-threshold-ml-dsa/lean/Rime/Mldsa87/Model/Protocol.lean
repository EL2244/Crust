import Rime.Mldsa87.Model.Functions
import Rime.Model.Protocol
/-! # Rime at ML-DSA-87: key generation, recovery and the inner game

This module fixes what a row needs beside its numbers (Setting and World), the inputs of the hash with one constructor
for each tag, the interface of a signing form (Signer), the steps beside the sessions (pieces, Check, Recover, Load
and key generation), and the inner game of the proof. It is Rime.Model.Protocol at the sizes of ML-DSA-87. The masked
and the stamped form run on it.

*Ideal here.* The hash is random on its typed inputs, which stands for SHAKE256 on the framed inputs of the
specification. ExpandA is one random function of ρ. ML-DSA-87 for identity keys, ML-KEM-1024 and F are fixed functions
that enter by named advantages. Identity keys have the format of the group's key, so it is a premise that their own
hashes stay apart from the oracles. In the advantage against identity keys (euf) the forger names rnd, and a message
counts as signed only once a signature is returned. This asks more than EUF-CMA of the hedged signer.
Rime.Mldsa87.Statement.IdentityClaims has the step to the hedged signer for the forgery game of the masked form. With
narrow Gaussian pieces a key has the format of ML-DSA-87 and less security, and it is not a category 5 key.

*What adds power to the adversary.* A failed step of key generation shows it secret values that the checks of that
step read (Run.spill), and a failed Recover shows it the opened box (unboxed). It may use honest seeds on other
descriptions and for other signatures, with an rnd of its choice (Away).

*What takes runs away.* The corrupt set is fixed first, and honest seeds never leak. A step past a cap of the world is
refused. The cap qG counts the runs of one party h, fixed before the game, so at qG = 1 a second start of h is
refused. Key generation runs four checks on zero outputs of the hash that the specification lacks (on the opening, the
pads of images, a padded deal and the box), and a party verifies each signature of its own before it sends it (the
claims assume that a returned signature verifies). The states of sessions lie on links, and the signing form says how
many a link holds. For the masked form, Rime.Mldsa87.Model.Game has the forgery game with one state for each handle,
and Rime.Mldsa87.Statement.Claims ties its weak and released wins to this game. No claim outside the tie Rime.Mldsa87.StampedTie.refines does this for the stamped
form, so its other bounds stand on this game, with its caps, its four checks and one session on each link. The forgery game
has no strong win. -/
open Common.Hop
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games Common

/-- The keyed function F of the specification: a 32-byte key, a purpose, a counter and a 64-byte label give 136 bytes. The
specification takes KMACXOF256. -/
abbrev Prf := Key → (purpose ctr : ℕ) → Dig → Block
/-- The uses of F under one key: key identifiers, nonces, masks, two strings of 48 bytes at the purpose TAG, coins of the
accept test, and pieces. abort is the string at counter 2, which the masked form uses as sd and the stamped form as
the coin of a random abort. seed is the string at counter 3, which the stamped form uses as sd. No two uses read one
block. -/
inductive Use
  | id (ctr : ℕ) (lab : Dig) | nonce (lab : Dig) | mask (m : ℕ) (lab : Dig) | abort (lab : Dig) | seed (lab : Dig)
  | coins (lab : Dig) | piece (lab : Dig)
abbrev Use.Ans : Use → Type
  | id .. => Dig | mask .. => Fin 138 → Block | abort _ | seed _ => Seed | coins _ => Fin 64 → B 8
  | nonce _ | piece _ => Strings
/-- Each use as blocks of F, with the purposes of the specification. A mask under the number m starts at the counter 256
m. -/
def Prf.use (F : Prf) (K : Key) : (u : Use) → u.Ans
  | .id c lab => (F K 1 c lab).cut 0 64
  | .nonce lab => fun i => F K 2 i lab
  | .mask m lab => fun i => F K 3 (256 * m + i) lab
  | .abort lab => (F K 4 2 lab).cut 0 48
  | .seed lab => (F K 4 3 lab).cut 0 48
  | .coins lab => fun i => (F K 5 i lab).cut 0 8
  | .piece lab => fun i => F K 7 i lab

/-- What is fixed beside the row: the corrupt set C, so corruption is static, a party h (honest in every bound on
forgery), the identity scheme, the KEM, F, and five caps. qG caps the runs of key generation of h, qRun the runs in
all, qOff the offers under all keys, and qC and qS the commitments and bound session identifiers under one key. The
three primitives are free, and each bound pays for them by terms of forgery, IND-CCA and PRF advantage. -/
structure World (n : ℕ) where (C : Finset (Fin n)) (h : Fin n) (identity : Scheme) (kem : Kem) (prf : Prf) (qG qRun qOff qC qS : ℕ)
/-- A row as key generation reads it: the number of parties n, the threshold t, the law of pieces, whether parties share
pair keys, the weight of each piece in the share of a party in a signer set, the key check at each place of a signer
set, the test that keeps a drawn piece at n = t (redraw), and the world. -/
structure Setting where
  (n t : ℕ) (dist : PieceDist) (pairs : Bool) (weight : Fin n → Finset (Fin n) → Finset (Fin n) → ℕ)
  (check : Fin n → Finset (Fin n) → Pair → Bool) (redraw : Pair → Bool) (W : World n)
variable {G : Setting} {α : Type}
/-- A party, numbered from 0 here and from 1 in the specification. -/
abbrev Party (G : Setting) := Fin G.n
/-- The party's number in the specification. -/
def number (i : Party G) : ℕ := i + 1
/-- A signer set: T parties. -/
abbrev SignerSet (G : Setting) := {S : Finset (Party G) // #S = G.t}
/-- A set U of T - 1 parties. It indexes the piece s_U, which the parties outside U hold. -/
abbrev PieceSet (G : Setting) := {C : Finset (Party G) // #C = G.t - 1}
/-- The party is not in the corrupt set. -/
def Honest (i : Party G) : Prop := i ∉ G.W.C
/-- All sets of T - 1 parties, in increasing order of their integers. -/
def pieceSets (G : Setting) : List (PieceSet G) := (List.range (2 ^ G.n)).filterMap fun m =>
  let C := univ.filter fun i : Party G => m.testBit i; if h : #C = G.t - 1 then some ⟨C, h⟩ else none
/-- The dealer of a piece: the least party that holds it. -/
def dealer (C : PieceSet G) : Option (Party G) := (List.finRange G.n).find? (· ∉ C.1)
/-- The pieces that a party deals. -/
def dealtBy (i : Party G) : List (PieceSet G) := (pieceSets G).filter (dealer · = some i)
/-- The pieces that a party holds. -/
def held (i : Party G) : List (PieceSet G) := (pieceSets G).filter (i ∉ ·.1)
/-- The pieces that i deals and j holds. -/
def sent (i j : Party G) : List (PieceSet G) := (dealtBy i).filter (j ∉ ·.1)
def above (i : Party G) : List (Party G) := (List.finRange G.n).filter (i < ·)
def below (i : Party G) : List (Party G) := (List.finRange G.n).filter (· < i)
def others (i : Party G) : List (Party G) := (List.finRange G.n).filter (· ≠ i)
/-- pair(i, j) of the specification is 256 times this number. -/
def pairNumber (i j : Party G) : ℕ := min (number i) (number j) + 2 ^ 12 * max (number i) (number j)
/-- The integer share of party i in a signer set S: the sum over the pieces of the setting's weight times the scaled
piece. In the masked form this is ŝ^(i) of the specification. -/
def shareOf (E : PieceSet G → Pair) (i : Party G) (S : SignerSet G) : Pair := ∑ C, G.weight i S.1 C.1 • scaled (E C)

/-- A group description, less what the row fixes: the group's name and the parties' identity keys. -/
structure Description (G : Setting) where (name : Bytes) (keys : Party G → G.W.identity.VK)
/-- The entry of round 1: a nonce, the digest of the coin, and the digest of the deal for each party of higher number. -/
structure FirstEntry where (nonce : Key) (coin : Dig) (deals : List Dig)
/-- The entry of round 2: an encapsulation key and the coin. -/
structure SecondEntry (G : Setting) where (ek : G.W.kem.EK) (coin : Key)
/-- The entry of round 3: the tags of the private messages, the identifier of the party's root key, those of its pair keys
with parties of higher number, a session key (only where parties share no pair keys), and for a dealer the first 64
bytes of the pad and the padded images. -/
structure ThirdEntry (G : Setting) where
  (tags : List Dig) (rootId : Dig) (pairIds : List Dig) (sessionKey : Option G.W.identity.VK) (images : Option (Dig × List Wide))
/-- An entry of one of the four rounds. That of round 4 is the opening, or none for a party that deals no piece. -/
inductive Entry (G : Setting) | one (e : FirstEntry) | two (e : SecondEntry G) | three (e : ThirdEntry G) | four (si : Option Seed)
/-- A private message of round 3: a ciphertext and the padded deal. -/
abbrev Parcel (G : Setting) := G.W.kem.CT × List Key
/-- The public values: ρ, the run's label sid, each party's key identifiers, and the images of all pieces. -/
structure Public (G : Setting) where
  (rho : Key) (sid : Dig) (ids : Party G → Dig × List Dig × Option G.W.identity.VK) (img : PieceSet G → Vec 8 Fq)
/-- Recovery data: the last view, the public values, and each party's certification (its box and signature). -/
structure RecoveryData (G : Setting) where (view : Dig) (publicValues : Public G) (certifications : Party G → Box × G.W.identity.Sig)
/-- The names under which a run draws values: Draw of the specification. m names the coins of an encapsulation for party
j. -/
inductive DrawName (G : Setting) | nonce | role | kem | sig | m (j : ℕ) (ek : G.W.kem.EK)
abbrev DrawName.Ans : DrawName G → Type | role | kem => Dig | nonce | sig | m .. => Key
/-- The names of Deal in the specification: the coin, the root, the seed of a piece, and the opening for a view. -/
inductive Deal (G : Setting) | coin | root | seed (C : PieceSet G) | opening (V : Dig)
abbrev Deal.Ans : Deal G → Type | opening _ => Seed | coin | root | seed _ => Key
def DrawName.law : (x : DrawName G) → PMF x.Ans | role | kem | nonce | sig | m .. => unif _
def Deal.law : (x : Deal G) → PMF x.Ans | opening _ | coin | root | seed _ => unif _
/-- A number of 32-byte strings that no deal and no box of secrets exceeds: the number of parties plus the number of
pieces. -/
def Setting.width (G : Setting) : ℕ := G.n + (pieceSets G).length
/-- The inputs of the hash in key generation and recovery, one constructor for each tag of the specification, with the
fields that the tag frames. other stands for the first value of a run that is no description of this row. -/
inductive Point (G : Setting)
  | identity (seed : Key) | description (p : Description G) | other (x : Bytes) | run (seed : Key) (V : Dig) (r : Key)
  | draw (sigma V : Dig) (x : DrawName G) | entry (e : Entry G) | round (V : Dig) (k j : ℕ) (e : Dig)
  | view (V : Dig) (k : ℕ) (es : List Dig) (common : Bytes) | pair (key : Key) (V : Dig) (i j : ℕ) (ct : G.W.kem.CT)
  | pad (p : Dig) | tag (p : Dig) (x : List Key) | give (p : Dig) | group (pid V pub : Dig) | publicValues (P : Public G)
  | mac (seed : Key) (gid : Dig) (i : ℕ) (secret : Bytes) | box (seed : Key) (mac : Dig) | certify (gid : Dig) (j : ℕ) (b : Box)
  | id (sid : Dig) | piece (sid : Dig) (C : PieceSet G) (r : Fin 64) | pieceKey (seed : Key) (sid : Dig) (C : PieceSet G)
  | dealDraw (rs : Dig) (x : Deal G) | rootKey (root : Key) | coin (pid : Dig) (i : Party G) (c : Key)
  | dealDigest (pid : Dig) (i j : Party G) (payload : List Key) | rho (V : Dig) (coins : Party G → Key) | pairKey (p : Dig)
  | image (V : Dig) (i : Party G) (si : Seed)
/-- The answer at an input has the bytes that honest code reads there. The pad of a deal and the stream of a box have
Setting.width strings of 32 bytes, which no use exceeds. -/
abbrev Point.Ans : Point G → Type
  | identity _ | pieceKey .. | pairKey _ => Key
  | draw _ _ x => x.Ans
  | dealDraw _ x => x.Ans
  | pad _ => Fin G.width → Key
  | box .. => B (32 * G.width)
  | rootKey _ => Key × Key
  | rho .. => Key × Dig
  | image _ i _ => Dig × (Fin (dealtBy i).length → Wide)
  | description _ | other _ | run .. | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac ..
  | certify .. | id _ | piece .. | coin .. | dealDigest .. => Dig
def Point.law : (x : Point G) → PMF x.Ans
  | draw _ _ x => x.law
  | dealDraw _ x => x.law
  | identity _ | pieceKey .. | pairKey _ | pad _ | box .. | rootKey _ | rho .. | image .. | description _ | other _ | run ..
  | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac .. | certify .. | id _ | piece ..
  | coin .. | dealDigest .. => unif _

/-- The group that Check gives: its identifier gid, ρ with the matrix A, the images of the pieces, and the parties'
session keys if the setting has no pair keys. -/
structure Group (G : Setting) where (gid : Dig) (rho : Key) (A : Mat) (img : PieceSet G → Vec 8 Fq) (vs : Party G → Option G.W.identity.VK)
/-- The key t, the sum of the images. -/
def Group.key (g : Group G) : Vec 8 Fq := ∑ C, g.img C
/-- The public key of ML-DSA-87 on ρ and the high part of t. -/
def Group.pk (g : Group G) : PK := ⟨g.rho, g.A, high g.key⟩
/-- What a signer reads of its secrets: its number, the second half of the hash of its root, and the pieces that it holds. -/
structure Share (G : Setting) where (i : Party G) (ks : Key) (E : PieceSet G → Pair)
/-- What the game records of an honest party's session steps: an offer, a commitment, a session bound on a formatted
message, and an answer with the challenge inputs μ ‖ w₁ that it stands for, by attempt. -/
inductive Note (G : Setting) | offer | commit | bind (S : SignerSet G) (ct : Dig) (msg : Bytes) | answer (ct : Dig) (pts : List (ℕ × Bytes))
/-- The calls of a signer's code: the hash on an input of sessions, FIPS 204's hash, F under its root key, and F under its
pair key with party j. -/
inductive Ask (G : Setting) (P : Type) | h (x : P) | f (y : Bytes) | own (u : Use) | pair (j : Party G) (u : Use)
abbrev Ask.Reply {P : Type} (A : P → Type) : Ask G P → Type | h x => A x | f _ => Out | own u => u.Ans | pair _ u => u.Ans
/-- A signing form: its inputs of the hash with their laws, its requests and replies, the state of a link, one step, and
the notion of a released challenge input on its records. -/
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Link : Type) (empty : Link)
  (step : Group G → Share G → Room → (x : Req) → Link → Prog (Ask G P) (Ask.Reply A) (Option (Rep x) × Link × List (Note G)))
  (Released : List (Party G × Note G) → (msg point : Bytes) → Prop)
variable {T : Signer G}

/-- The four typed oracles: the hash of key generation (h), ExpandA (a), the hash of sessions (s) and FIPS 204's hash (f). -/
inductive Ora (T : Signer G) | h (x : Point G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
/-- A program that calls the typed oracles. -/
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
/-- A step of key generation or recovery, which gives none at its first failed check. -/
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Point G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expandA (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f
def parties (G : Setting) : List (Party G) := List.finRange G.n

/-- Piece on a list of tries, with the number of the try that it returns. A failed draw ends it. At n = t it draws again
while redraw refuses the scaled piece. -/
def pieceTries (key : Key) (sid : Dig) (C : PieceSet G) : List (Fin 64) → Y T (Fin 64 × Pair)
  | [] => failure
  | r :: l => do
    let E ← need (G.dist.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
    if G.t < G.n ∨ G.redraw (scaled E) then pure (r, E) else pieceTries key sid C l
/-- Piece of the specification: the draw of the piece of U from its seed and the run's label sid, with up to 64 tries. -/
def piece (seed : Key) (sid : Dig) (C : PieceSet G) : Y T (Fin 64 × Pair) := do
  pieceTries (← H (.pieceKey seed sid C)) sid C (List.finRange 64)
/-- KeyId of the specification: the first 64 bytes of F under the key, with the purpose ID and the pair's number. -/
def keyId (K : Key) (sid : Dig) (i j : Party G) : Y T Dig := do pure (G.W.prf.use K (.id (256 * pairNumber i j) (← H (.id sid))))
/-- A share with the root key κ_i and the pair keys, which enter F alone. -/
structure Held (G : Setting) extends Share G where (rootKey : Key) (pairKeys : Party G → Key)
/-- Load of the specification: checks (V8) and (V9). The identifiers of the party's root key and pair keys match the
public values, each held piece drawn from its seed has the listed image, and the key check passes on the party's share
in every signer set that holds it. -/
def load (P : Public G) (i : Party G) (secret : List Key) : Y T (Held G) := do
  let (K, ks) ← H (.rootKey (secret.getD 0 0)); let A ← expandA P.rho
  let k (j : Party G) := if G.pairs ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0
  let seed (C : PieceSet G) := secret.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0
  test ((← keyId K P.sid i i) = (P.ids i).1 ∧ (¬ G.pairs → (P.ids i).2.2 = some (G.W.identity.gen ks).1))
  if G.pairs then all (others i) fun j => do
    test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (← keyId (k j) P.sid i j))
  let E ← (held i).mapM fun C => piece (seed C) P.sid C
  let E (C : PieceSet G) : Pair := (E[(held i).idxOf C]?.map (·.2)).getD 0
  test (∀ C ∈ held i, image A (E C) = P.img C)
  test (∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  pure ⟨⟨i, ks, E⟩, K, k⟩
/-- A party's list of pair identifiers has the right length, and it lists a session key exactly if the setting has no pair
keys. -/
def Listed (i : Party G) (ids : List Dig) (vs : Option G.W.identity.VK) : Prop :=
  ids.length = (if G.pairs then (above i).length else 0) ∧ (vs.isSome ↔ ¬ G.pairs)
/-- The number of 32-byte strings in a party's box: the root, the pair keys and the seeds of held pieces. -/
def secretLength (i : Party G) : ℕ := 1 + (if G.pairs then G.n - 1 else 0) + (held i).length
/-- Check of the specification (V10), for the named description: the recovery data have the right lengths, and each
party's certification verifies under its identity key on the group identifier and its box. It gives the group. -/
def check (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
/-- Opens a party's box, and gives its bytes only if the MAC passes. -/
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
/-- Recover of the specification: Check, then the party's own box, then Load. -/
def recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.publicValues i (keys (← unbox seed g.gid (number i) (r.certifications i).1)))
/-- What a failed Recover shows: the bytes of the box, if Check and the MAC pass. -/
def unboxed (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T Bytes := do
  unbox seed (← check p r).gid (number i) (r.certifications i).1

/-- A signature under the party's identity key, with the given rnd. The party verifies it before it leaves, which the
specification does not ask. -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  let k := G.W.identity.gen (← H (.identity seed)); let s ← need (G.W.identity.sign k.2 (context c) m.bytes rnd)
  test (G.W.identity.verify k.1 (context c) m.bytes s); pure s
/-- deal(i, j) of the specification: the seeds of the pieces that i deals and j holds. -/
def dealSeeds (rs : Dig) (i j : Party G) : Y T (List Key) := (sent i j).mapM fun C => H (.dealDraw rs (.seed C))
/-- The view after round k: the hash of the view before it, the round's number, and the digests of all entries. -/
def view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Y T Dig := do
  H (.view V k (← (parties G).mapM fun j => H (.entry (es j))) [])
/-- A list of 32-byte strings under a pad. -/
def hide (x : List Key) (pad : Fin G.width → Key) : List Key := List.zipWith xor x (List.ofFn pad)
/-- The state of a run before reply 1, 2, 3 or 4. It holds the run value sigma, the value rs behind Deal, the party's last
entry and what the replies gave. p j is the value from which the pair key with j follows, and got j is the deal from
j. -/
inductive Run (G : Setting)
  | one (sigma rs : Dig) (mine : FirstEntry)
  | two (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (p : Party G → Dig) (mine : ThirdEntry G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (p : Party G → Dig)
      (got : Party G → List Key) (mine : Option Seed)
/-- The coordinator's reply to a round: all entries, with the signatures in round 2 and the private messages in round 3. -/
inductive Reply (G : Setting)
  | one (e : Party G → FirstEntry) | two (e : Party G → SecondEntry G × G.W.identity.Sig)
  | three (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) | four (e : Party G → Option Seed)
/-- What a run sends. The message of round 3 also shows the number of tries of each dealt piece. failed is what a failed
step shows. -/
inductive Message (G : Setting)
  | one (e : FirstEntry) | two (e : SecondEntry G × G.W.identity.Sig) | three (e : ThirdEntry G) (parcels : List (Parcel G)) (tries : List (Fin 64))
  | four (si : Option Seed) | certification (V : Dig) (pub : Public G) (s : Box × G.W.identity.Sig)
  | failed (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Description G) (seed : Key) (i : Party G)
/-- Round 1 for party i: it draws the run value from 32 fresh bytes, and commits to its coin and to its deal for each
party of higher number. -/
def start : Y T (Message G × Run G) := do
  let pid ← H (.description p); let sigma ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
/-- The digest that the entry of party j lists for party k. -/
def FirstEntry.deal (e : FirstEntry) (j k : Party G) : Option Dig := e.deals[(above j).idxOf k]?
/-- Rounds 2, 3 and 4 and the certification, each on the reply to the round before, with checks (V2) to (V9) and the four
checks on zero outputs. A step gives none at its first failed check, or on a reply to another round. The certification
ends the run. -/
def Run.step : Run G → Reply G → Y T (Message G × Option (Run G))
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← identitySign seed "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
    pure (.two (m, s), some (.two sigma rs V₁ e (m, s)))
  | .two sigma rs V₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (e i = mine)
    all (others i) fun j => do test (G.W.identity.verify (p.keys j) (context "round")
      (← H (.round V₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, G.W.kem.valid (e j).1.ek)
    all (parties G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho V₁ fun j => (e j).1.coin); let A ← expandA rho
    let out ← (above i).mapM fun j => do
      let (ct, key) := G.W.kem.enc (e j).1.ek (← H (.draw sigma V₂ (.m (number j) (e j).1.ek)))
      let s ← H (.pair key V₂ (number i) (number j) ct); let y ← dealSeeds rs i j; let x := hide y (← H (.pad s))
      test (y = [] ∨ x ≠ y); pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let (K, ks) ← H (.rootKey (← H (.dealDraw rs .root)))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j else pure []
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (image A x.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ← keyId K sid i i, ids, if G.pairs then none else some (G.W.identity.gen ks).1, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three sigma rs V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three sigma rs V₁ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← H (.description p)
    test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine)
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let s ← H (.pair (G.W.kem.dec dk (parcel j).1) V₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
    test (∀ j, Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening V₂))
    pure (.four si, some (.four sigma rs V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties G).mapM fun j => (e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 8 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
    let held ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let secret := flat ((← H (.dealDraw rs .root)) :: k ++ held)
    let mac ← H (.mac seed gid (number i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (load P i (keys (← unbox seed gid (number i) b))); test (b.1 ≠ secret)
    pure (.certification V₄ P (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
/-- What a run shows when a step fails. On reply 2 it shows the root, the coins of the encapsulations, the dealt seeds and
the opening. On reply 3 it shows the decapsulated keys. On reply 4 it shows the root, all held seeds and the values
behind the pair keys. On reply 1, or on a reply to another round, it shows nothing. -/
def Run.spill : Run G → Reply G → Y T (Message G)
  | .two sigma rs V₁ .., .two e => do
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let m ← (above i).mapM fun j => H (.draw sigma V₂ (.m (number j) (e j).1.ek))
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed ((← H (.dealDraw rs .root)) :: m ++ x) (← H (.dealDraw rs (.opening V₂))) [])
  | .three sigma _ V₁ .., .three _ parcel => do
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    pure (.failed ((below i).map fun j => G.W.kem.dec dk (parcel j).1) 0 [])
  | .four _ rs _ _ _ _ _ s got _, .four _ => do
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed ((← H (.dealDraw rs .root)) :: x ++ (below i).flatMap got) 0 ((parties G).map s))
  | _, _ => pure (.failed [] 0 [])

/-- The first value of a run elsewhere: another description of this row, or any string. -/
abbrev Root (G : Setting) := Description G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.description p) | .inr x => H (.other x)
/-- A view on which an honest party signs for the adversary: a root, one step from a root, or two steps from any value.
The game refuses the named description as a root, so a trail is not the view after round 1 of that description, short
of a collision. -/
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
/-- Other work of an honest seed: the run value under another root, on 32 bytes of the adversary's choice; a signature in
the context round on a trail; the MAC, the stream and the certification for any secret under a group of another root,
where tail stands for bytes past the stream; the stream of a box under such a group whose certification verifies under
the party's key; and an acknowledgement of any group identifier. -/
inductive Away (G : Setting)
  | run (z : Root G) (r : Key) | round (V : Trail G) (k j : ℕ) (e : Dig) (rnd : Key)
  | certify (z : Root G) (V pub : Dig) (j : ℕ) (secret tail : Bytes) (rnd : Key)
  | reopen (z : Root G) (V pub : Dig) (j : ℕ) (b : Box) (s : G.W.identity.Sig) | ack (gid : Dig) (rnd : Key)
abbrev Away.Reply : Away G → Type
  | run .. => Dig | round .. | ack .. => G.W.identity.Sig | certify .. => Dig × B (32 * G.width) × G.W.identity.Sig
  | reopen .. => B (32 * G.width)
/-- The root that a request names, if any. -/
def Away.root : Away G → Option (Root G)
  | run z _ | certify z .. | reopen z .. | round (.root z) .. | round (.near z _) .. => some z
  | round (.far ..) .. | ack .. => none
/-- How an honest seed answers such a request. -/
def Away.answer (seed : Key) : (x : Away G) → Y T x.Reply
  | run z r => do H (.run seed (← z.value) r)
  | round V k j e rnd => do identitySign seed "round" (← H (.round (← V.value) k j e)) rnd
  | certify z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac seed gid j secret); let pad ← H (.box seed mac)
    pure (mac, pad, ← identitySign seed "certify" (← H (.certify gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd)
  | reopen z V pub j b s => do
    let gid ← H (.group (← z.value) V pub)
    test (G.W.identity.verify (G.W.identity.gen (← H (.identity seed))).1 (context "certify") (← H (.certify gid j b)).bytes s)
    H (.box seed b.2)
  | ack gid rnd => identitySign seed "ack" gid rnd

/-- The adversary's calls. ora calls an oracle. name names the description. start and step start a run and hand it a
reply. recover hands recovery data to Recover, and a success makes a new signer. request sends a session request to a
signer on one of its links. away uses an honest seed elsewhere. Runs and signers are numbered in the order of their
making. -/
inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s link : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply
/-- The calls of oracles. All other calls count as messages. -/
def Call.isOra : Call T → Bool | ora _ => true | _ => false
/-- The game's state: all seeds, the honest identity keys, the named description, the descriptions that served as roots
elsewhere, the runs, the signers with their groups and shares, the states of links, and the log. -/
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (links : ℕ × ℕ → T.Link)
  (log : List (Dig × Party G × Note G))
/-- The records under one group identifier. -/
def under (log : List (Dig × Party G × Note G)) (gid : Dig) : List (Party G × Note G) := (log.filter (·.1 = gid)).map (·.2)
/-- The session identifiers that the records bind. -/
def sessionIds (l : List (Party G × Note G)) : Finset Dig := (l.filterMap fun | (_, .bind _ ct _) => some ct | _ => none).toFinset
/-- What the caps still allow: offers are capped over all keys, and commitments and bound session identifiers for each
key. A session identifier that is bound already needs no room. -/
def room (log : List (Dig × Party G × Note G)) (gid : Dig) : Room where
  offer := log.countP (·.2.2 matches .offer) < G.W.qOff
  commit := (under log gid).countP (·.2 matches .commit) < G.W.qC
  bind ct := ct ∈ sessionIds (under log gid) ∨ #(sessionIds (under log gid)) < G.W.qS
/-- How a signer's calls are answered: hashes by the oracles, and F under the party's own keys. -/
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.prf.use a.rootKey u) | .pair j u => pure (G.W.prf.use (a.pairKeys j) u)
/-- How the game answers each call. A description is taken once, if it served as no root elsewhere, its keys are distinct
and each honest party's key stands at its place. Runs, Recover and other work are refused for corrupt parties. A start
is refused past qRun runs in all, and for the party h past qG runs. A failed step ends the run. -/
def answer : (x : Call T) → State T → X T (x.Reply × State T)
  | .ora z, s => (·, s) <$> call z
  | .name p, s => pure ((), if s.description = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i)
      then { s with description := p } else s)
  | .start i, s => match s.description with
    | some p => if Honest i ∧ s.runs.length < G.W.qRun ∧ (i = G.W.h → s.runs.countP (·.1 = i) < G.W.qG) then
        (fun r => (r.map (·.1), { s with runs := s.runs ++ [(i, r.map (·.2))] })) <$> (start p (s.seed i) i).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (a.step p (s.seed i) i r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .recover i r, s => match s.description with
    | some p => if Honest i then
        (recover p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []), { s with signers := s.signers ++ o.toList })) <$>
          o.elim (unboxed p (s.seed i) i r).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n l x, s => match s.signers[n]? with
    | some (g, a) => (fun r => (r.1, { s with links := update s.links (n, l) r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (T.step g a.toShare (room s.log g.gid) x (s.links (n, l))).via a.answer
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (x.answer (s.seed i)).run
    else pure (none, s)
/-- What the adversary hands in: recovery data, a context, a message and two strings, which may be equal. The second
string serves the strong win alone. -/
structure Forgery (G : Setting) where (recoveryData : RecoveryData G) (ctx msg first second : Bytes)
/-- The challenge input μ ‖ w1Encode(w₁) of a string that decodes and verifies, or none. -/
def pointOf {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : PK) (msg y : Bytes) : Prog Q R (Option Bytes) :=
  (Strong.sigDecode y).elim (pure none) fun s => do
    let ok ← verify hash k msg s; let r ← recompute hash k msg s
    pure (if ok then some (r.1 ++ w1Encode r.2.1) else none)
/-- The verdict under a key, from its records. The context has under 256 bytes and the first string verifies. The weak win
asks that no honest party bound a session on the formatted message. The released win asks that the challenge input is
not released. The strong win is the released win, or two different strings that verify with one challenge input. So a
single new signature on a released input is no strong win, and this notion is not SUF-CMA. A lone honest signer
releases about K/M inputs in a session, and a signature on any of them is no win. Signatures under HashML-DSA or on an
external μ are no wins either. -/
def verdict {Q : Type} {R : Q → Type} (T : Signer G) (c : Win) (hash : Bytes → Prog Q R Out) (k : PK)
    (l : List (Party G × Note G)) (ctx M first second : Bytes) : Prog Q R Bool := do
  let msg := format ctx M; let a ← pointOf hash k msg first; let b ← pointOf hash k msg second
  pure (decide (ctx.length < 256 ∧ ∃ x ∈ a, match c with
    | .weak => ∀ i S ct, (i, .bind S ct msg) ∉ l
    | .released => ¬ T.Released l msg x
    | .strong => ¬ T.Released l msg x ∨ (first ≠ second ∧ b = some x)))
/-- The inner game for the win c. It draws a seed for every party and shows the identity keys of the honest ones. The
adversary wins under the key of recovery data that Check accepts for the named description. -/
def game (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) where
  σ := State T
  Z := Ora T
  V := Ora.Ans
  ν := Ora.law
  first _ := lower do
    let seed ← sample (unif (Party G → Key))
    let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
  host x s := lower (answer x s)
  last f s := lower <| s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
/-- An adversary of the inner game: given the honest identity keys, a program that makes calls and hands in a forgery. -/
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end Rime.Mldsa87
