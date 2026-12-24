import Common.Hops.Game
import Rime.Model.Functions
import Shared.Games.Signatures.Spec
/-! # Rime: the setting, the hash's inputs, key generation and recovery

This module fixes what a row of parameters needs beside its numbers (Setting and World), the inputs of the hash H with
one constructor for each tag of the specification, the interface of a signing form (Signer), and the steps that all
forms share: drawing pieces, Check, Recover and Load, and key generation as a party runs it. It ends with an inner
game on these steps that the proof uses as a stage. There the adversary gets more than in the forgery game: a failed
step shows it the secret values that its checks read, the message of round 3 shows the number of tries of each dealt piece, and it may use honest seeds on other descriptions and for other
signatures. The inner game also keeps one session on each link, refuses steps past the caps of the world and runs four checks on zero outputs of the
hash. If returned identity signatures verify, a bound on it carries to the forgery game at the specification's checks, for
the fixed party h, at twice the messages, at twice the offers plus one and with one more term, for a zero output. The reading with some honest party
costs a sum over the honest parties (Same, Relayed, Rare and Least of Rime.Proof.Claims). The strong win also counts two
signatures on one challenge input. The forgery games of the open form and of suites 7 and 11 take it over, and for the masked form it stands in the inner game alone.

*Ideal here.* H is random on its inputs, which stands for SHAKE256 on the framed inputs of the specification, whose
encoding (Rime.Model.Encoding) is one to one on inputs that fit their fields. It writes a set of parties in two bytes,
which serve up to 16 parties. ExpandA is one random function of ρ. F, ML-DSA-87 and ML-KEM-1024 are fixed functions. -/
open Common.Hop
noncomputable section
namespace Rime
open Classical Finset Function Shared.Games Common

/-- The identity signature scheme: key generation from a 32-byte seed, signing with a context and a given rnd (none after
the signer's cap on attempts), and verification. ML-DSA-87 in the specification. -/
structure Scheme where
  (VK SK Sig : Type) (gen : Key → VK × SK) (sign : SK → (ctx msg : Bytes) → Key → Option Sig)
  (verify : VK → (ctx msg : Bytes) → Sig → Bool)
/-- The key encapsulation mechanism of key generation: key generation from a seed, the check of an encapsulation key,
encapsulation with given coins, and decapsulation. ML-KEM-1024 in the specification. -/
structure Kem where
  (EK DK CT : Type) (gen : Dig → EK × DK) (valid : EK → Bool) (enc : EK → Key → CT × Key) (dec : DK → CT → Key)
/-- The keyed function F of the specification: a 32-byte key, a purpose, a counter and a 64-byte label give 136 bytes.
KMACXOF256 in the specification. -/
abbrev Prf := Key → (purpose ctr : ℕ) → Dig → Block
/-- The uses of F under one key, with the purposes of the specification: key identifiers, nonces, masks, the seed sd of a
commitment, coins of the accept test, pieces, the rnd, seeds and blur (`dither`) of the open form, and the tags of bound sessions (at the counters 2 and 3, the 80 bytes
after those of sd and rnd). No two uses read one byte of a block. -/
inductive Use
  | id (ctr : ℕ) (lab : Dig) | nonce (lab : Dig) | mask (m : ℕ) (lab : Dig) | sd (lab : Dig) | rnd (lab : Dig)
  | coins (lab : Dig) | piece (lab : Dig) | seeds (lab : Dig) | dither (lab : Dig)
  | tag (ctr : ℕ) (lab : Dig)
abbrev Use.Ans : Use → Type
  | id .. => Dig | mask .. => Fin 99 → Block | sd _ => Seed | rnd _ => Key | tag .. => B 80 | coins _ => Fin 160 → B 8
  | seeds _ => Fin 160 → Seed × Seed | nonce _ | piece _ | dither _ => Strings
def Block.cut (b : Block) (a m : ℕ) : B m := fun i => b (.ofNat _ (a + i))
def Prf.use (F : Prf) (K : Key) : (u : Use) → u.Ans
  | .id c lab => (F K 1 c lab).cut 0 64
  | .nonce lab => fun i => F K 2 i lab
  | .mask m lab => fun i => F K 3 (256 * m + i) lab
  | .sd lab => (F K 4 2 lab).cut 0 48
  | .rnd lab => (F K 4 3 lab).cut 0 32
  | .coins lab => fun i => (F K 5 i lab).cut 0 8
  | .piece lab => fun i => F K 7 i lab
  | .seeds lab => fun i => ((F K 8 i lab).cut 0 48, (F K 8 i lab).cut 48 48)
  | .dither lab => fun i => F K 9 i lab
  | .tag c lab => (F K 4 c lab).cut (if c = 2 then 48 else if c = 3 then 32 else 0) 80
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
def B.bytes {n : ℕ} (x : B n) : Bytes := List.ofFn x
def xorBytes (x y : Bytes) : Bytes := List.zipWith (fun a b => .ofNat 256 (a.val ^^^ b.val)) x y

/-- What is fixed beside the row: the corrupt set C of the static games (the adaptive game does not read it), a party h (honest in each static bound on forgery), the
identity scheme, the KEM, F, and caps on the runs of h, the runs in all, the offers, and the commitments and bound
session identifiers under one key. The three primitives are free, and each bound on forgery pays for them by terms of forgery,
IND-CCA and PRF advantage. The open and the clear form add a term for streams of F under fresh keys. The forgery game does not read the caps. -/
structure World (n : ℕ) where (C : Finset (Fin n)) (h : Fin n) (identity : Scheme) (kem : Kem) (prf : Prf) (qG qRun qOff qC qS : ℕ)
/-- A row as key generation reads it: the number of parties n, the threshold t, the law of pieces, whether parties share
pair keys, the weights that split pieces among signers (evenly in the masked form, whole to one signer in the open form), the key check at each place of a signer set, the check that a
piece must pass at n = t or be drawn again (the Gaussian rows alone), and the world. -/
structure Setting where
  (n t : ℕ) (dist : PieceDist) (pairs : Bool) (weight : Fin n → Finset (Fin n) → Finset (Fin n) → ℕ)
  (check : Fin n → Finset (Fin n) → Pair → Bool) (redraw : Pair → Bool) (W : World n)
variable {G : Setting} {α : Type}
/-- A party, numbered from 0 here and from 1 in the specification. -/
abbrev Party (G : Setting) := Fin G.n
def number (i : Party G) : ℕ := i + 1
/-- A signer set: T parties. -/
abbrev SignerSet (G : Setting) := {S : Finset (Party G) // #S = G.t}
/-- A set U of T - 1 parties. It indexes the piece s_U, which the parties outside U hold. -/
abbrev PieceSet (G : Setting) := {C : Finset (Party G) // #C = G.t - 1}
def Honest (i : Party G) : Prop := i ∉ G.W.C
def pieceSets (G : Setting) : List (PieceSet G) := (List.range (2 ^ G.n)).filterMap fun m =>
  let C := univ.filter fun i : Party G => m.testBit i; if h : #C = G.t - 1 then some ⟨C, h⟩ else none
/-- The dealer of a piece: the least party that holds it. -/
def dealer (C : PieceSet G) : Option (Party G) := (List.finRange G.n).find? (· ∉ C.1)
def dealtBy (i : Party G) : List (PieceSet G) := (pieceSets G).filter (dealer · = some i)
/-- The pieces that a party holds. -/
def held (i : Party G) : List (PieceSet G) := (pieceSets G).filter (i ∉ ·.1)
def sent (i j : Party G) : List (PieceSet G) := (dealtBy i).filter (j ∉ ·.1)
def above (i : Party G) : List (Party G) := (List.finRange G.n).filter (i < ·)
def below (i : Party G) : List (Party G) := (List.finRange G.n).filter (· < i)
def others (i : Party G) : List (Party G) := (List.finRange G.n).filter (· ≠ i)
def pairNumber (i j : Party G) : ℕ := min (number i) (number j) + 2 ^ 12 * max (number i) (number j)
/-- The integer share of party i in a signer set S: the sum over the pieces of the setting's weight times the scaled
piece. In the masked form the weight of a piece that i holds is L / |S \ U|, so this is ŝ^(i) of the specification. -/
def shareOf (E : PieceSet G → Pair) (i : Party G) (S : SignerSet G) : Pair := ∑ C, G.weight i S.1 C.1 • scaled (E C)

/-- A group description, less what the row fixes: the group's name and the parties' identity keys. -/
structure Description (G : Setting) where (name : Bytes) (keys : Party G → G.W.identity.VK)
structure FirstEntry where (nonce : Key) (coin : Dig) (deals : List Dig)
structure SecondEntry (G : Setting) where (ek : G.W.kem.EK) (coin : Key)
structure ThirdEntry (G : Setting) where
  (tags : List Dig) (rootId : Dig) (pairIds : List Dig) (sessionKey : Option G.W.identity.VK) (images : Option (Dig × List Wide))
inductive Entry (G : Setting) | one (e : FirstEntry) | two (e : SecondEntry G) | three (e : ThirdEntry G) | four (si : Option Seed)
abbrev Parcel (G : Setting) := G.W.kem.CT × List Key
structure Public (G : Setting) where
  (rho : Key) (sid : Dig) (ids : Party G → Dig × List Dig × Option G.W.identity.VK) (img : PieceSet G → Vec 6 Fq)
abbrev Box := Bytes × Dig
/-- Recovery data: the last view, the public values, and each party's certification (its box and signature). -/
structure RecoveryData (G : Setting) where (view : Dig) (publicValues : Public G) (certifications : Party G → Box × G.W.identity.Sig)
inductive DrawName (G : Setting) | nonce | role | kem | sig | m (j : ℕ) (ek : G.W.kem.EK)
abbrev DrawName.Ans : DrawName G → Type | role | kem => Dig | nonce | sig | m .. => Key
inductive Deal (G : Setting) | coin | root | seed (C : PieceSet G) | opening (V : Dig)
abbrev Deal.Ans : Deal G → Type | opening _ => Seed | coin | root | seed _ => Key
def DrawName.law : (x : DrawName G) → PMF x.Ans | role | kem | nonce | sig | m .. => unif _
def Deal.law : (x : Deal G) → PMF x.Ans | opening _ | coin | root | seed _ => unif _
def Setting.width (G : Setting) : ℕ := G.n + (pieceSets G).length
/-- The inputs of the hash H, one constructor for each tag of key generation in the specification, with the fields that
the tag frames. One more, other, holds a byte string in place of a description. The answer at an input has the bytes that the specification reads there, but the
answers at pad and box are longer. -/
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

/-- The group that Check gives: its identifier gid, ρ with the matrix A, the images of the pieces, and (in the open form)
the parties' session keys. Its key t is the sum of the images, and its public key is that of ML-DSA-65 on ρ and the
high part of t. -/
structure Group (G : Setting) where (gid : Dig) (rho : Key) (A : Mat) (img : PieceSet G → Vec 6 Fq) (vs : Party G → Option G.W.identity.VK)
def Group.key (g : Group G) : Vec 6 Fq := ∑ C, g.img C
def Group.pk (g : Group G) : PK := ⟨g.rho, g.A, high g.key⟩
/-- What a signer reads of its secrets: its number, the second half of H(root/key), and the pieces that it holds. -/
structure Share (G : Setting) where (i : Party G) (ks : Key) (E : PieceSet G → Pair)
/-- What the game records of an honest party's session steps: an offer, a commitment, a bound session on a formatted
message, and an answer with the picks of the attempts that it flagged (in the open form, of all live attempts, whatever it sent). -/
inductive Note (G : Setting) | offer | commit | bind (S : SignerSet G) (ct : Dig) (msg : Bytes) | answer (ct : Dig) (pts : List (ℕ × Bytes))
structure Room where (offer commit : Bool) (bind : Dig → Bool)
inductive Ask (G : Setting) (P : Type) | h (x : P) | f (y : Bytes) | own (u : Use) | pair (j : Party G) (u : Use)
abbrev Ask.Reply {P : Type} (A : P → Type) : Ask G P → Type | h x => A x | f _ => Out | own u => u.Ans | pair _ u => u.Ans
/-- A signing form: its inputs of the hash with their laws, its requests and replies, the state under a handle, one step,
and the notion of a released attempt on its records. -/
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Link : Type) (empty : Link)
  (step : Group G → Share G → Room → (x : Req) → Link → Prog (Ask G P) (Ask.Reply A) (Option (Rep x) × Link × List (Note G)))
  (Released : List (Party G × Note G) → (msg point : Bytes) → Prop)
structure Pick where (point ctilde : Bytes) (c : Challenge)
/-- Steer of the specification: the offset that moves the opened sum away from the edges of HighBits, the eight challenge
inputs with their calls of FIPS 204's hash, and the pick, or none if no challenge passes the filter. -/
def steer {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (t : Vec 6 Fq) (hidden : ℕ) (mu : Bytes)
    (W : Vec 6 Fq) : Prog Q R (Option Pick) := do
  let C := cells A hidden W
  let ct ← each 8 fun j => take 48 <$> hash (mu ++ w1Encode (C.w1 j)); let c ← each 8 fun j => sampleInBall <$> hash (ct j)
  pure ((choose hidden t C c).map fun j => ⟨mu ++ w1Encode (C.w1 j), ct j, c j⟩)
/-- The message that ML-DSA signs in its pure mode: a zero byte, the length of the context, the context, and the message. -/
def format (ctx M : Bytes) : Bytes := 0 :: .ofNat 256 ctx.length :: ctx ++ M
variable {T : Signer G}

inductive Ora (T : Signer G) | h (x : Point G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Point G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expandA (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f
def parties (G : Setting) : List (Party G) := List.finRange G.n

def pieceTries (key : Key) (sid : Dig) (C : PieceSet G) : List (Fin 64) → Y T (Fin 64 × Pair)
  | [] => failure
  | r :: l => do
    let E ← need (G.dist.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
    if G.t < G.n ∨ G.redraw (scaled E) then pure (r, E) else pieceTries key sid C l
/-- Piece of the specification: the draw of the piece of U from its seed and the run's label sid. At n = t a Gaussian
piece is drawn again, up to 64 draws in all, until it passes the key check. -/
def piece (seed : Key) (sid : Dig) (C : PieceSet G) : Y T (Fin 64 × Pair) := do
  pieceTries (← H (.pieceKey seed sid C)) sid C (List.finRange 64)
/-- A key identifier of the specification: the first 64 bytes of F under the key, with the purpose ID and the pair's
number. -/
def keyId (K : Key) (sid : Dig) (i j : Party G) : Y T Dig := do pure (G.W.prf.use K (.id (256 * pairNumber i j) (← H (.id sid))))
structure Held (G : Setting) extends Share G where (rootKey : Key) (pairKeys : Party G → Key)
/-- Load of the specification: checks (V8) and (V9). The identifiers of the party's root key and pair keys match the
public values, so does its session key where there are no pair keys, each held piece drawn from its seed has the listed image, and the key check passes on the party's share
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
  test (∀ C ∈ held i, Common.image A (E C) = P.img C)
  test (∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  pure ⟨⟨i, ks, E⟩, K, k⟩
def context (s : String) : Bytes := ascii ("rime/keygen/" ++ s)
def Listed (i : Party G) (ids : List Dig) (vs : Option G.W.identity.VK) : Prop :=
  ids.length = (if G.pairs then (above i).length else 0) ∧ (vs.isSome ↔ ¬ G.pairs)
def secretLength (i : Party G) : ℕ := 1 + (if G.pairs then G.n - 1 else 0) + (held i).length
/-- Check of the specification (V10): the recovery data have the right lengths, and each party's certification verifies
under its identity key on the group identifier. It gives the group. -/
def check (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
def flat (l : List Key) : Bytes := l.flatMap B.bytes
def keys (b : Bytes) : List Key := (List.range (b.length / 32)).map fun k i => b.getD (32 * k + i) 0
/-- Opens a party's box: it takes off the pad, and returns the secret only if the MAC on it matches. -/
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
/-- Recover of the specification: Check, then the party's own box, then Load. -/
def recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.publicValues i (keys (← unbox seed g.gid (number i) (r.certifications i).1)))
def unboxed (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T Bytes := do
  unbox seed (← check p r).gid (number i) (r.certifications i).1

def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  let k := G.W.identity.gen (← H (.identity seed)); let s ← need (G.W.identity.sign k.2 (context c) m.bytes rnd)
  test (G.W.identity.verify k.1 (context c) m.bytes s); pure s
def dealSeeds (rs : Dig) (i j : Party G) : Y T (List Key) := (sent i j).mapM fun C => H (.dealDraw rs (.seed C))
/-- The view after a round: the hash of the view before it, the round's number, and the digests of all entries. -/
def view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Y T Dig := do
  H (.view V k (← (parties G).mapM fun j => H (.entry (es j))) [])
def hide (x : List Key) (pad : Fin G.width → Key) : List Key := List.zipWith xor x (List.ofFn pad)
/-- The state of a run of key generation between two rounds. -/
inductive Run (G : Setting)
  | one (sigma rs : Dig) (mine : FirstEntry)
  | two (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (p : Party G → Dig) (mine : ThirdEntry G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (p : Party G → Dig)
      (got : Party G → List Key) (mine : Option Seed)
inductive Reply (G : Setting)
  | one (e : Party G → FirstEntry) | two (e : Party G → SecondEntry G × G.W.identity.Sig)
  | three (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) | four (e : Party G → Option Seed)
inductive Message (G : Setting)
  | one (e : FirstEntry) | two (e : SecondEntry G × G.W.identity.Sig) | three (e : ThirdEntry G) (parcels : List (Parcel G)) (tries : List (Fin 64))
  | four (si : Option Seed) | certification (V : Dig) (pub : Public G) (s : Box × G.W.identity.Sig)
  | failed (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Description G) (seed : Key) (i : Party G)
/-- Round 1 of key generation in the inner game. -/
def start : Y T (Message G × Run G) := do
  let pid ← H (.description p); let sigma ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
def FirstEntry.deal (e : FirstEntry) (j k : Party G) : Option Dig := e.deals[(above j).idxOf k]?
/-- Rounds 2 to 4 and the certification in the inner game. -/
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
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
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
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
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

abbrev Root (G : Setting) := Description G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.description p) | .inr x => H (.other x)
abbrev Step := ℕ × List Dig × Bytes
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
inductive Away (G : Setting)
  | run (z : Root G) (r : Key) | round (V : Trail G) (k j : ℕ) (e : Dig) (rnd : Key)
  | certify (z : Root G) (V pub : Dig) (j : ℕ) (secret tail : Bytes) (rnd : Key)
  | reopen (z : Root G) (V pub : Dig) (j : ℕ) (b : Box) (s : G.W.identity.Sig) | ack (gid : Dig) (rnd : Key)
abbrev Away.Reply : Away G → Type
  | run .. => Dig | round .. | ack .. => G.W.identity.Sig | certify .. => Dig × B (32 * G.width) × G.W.identity.Sig
  | reopen .. => B (32 * G.width)
def Away.root : Away G → Option (Root G)
  | run z _ | certify z .. | reopen z .. | round (.root z) .. | round (.near z _) .. => some z
  | round (.far ..) .. | ack .. => none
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

inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s link : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply
def Call.isOra : Call T → Bool | ora _ => true | _ => false
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (links : ℕ × ℕ → T.Link)
  (log : List (Dig × Party G × Note G))
def under (log : List (Dig × Party G × Note G)) (gid : Dig) : List (Party G × Note G) := (log.filter (·.1 = gid)).map (·.2)
def sessionIds (l : List (Party G × Note G)) : Finset Dig := (l.filterMap fun | (_, .bind _ ct _) => some ct | _ => none).toFinset
def room (log : List (Dig × Party G × Note G)) (gid : Dig) : Room where
  offer := log.countP (·.2.2 matches .offer) < G.W.qOff
  commit := (under log gid).countP (·.2 matches .commit) < G.W.qC
  bind ct := ct ∈ sessionIds (under log gid) ∨ #(sessionIds (under log gid)) < G.W.qS
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.prf.use a.rootKey u) | .pair j u => pure (G.W.prf.use (a.pairKeys j) u)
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
structure Forgery (G : Setting) where (recoveryData : RecoveryData G) (ctx msg first second : Bytes)
inductive Win | weak | released | strong
def pointOf {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : PK) (msg y : Bytes) : Prog Q R (Option Bytes) :=
  (Strong.sigDecode y).elim (pure none) fun s => do
    let ok ← verify hash k msg s; let r ← recompute hash k msg s
    pure (if ok then some (r.1 ++ w1Encode r.2.1) else none)
def verdict {Q : Type} {R : Q → Type} (T : Signer G) (c : Win) (hash : Bytes → Prog Q R Out) (k : PK)
    (l : List (Party G × Note G)) (ctx M first second : Bytes) : Prog Q R Bool := do
  let msg := format ctx M; let a ← pointOf hash k msg first; let b ← pointOf hash k msg second
  pure (decide (ctx.length < 256 ∧ ∃ x ∈ a, match c with
    | .weak => ∀ i S ct, (i, .bind S ct msg) ∉ l
    | .released => ¬ T.Released l msg x
    | .strong => ¬ T.Released l msg x ∨ (first ≠ second ∧ b = some x)))
/-- The inner game of the proof. The header says where it gives the adversary more than the forgery game, and where less. -/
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
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end Rime
