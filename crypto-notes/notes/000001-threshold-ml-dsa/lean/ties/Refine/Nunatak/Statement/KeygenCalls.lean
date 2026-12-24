import Refine.Nunatak.Statement.KeygenValues
import Nunatak.Engine.Keygen.Statement.Party
/-!
# The outside calls of key generation, and the bytes of its messages

A party of the model calls oracles, ML-KEM and the function F under its keys. In the crate these are the hashes of hash.rs and
ML-KEM-1024. Hashes names what the crate's outside calls return, Runs says that they return it, and answers gives the
model's party the same values: each oracle is the crate's hash at the bytes of its input, a record of F is read from the
streams of the key, label by label, and ML-KEM runs on the seeds and coins that the party draws from its own seed.

The file then reads the bytes of each message as a message of the model. Bytes that the crate refuses read as a body of
another kind, at which the model's party stops in the round in which the crate stops.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine.Check (IsNode)
open Mldsa (read)

/-! ## The outside calls -/

/-- What the crate's outside calls return, on bytes. -/
structure Hashes where
  (str : Bytes → Bytes → Bytes → ℕ → Flow) (sha : Bytes → Bytes) (digest : Bytes → Bytes → Bytes) (mac : Mac)
  (weights : Bytes → Bytes → ℕ → FqE) (head : Bytes → Bytes → Bytes) (point : Bytes → Bytes → FqE)
  (hedge : Bytes → ℕ → Bytes → Bytes) (coins : Bytes → Bytes → Bytes)
  (publicKey : Bytes → Bytes) (encaps : Bytes → Bytes → Option (Bytes × Bytes)) (decaps : Bytes → Bytes → Bytes)
def label (purpose : String) : Bytes := ascii ("nunatak/keygen-" ++ purpose)
/-- A digit is the low two bits of two bytes, kept below 3. -/
abbrev digitRule := Rule.masked 3 3
/-- The crate's outside calls return, and give these values. A sampler gives the first value that it keeps, where the stream
holds one, and the streams of digits, values and proofs hold enough of them. The calls for up to 704 weights and for points return on all
inputs, so the streams behind them hold enough values and one that is no node. -/
structure Runs [nunatak.Ext] (H : Hashes) : Prop where
  stream : ∀ k s l n, nunatak.hash.stream k s l n ⦃ st =>
    Mldsa.Gives st (H.str (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄
  sha : ∀ x, nunatak.hash.sid x ⦃ r => bytes r.val = H.sha (bytes x.val) ⦄
  digest : ∀ k x, nunatak.hash.digest k x ⦃ r => bytes r.val = H.digest (bytes k.val) (bytes x.val) ⦄
  mac : Macs H.mac
  weights : ∀ s g (n : Usize), n.val ≤ 704 → nunatak.hash.oracle_residues s g n ⦃ v => v.val.length = n.val ∧
    ∀ j (h : j < v.val.length), Canonical v.val[j] ∧ fq v.val[j] = H.weights (bytes s.val) (bytes g.val) j ⦄
  head : ∀ s g, nunatak.hash.coin_head s g ⦃ r => bytes r.val = H.head (bytes s.val) (bytes g.val) ⦄
  point : ∀ s x, nunatak.hash.point_residues s x ⦃ r => Canonical r ∧ fq r = H.point (bytes s.val) (bytes x.val) ∧
    ¬ IsNode fqReading.nd (fq r) ⦄
  hedge : ∀ seed clock k, nunatak.hash.hedge seed clock k ⦃ r => bytes r.val = H.hedge (bytes seed.val) clock.val (bytes k.val) ⦄
  coins : ∀ own ek, nunatak.hash.coins own ek ⦃ r => bytes r.val = H.coins (bytes own.val) (bytes ek.val) ⦄
  sizes : nunatak.ext.EK_LEN = ok 1568#usize ∧ nunatak.ext.CT_LEN = ok 1568#usize
  publicKey : ∀ seed, nunatak.ext.public_key seed ⦃ r => bytes r.val = H.publicKey (bytes seed.val) ∧ r.val.length = 1568 ⦄
  encaps : ∀ ek c, nunatak.ext.encapsulate ek c ⦃ r =>
    r.map (fun y => (bytes y.1.val, bytes y.2.val.val)) = H.encaps (bytes ek.val) (bytes c.val) ∧ ∀ y ∈ r, y.1.val.length = 1568 ⦄
  decaps : ∀ seed ct, ct.val.length = 1568 → nunatak.ext.decapsulate seed ct ⦃ r =>
    ∃ k ∈ r, bytes k.val.val = H.decaps (bytes seed.val) (bytes ct.val) ⦄
  belowQ : SamplesModQ
  below : ∀ s f i, Mldsa.Gives s f i → digitRule.Finds f i → nunatak.hash.below s 3#u32 3#u32 ⦃ z s' =>
    z.val = digitRule.kept f i 0 ∧ Mldsa.Gives s' f (digitRule.place f i 1) ⦄
  plenty : ∀ k s n m, digitRule.Serves (H.str k s (label "digit") n) 0 m ∧
    ∀ l ∈ ["dealt", "piece", "proof", "split"], Rule.modq.Serves (H.str k s (label l) n) 0 m

variable (H : Hashes)
/-- A key of one use: the first 32 bytes of a stream. -/
def oneUse (k s : Bytes) (purpose : String) (n : ℕ) : Bytes := read (H.str k s (label purpose) n) 0 32
/-- The record of F under the key k at the name s of a run. -/
def record (k : Str32) (s : Str64) : KRec field :=
  let f (purpose : String) (n : ℕ) := H.str (str32 k) (str64 s) (label purpose) n
  let one (purpose : String) (n : ℕ) := read32 (oneUse H (str32 k) (str64 s) purpose n)
  { pair := one "pair" 0
    digit := fun e => (digitRule.kept (f "digit" 0) 0 e.val : ZMod 3)
    dealt := fun p => (Rule.modq.kept (f "dealt" 0) 0 p.val : Fq)
    piece := ofCoeffs fun c => (Rule.modq.kept (f "piece" 0) 0 c : Fq)
    rho := fix 32 (oneUse H (str32 k) (str64 s) "rho" 0)
    proof := fun p j => Check.drawn fqReading (f "proof" p.val) 0 j.val
    salt := fun p => one "salt" p.val
    held := one "held" 0
    opening := fun j => one "open" j.val
    echo := fun i => one "echo" i.val
    hashSalt := one "seal" 0 }
/-- ML-KEM-1024 as the crate runs it: a key pair from 64 bytes, and an encapsulation whose coins hash 32 bytes with the key. -/
def kem : Kem where
  EK := Fin 1568 → Fin 256
  DK := Fin 64 → Fin 256
  CT := Fin 1568 → Fin 256
  Coins := (Fin 64 → Fin 256) × (Fin 32 → Fin 256)
  keygen c := (fix 1568 (H.publicKey (.ofFn c.1)), c.1)
  encaps ek c := (H.encaps (.ofFn ek) (H.coins (.ofFn c.2) (.ofFn ek))).elim (0, 0) fun y => (fix 1568 y.1, read32 y.2)
  decaps dk ct := read32 (H.decaps (.ofFn dk) (.ofFn ct))
def helloBytes (h : Hello (kem H)) : Bytes := str32 h.1 ++ h.2.flatMap .ofFn
def ctsBytes (c : Cts (kem H)) : Bytes := c.flatMap .ofFn
/-- What a digest hashes. -/
def hashBytes : HashIn field → Bytes
  | .statement s p x => str64 s ++ [.ofNat 256 p, 0] ++ x.elim packQ fun d => packQ (pairVals d)
  | .level s p i v => str64 s ++ [.ofNat 256 p, .ofNat 256 i] ++ levelBytes p (i.val - 1) v
  | .held o => label "held" ++ packQ o
  | .echo s ρ t piece => label "echo" ++ str64 s ++ rhoBytes ρ ++ packQ t ++ packQ (pairVals piece)
  | .pieceHash piece => label "seal" ++ packQ (pairVals piece)
def itemBytes : ChainItem field → Bytes
  | .dg g => str64 g
  | .pre w => str32 w
  | .pt x => fqBytes x
/-- The oracles of the model are the crate's hashes at the bytes of their inputs. -/
def oracle : (x : Call field (kem H)) → x.Reply
  | .sha ρ b₀ b₁ => read64 (H.sha (ascii "nunatak/keygen" ++ [.ofNat 256 (3 * ρ 0 + ρ 1)] ++
      (List.finRange 3).flatMap (helloBytes H <| b₀ ·) ++ (List.finRange 3).flatMap (ctsBytes H <| b₁ ·)))
  | .digest k x => read64 (H.digest (str32 k) (hashBytes x))
  | .salt k δ => read32 (H.digest (str32 k) (str64 δ))
  | .macRho k x => H.mac (str32 k) (label "open") (rhoBytes x)
  | .macT k x => read32 (.ofFn (H.mac (str32 k) (label "open") (packQ x)))
  | .chain s h => (fun j => H.weights (str64 s) (h.flatMap itemBytes) j.val, read32 (H.head (str64 s) (h.flatMap itemBytes)),
      H.point (str64 s) (h.flatMap itemBytes))
/-- A chain as a party forms it: the first digest, or that digest, the head of its stream and a digest, then points and
digests in turn. -/
inductive Shaped : List (ChainItem field) → Prop
  | first (g) : Shaped [.dg g]
  | second (g w g') : Shaped [.dg g, .pre w, .dg g']
  | more {h} (x g) : Shaped h → 1 < h.length → Shaped (h ++ [.pt x, .dg g])
variable {H} in
/-- The calls that a party makes: broadcasts of the due lengths, a statement of the proof's kind, a level at a place from 1
with zeros past its count, and a chain of this shape. Their bytes name them. -/
def Valid : Call field (kem H) → Prop
  | .sha _ b₀ b₁ => ∀ j : Party, (b₀ j).2.length = 2 - j.val ∧ (b₁ j).length = j.val
  | .digest _ (.statement _ p x) => x.isLeft = decide (p = 0)
  | .digest _ (.level _ p i v) => i ≠ 0 ∧ ∀ k : Fin 128, levelCount p (i.val - 1) ≤ k.val → v k = 0
  | .chain _ h => Shaped h
  | _ => True
/-- A stream of a party's own seed. -/
def ownFlow (own : Bytes) (purpose : String) (n : ℕ) : Flow := H.str own (List.replicate 64 0) (label purpose) n
/-- The party's coins of ML-KEM toward party j. -/
def coinsOf (own : Bytes) (j : Party) : (kem H).Coins :=
  (fix 64 (read (ownFlow H own "kem" j) 0 64), fix 32 (read (ownFlow H own "coins" j) 0 32))
/-- The answers to the calls of a party with the own seed own, as the real game of the model gives them. -/
def answers (own : Bytes) : (x : PCall field (kem H)) → x.Reply
  | .oracle x => oracle H x
  | .derive _ ss s => (record H ss s).pair
  | .seed _ k s => record H k s
  | .keypair j => ((kem H).keygen (coinsOf H own j)).1
  | .encaps j ek => (kem H).encaps ek (coinsOf H own j)
  | .decaps j ct => (kem H).decaps ((kem H).keygen (coinsOf H own j)).2 ct
/-- A program that draws nothing, run on fixed answers. -/
def answered {Q α : Type} {R : Q → Type} (A : (x : Q) → R x) : Prog Q R (Option α) → Option α
  | .ret a => a
  | .draw .. => none
  | .ask x k => answered A (k (A x))
/-- The result of a program of the model's party on these answers, or none if it stops. -/
def run {α : Type} (own : Bytes) (prog : PProg field (kem H) α) : Option α := answered (answers H own) prog.run
/-- The matrix of ρ as the crate expands it: ExpandA on at most 336 candidates an entry, with zeros where these do not suffice. -/
def expandA (ρ : Rho) : Mat := Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn ρ))
/-- The fresh string of a party, from its own seed and the clock. -/
def freshOf (own : Bytes) (clock : ℕ) : Str32 := read32 (H.hedge own clock (read (ownFlow H own "hedge" 0) 0 32))

/-! ## Messages -/

/-- The length of an opening of t from party i to party j: the values from j + 1, and a keyed hash from j + 2. -/
def openedT (i j : Party) : ℕ := if i = j + 1 then 4416 else 32
/-- The length of the body from party i to party j in round r. -/
def bodyLength (ρ : Roles) (r : ℕ) (i j : Party) : ℕ :=
  if i = j then 0 else match r with
  | 0 => 32 + (2 - i.val) * 1568
  | 1 => i.val * 1568
  | 2 => if i = ρ 2 then 0 else if j ≠ ρ 2 then 384 else if i = ρ 0 then 32384 + levelsLength 0 else 8160 + levelsLength 1
  | 3 => if i = ρ 2 then (if j = ρ 0 then 483 else 8259 + levelsLength 1) else if j = ρ 2 then 99 else 0
  | 4 => if i ≠ ρ 2 ∧ j ≠ ρ 2 then 99 else 0
  | 5 => if i ≠ ρ 0 then 32 else 0
  | 6 => if i = ρ 0 then 32 + openedT i j else 0
  | 7 => if i ≠ ρ 0 then openedT i j else 0
  | 8 => 128
  | _ => 0
/-- The length of the message: from round 2 on, a body that is not empty has the tag of the link after it. -/
def messageLength (ρ : Roles) (r : ℕ) (i j : Party) : ℕ :=
  if 2 ≤ r ∧ 0 < bodyLength ρ r i j then bodyLength ρ r i j + 32 else bodyLength ρ r i j
/-- The body from party i to party j in round r, or none if a value in it is out of range. An opening of t out of range reads
as a keyed hash, since the crate reads it only when it takes t. -/
def readBody (ρ : Roles) (r : ℕ) (i j : Party) (x : Bytes) : Option (Body field) :=
  match r with
  | 2 => if j ≠ ρ 2 then some (.digests (readChain x)) else if i = ρ 0 then do
        pure (.dealt (← unpackQ 11264 x 0) (← readLevels 0 (x.drop 32384)))
      else do pure (.signer (read64 x) (valsPair (← unpackQ 2816 x 64)) (← readLevels 1 (x.drop 8160)))
  | 3 => if i ≠ ρ 2 then .final <$> readFinal x else if j = ρ 0 then .digestsFinal (readChain x) <$> readFinal (x.drop 384)
      else do pure (.signerFinal (read64 x) (valsPair (← unpackQ 2816 x 64)) (← readLevels 1 (x.drop 8160))
        (← readFinal (x.drop (8160 + levelsLength 1))))
  | 4 => .final <$> readFinal x
  | 5 => some (.rho (fix 32 x))
  | 6 => some (.rhoT (fix 32 x) (readT (i = j + 1) (x.drop 32)))
  | 7 => some (.t (readT (i = j + 1) x))
  | _ => some (.echo (read64 x) (read64 (x.drop 64)))
/-- Keys or ciphertexts of 1,568 bytes, n of them from place a. -/
def blocksAt (x : Bytes) (a n : ℕ) : List (Fin 1568 → Fin 256) := (List.range n).map fun m => fix 1568 (x.drop (a + 1568 * m))
/-- ML-KEM refuses the key that party i sends the higher party j in round 0. -/
def KeyRefused (own : Bytes) (i j : Party) (x : Bytes) : Prop :=
  let ek := (x.drop (32 + 1568 * (j.val - i.val - 1))).take 1568
  i < j ∧ H.encaps ek (H.coins (.ofFn (coinsOf H own i).2) ek) = none
variable {H} in
/-- The heads that the party expects on the message of party j in round r, once it keeps the body (PState.take). -/
def headsFrom (st : PState field (kem H)) (r : ℕ) (j : Party) : PProg field (kem H) Heads := do
  let a := st.roles.symm j
  let δ ← if a = 0 then pure none else some <$> st.delta a
  let g ← match finalOf r a st.role with
    | some p => some <$> st.myDigests p
    | none => pure none
  pure (δ, g)
/-- The input of the model's party, from the plain bytes of each sender. A body has the heads that the party expects, since
the tag of the link held on them. -/
def inbox (own : Bytes) (st : PState field (kem H)) (parts : Party → Bytes) : Outbox field (kem H) := fun i =>
  if i = st.me then none else match st.stage - 1 with
  | 0 => if KeyRefused H own i st.me (parts i) then some (.cts [])
      else some (.hello (read32 (parts i), blocksAt (parts i) 32 (2 - i.val)))
  | 1 => some (.cts (blocksAt (parts i) 0 i.val))
  | r => if bodyLength st.roles r i st.me = 0 then none else
      let b := (readBody st.roles r i st.me (parts i)).getD (.rho 0)
      some (.body ((run H own (headsFrom (st.keep r i b) r i)).getD (none, none)) b)
def msgBytes : Msg field (kem H) → Bytes
  | .hello h => helloBytes H h
  | .cts c => ctsBytes H c
  | .body _ b => bodyBytes b
/-- What the tag of a message reads before its body. -/
def headBytes : Msg field (kem H) → Bytes
  | .body hd _ => hd.1.elim [] str64 ++ hd.2.elim [] chainBytes
  | _ => []

end Refine.Nunatak.Keygen
