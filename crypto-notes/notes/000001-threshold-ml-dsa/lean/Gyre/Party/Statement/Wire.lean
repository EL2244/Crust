import Gyre.Band.Engine.Statement
import Fips204.Statement.Algorithms
/-! # Gyre's party on bytes: formats, records and dealings

This folder says what a party computes, byte for byte. It runs the programs of `Gyre.Engine` (`keygen`, `sign`, and the
program of a resharing) on its own shares. Hashes, ML-KEM and the identity signatures are the fields of `Oracles`, which
are any functions. Parties go by their numbers `1, …, N`, which are also their points. -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Ext)

/-- The calls that leave the protocol's logic. The arguments `k sid i l` are a key, a batch and a pair of parties. -/
structure Oracles where
  /-- The digest of bytes, under a number for each kind of input. They are public, but for those of a stored share. -/
  (digest : ℕ → Bytes → Bytes) (linkKemSeed kemKey : Bytes → Bytes) (view : Bytes → ℕ → Bytes → Bytes) (challenge : Bytes → Ext Fq)
  (linkCoins : Bytes → Bytes → Bytes) (batchSeed nonce spareSeed hedgeSeed : Bytes → Bytes → Bytes → Bytes)
  (hedge : Bytes → ℕ → Bytes) (signCoins : Bytes → Bytes → Bytes → Bytes → Bytes)
  (sessionSeed : Bytes → Bytes → ℕ → Bytes) (dealtKey keyName spareCoins padHalf tagKey : Bytes → Bytes → ℕ → ℕ → Bytes)
  /-- The mask on a dealt key, under a spare key or on a link, from a secret, the batch, the pair, the key's name and the ciphertext. -/
  (keyMask : Bool → Bytes → Bytes → ℕ → ℕ → Bytes → Bytes → Bytes)
  (tag : Bytes → Bytes → ℕ → ℕ → Bytes → Bytes) (points : Bytes → Bytes → ℕ → ℕ → ℕ → Fq)
  /-- The pads of a pair, under a name and a block. -/
  (pads : Bytes → Bytes → ℕ → ℕ → Bytes → ℕ → ℕ → Fq)
  /-- The pads on a share for a newcomer, under a view and a ciphertext. -/
  (givePad : Bytes → Bytes → ℕ → ℕ → Bytes → Bytes → ℕ → Fq)
  (validKey : Bytes → Prop) (encapsulate : Bytes → Bytes → Option (Bytes × Bytes)) (decapsulate : Bytes → Bytes → Option Bytes)
  /-- Signing and verifying, on a key, a context string and a message. -/
  (sign : Bytes → Bytes → Bytes → Bytes → Bytes) (verify : Bytes → Bytes → Bytes → Bytes → Prop)

/-! ## Formats -/
def byte (n : ℕ) : Fin 256 := .ofNat 256 n
def text (s : String) : Bytes := s.toList.map fun c => byte c.toNat
def zeros (n : ℕ) : Bytes := List.replicate n 0
/-- The `n` bytes from place `i`. -/
def cut (b : Bytes) (i n : ℕ) : Bytes := (b.drop i).take n
def xor (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b
/-- The number that bytes spell, low end first, and four bytes for a number. -/
def number (b : Bytes) : ℕ := b.foldr (fun x n => x.val + 256 * n) 0
def word (n : ℕ) : Bytes := (List.range 4).map fun j => byte (n / 256 ^ j)
def packedLen (n : ℕ) : ℕ := (23 * n + 7) / 8
/-- Values of 23 bits each, low end first. -/
def pack (v : List Fq) : Bytes :=
  (List.range (packedLen v.length)).map fun j => byte (v.foldr (fun x n => x.val + 2 ^ 23 * n) 0 / 256 ^ j)
/-- The `n` values whose packing stands at place `i`. -/
def unpack (b : Bytes) (i n : ℕ) : Option (List Fq) :=
  if h : i ≤ b.length ∧ ∃ v : List Fq, v.length = n ∧ pack v = cut b i (packedLen n) then some h.2.choose else none
def putParties (l : List ℕ) : Bytes := byte l.length :: l.map byte
/-- The rising list of parties at place `i`, all from the list `within`. -/
def parties (b : Bytes) (i : ℕ) (within : List ℕ) : Option (List ℕ) :=
  let l := (cut b (i + 1) (b.getD i 0).val).map Fin.val
  if i < b.length ∧ l.length = (b.getD i 0).val ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, 0 < x ∧ x ∈ within then some l else none
def upTo (n : ℕ) : List ℕ := List.range' 1 n
/-- The first `keep` bytes of `n` records of `size` bytes from place `i`. -/
def heads (b : Bytes) (i n keep size : ℕ) : Bytes := (List.range n).flatMap fun k => cut b (i + k * size) keep
/-- Bytes of a KEM key or ciphertext, an identity signature, a sealed key, a hello without its signature, and the head of a parcel. -/
abbrev kemBytes := 1568
abbrev sigBytes := 4627
abbrev sealBytes := 1600
abbrev helloHead := 1632
abbrev parcelHead := 1664

/-! ## Interpolation -/
/-- The Lagrange weight of the point `i` among the points `P`, at `x`. -/
def weight (P : List ℕ) (x i : ℕ) : Fq := ((P.erase i).map fun j => ((x : Fq) - j) * ((i : Fq) - j)⁻¹).prod
/-- The values at `x` of the `n` polynomials that take the vectors `v` at the points `P`. -/
def through (P : List ℕ) (v : List (List Fq)) (x n : ℕ) : List Fq :=
  (List.range n).map fun c => ((P.zip v).map fun a => weight P x a.1 * a.2.getD c 0).sum
/-- `χ + ∑_t γ^(t+1) p_t`, where the last 16 values are the mask `χ`. -/
def total (γ : Ext Fq) (v : List Fq) : Ext Fq :=
  Ext.read (v.getD · 0) (v.length - 16) + ∑ t ∈ range (v.length - 16), v.getD t 0 • γ.pow (t + 1)
/-- Extraction: each row of the dealers `D` gives `|D| - f` values. -/
def tape (D : List ℕ) (v : List (List Fq)) (f : ℕ) (x : ℕ) : Fq :=
  ((D.zip v).map fun a => (a.1 : Fq) ^ (x % (D.length - f)) * a.2.getD (x / (D.length - f)) 0).sum

/-! ## Records -/
structure Committee where (f T : ℕ) (label origin parent : Bytes) (keys links : List Bytes)
/-- A key with the name of one sharing of it. -/
structure Sharing where (rho : Rho) (t : Vec 6 Fq) (name : Bytes)
inductive Kind | keygen | sign | reshare
structure Task where
  (kind : Kind) (who : Committee) (sharing : Option Sharing) (attempts atOnce : ℕ) (wide : Bool) (target : Option Committee)
/-- What a party stores for a key. -/
structure Share where (sharing : Sharing) (committee : Bytes) (party : ℕ) (wide : Bool) (s1 : Vec 5 Fq) (link : Bytes)
/-- An identity key, the key for the coins of its signatures, and the fresh bytes that the current call adds to them. -/
structure Identity where (vk sk coins fresh : Bytes)
variable (O : Oracles)

def Identity.sign (me : Identity) (purpose : String) (what : Bytes) : Bytes :=
  O.sign me.sk (text purpose) what (O.signCoins me.coins (O.digest 10 me.vk) me.fresh what)
def Committee.signed (c : Committee) (i : ℕ) (purpose : String) (what sig : Bytes) : Prop :=
  O.verify (c.keys.getD (i - 1) []) (text purpose) what sig
/-- The parties `l` signed one digest, and their signatures lie in a row from place `i`. -/
def Committee.allSigned (c : Committee) (l : List ℕ) (purpose : String) (what b : Bytes) (i : ℕ) : Prop :=
  ∀ k < l.length, c.signed O (l.getD k 0) purpose what (cut b (i + k * sigBytes) sigBytes)
def Committee.linkKey (c : Committee) (i : ℕ) : Bytes := (c.links.getD (i - 1) []).take kemBytes
def Committee.all (c : Committee) : List ℕ := upTo c.keys.length
def Committee.purpose (c : Committee) : Bytes := O.digest 1 (c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten)
def Committee.name (c : Committee) : Bytes := O.digest 2 (c.purpose O ++ c.all.flatMap c.linkKey)
def Committee.Valid (c : Committee) : Prop :=
  1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.keys.length ∧ c.keys.length ≤ 128 ∧ c.links.length = c.keys.length ∧ c.keys.Nodup ∧
  (c.all.map c.linkKey).Nodup ∧
  ∀ i ∈ c.all, (c.keys.getD (i - 1) []).length = 2592 ∧ (c.links.getD (i - 1) []).length = kemBytes + sigBytes ∧
    O.validKey (c.linkKey i) ∧
    c.signed O i "gyre/link" (O.digest 3 (c.purpose O ++ c.linkKey i)) ((c.links.getD (i - 1) []).drop kemBytes)
/-- The signed link key of a link seed, for the record of a committee with this purpose. -/
def linkRecord (me : Identity) (link purpose : Bytes) : Bytes :=
  let ek := O.kemKey (O.linkKemSeed link)
  ek ++ me.sign O "gyre/link" (O.digest 3 (purpose ++ ek))
def keyName (rho : Rho) (t : Vec 6 Fq) : Bytes := O.digest 4 (List.ofFn rho ++ pack (List.ofFn t))
/-- The sharing that a batch makes, named by the batch, its last view and the key. -/
def made (sid V : Bytes) (rho : Rho) (t : Vec 6 Fq) : Sharing := ⟨rho, t, O.digest 5 (sid ++ V ++ keyName O rho t)⟩
def Share.bytes (s : Share) : Bytes := byte s.party :: s.committee ++ s.sharing.name ++ List.ofFn s.sharing.rho ++ s.link ++ [byte s.wide.toNat] ++
  pack (List.ofFn s.sharing.t) ++ pack (List.ofFn s.s1)

def Task.Valid (x : Task) : Prop :=
  x.who.Valid O ∧ (x.target.isSome ↔ x.kind = .reshare) ∧ (∀ c ∈ x.target, c.Valid O ∧ c.parent = x.who.name O) ∧ (x.sharing.isSome ↔ x.kind ≠ .keygen) ∧
  (∀ c ∈ x.target, ∀ s ∈ x.sharing, c.origin = s.name) ∧ (x.kind = .keygen → x.who.origin = zeros 64 ∧ x.who.parent = zeros 64) ∧
  (x.kind = .sign → 1 ≤ x.attempts ∧ x.attempts ≤ 64 ∧ 1 ≤ x.atOnce ∧ x.atOnce ≤ 8)
def Task.name (x : Task) : Bytes :=
  O.digest 7 ([byte (match x.kind with | .keygen => 0 | .sign => 1 | .reshare => 2), byte x.attempts, byte x.atOnce, byte x.wide.toNat] ++
    x.who.name O ++ x.sharing.elim [] (fun s => s.name ++ keyName O s.rho s.t) ++ x.target.elim [] (·.name O))
/-- More than `f` parties signed that the key generation `x` made a key with the encoding `pk` under the name of `s`. The other fields of `s` are not read. -/
def Task.Certified (x : Task) (s : Sharing) (pk b : Bytes) : Prop := x.Valid O ∧ x.kind = .keygen ∧ ∃ l ∈ parties b 0 x.who.all,
  x.who.f < l.length ∧ b.length = 1 + l.length * (1 + sigBytes) ∧
  x.who.allSigned O l "gyre/certificate" (O.digest 6 (x.name O ++ pk ++ s.name)) b (1 + l.length)
def Task.suite (x : Task) : Engine.Suite := if x.wide then Band.Engine.band else Engine.gyre
/-- The values that a full batch takes, and the rows that each of `m` listed parties deals. -/
def Task.values (x : Task) : ℕ := match x.kind with
  | .keygen => 2944 + 11544 | .sign => 2944 + x.attempts * x.suite.len | .reshare => x.target.elim 0 (·.f * 1280)
def Task.rows (x : Task) (m : ℕ) : ℕ := x.values ⌈/⌉ ((if x.kind = .sign then m else x.who.T) - x.who.f)
/-- The attempts that `n` extracted values fill. -/
def Task.fit (x : Task) (n : ℕ) : ℕ := min x.attempts ((n - 2944) / x.suite.len)

/-! ## Batches, sealed keys and dealings -/
/-- The name of a batch, the listed parties with their spare keys, the objections `(by, against)` among them, the degree and the
length of a dealt vector. -/
structure Batch where (sid : Bytes) (listed : List ℕ) (spare : List Bytes) (objections : List (ℕ × ℕ)) (f len : ℕ)
def objectionText (c : Committee) (by' against : ℕ) : Bytes := O.digest 11 (c.linkKey by' ++ c.keys.getD (against - 1) [])
/-- The objections that fill the bytes from place `i`, if they rise, lie among the parties `within` and are signed. -/
def objections (c : Committee) (within : List ℕ) (b : Bytes) (i : ℕ) : Option (List (ℕ × ℕ)) :=
  let l := (List.range ((b.length - i) / (2 + sigBytes))).map fun k => cut b (i + k * (2 + sigBytes)) (2 + sigBytes)
  let pair (r : Bytes) : ℕ × ℕ := ((r.getD 0 0).val, (r.getD 1 0).val)
  if i ≤ b.length ∧ (b.length - i) % (2 + sigBytes) = 0 ∧ (l.map fun r => 256 * (pair r).1 + (pair r).2).Pairwise (· < ·) ∧
      ∀ r ∈ l, (pair r).1 ≠ (pair r).2 ∧ (pair r).1 ∈ within ∧ (pair r).2 ∈ within ∧
        c.signed O (pair r).1 "gyre/objection" (objectionText O c (pair r).1 (pair r).2) (r.drop 2)
  then some (l.map pair) else none
def helloText (task : Bytes) (i : ℕ) (head : Bytes) : Bytes := O.digest 12 (task ++ byte i :: head)
/-- The batch that a first message names: from `T` to `T + f` parties, their signed hellos, and objections. Its name reads no signature. -/
def batchOf (x : Task) (b : Bytes) : Option Batch := do
  let listed ← parties b 0 x.who.all
  let m := listed.length; let size := helloHead + sigBytes; let stop := 1 + m * (1 + size)
  let hello (k : ℕ) := cut b (1 + m + k * size) size
  let objs ← objections O x.who listed b stop
  if x.who.T ≤ m ∧ m ≤ x.who.T + x.who.f ∧ ∀ k < m, O.validKey (cut (hello k) 64 kemBytes) ∧
      x.who.signed O (listed.getD k 0) "gyre/hello" (helloText O (x.name O) (listed.getD k 0) ((hello k).take helloHead))
        ((hello k).drop helloHead)
  then some ⟨O.digest 13 (x.name O ++ b.take (1 + m) ++ heads b (1 + m) m helloHead size ++ heads b stop objs.length 2 (2 + sigBytes)),
    listed, (List.range m).map fun k => cut (hello k) 64 kemBytes, objs, x.who.f, x.rows m + 16⟩
  else none
variable (B : Batch)
/-- The `f + 1` listed parties that follow the dealer cyclically, in rising order. They read their points from a stream. -/
def Batch.seeded (i : ℕ) : List ℕ := B.listed.filter fun l =>
  let gap := (B.listed.idxOf l + B.listed.length - B.listed.idxOf i) % B.listed.length
  1 ≤ gap ∧ gap ≤ B.f + 1
def Batch.headerLen : ℕ := 64 * B.listed.length + packedLen (16 * (B.f + 1))
def Batch.parcelLen (i l : ℕ) : ℕ := if i = l then 0 else if l ∈ B.seeded i then parcelHead else parcelHead + packedLen B.len
def Batch.named (kind i : ℕ) (b : Bytes) : Bytes := O.digest kind (B.sid ++ byte i :: b)
def Batch.gamma (i : ℕ) (header : Bytes) : Ext Fq := O.challenge (B.named O 15 i (header.take (64 * B.listed.length)))
def Batch.stream (k : Bytes) (i l : ℕ) : List Fq := (List.range B.len).map (O.points k B.sid i l)
/-- A ciphertext, and the dealer's key for `l` under a mask from its secret. -/
def Batch.seal (spare : Bool) (seed : Bytes) (i l : ℕ) : Option (Bytes × Bytes) → Bytes
  | some (ct, secret) => let k := O.dealtKey seed B.sid i l
    ct ++ xor k (O.keyMask spare secret B.sid i l (O.keyName k B.sid i l) ct)
  | none => zeros sealBytes
/-- The same under a fresh encapsulation to the spare key of `l`. -/
def Batch.fresh (seed : Bytes) (i l : ℕ) : Bytes :=
  B.seal O true seed i l (O.encapsulate (B.spare.getD (B.listed.idxOf l) []) (O.spareCoins seed B.sid i l))
/-- The one encapsulation from the holder of a link seed to a link key. -/
def linkTo (link ek : Bytes) : Option (Bytes × Bytes) := O.encapsulate ek (O.linkCoins link (O.digest 9 ek))
/-- One sealed key for each listed party: fresh for those that have objected to the dealer, and else on the link. -/
def Batch.seals (c : Committee) (i : ℕ) (seed link : Bytes) : List Bytes := B.listed.map fun l =>
  if l = i then zeros sealBytes else if (l, i) ∈ B.objections then B.fresh O seed i l
  else B.seal O false seed i l (linkTo O link (c.linkKey l))
/-- The key in a seal, if it has the given name. -/
def Batch.unseal (spare : Bool) (i l : ℕ) (kemSeed sealed name : Bytes) : Option Bytes := do
  let secret ← O.decapsulate kemSeed (sealed.take kemBytes)
  let k := xor (cut sealed kemBytes 32) (O.keyMask spare secret B.sid i l name (sealed.take kemBytes))
  if O.keyName k B.sid i l = name then some k else none
structure Dealing where (header : Bytes) (parcels : List Bytes) (own : List Fq)
/-- The streams of the seeded parties fix the polynomials. Each other party gets its points less its stream. -/
def Batch.deal (i : ℕ) (seed : Bytes) (seals : List Bytes) : Dealing :=
  let key (l : ℕ) := O.dealtKey seed B.sid i l
  let streams := (B.seeded i).map fun l => B.stream O (key l) i l
  let parcels := (B.listed.zip seals).map fun (l, s) => if l = i then [] else s ++ O.keyName (key l) B.sid i l ++
    if l ∈ B.seeded i then [] else pack (List.zipWith (· - ·) (through (B.seeded i) streams l B.len) (B.stream O (key l) i l))
  let digests := parcels.flatMap (O.digest 16)
  ⟨digests ++ pack (streams.flatMap fun s => List.ofFn (total (B.gamma O i digests) s)), parcels,
    through (B.seeded i) streams i B.len⟩
/-- The header parses, and the parcel has its form and the digest that the header names. -/
def Batch.Fits (i l : ℕ) (header parcel : Bytes) : Prop :=
  header.length = B.headerLen ∧ (unpack header (64 * B.listed.length) (16 * (B.f + 1))).isSome ∧
  parcel.length = B.parcelLen i l ∧ O.digest 16 parcel = cut header (64 * B.listed.idxOf l) 64 ∧
  (l ∉ B.seeded i → (unpack parcel parcelHead B.len).isSome)
/-- The points of `l` under the key `k`, if the key has its name and the points give the dealer's sum at `l`. -/
def Batch.receive (i l : ℕ) (header parcel k : Bytes) : Option (List Fq) :=
  let v := if l ∈ B.seeded i then B.stream O k i l
    else List.zipWith (· + ·) (B.stream O k i l) ((unpack parcel parcelHead B.len).getD [])
  let sums := (unpack header (64 * B.listed.length) (16 * (B.f + 1))).getD []
  if O.keyName k B.sid i l = cut parcel sealBytes 64 ∧ List.ofFn (total (B.gamma O i header) v) =
    through (B.seeded i) ((List.range (B.f + 1)).map fun j => (sums.drop (16 * j)).take 16) l 16 then some v else none
end Gyre.Party
