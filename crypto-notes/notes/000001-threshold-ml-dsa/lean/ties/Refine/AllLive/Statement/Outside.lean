import Refine.AllLive.Statement.Bytes
import Refine.Mldsa.Abs
import Fips204.Statement.Model
import Rust.AllLive.Funs
/-! # The calls that leave the translated code

The files hash.rs and ext.rs are not translated with the protocol. Their functions are the fields of an instance X of the
class Ext, and the claims hold for each X that computes some functions O and φ in the sense below, on inputs and outputs
up to the sizes written here, which cover all calls of the code. The crates mldsa and gauss are translated with the
protocol, and the calls into them hash nothing.

Computes asks that these calls return. An instance that panics on one such input computes no O and φ, so all claims are
silent on it. That ext.rs, with its two calls of expect, does not panic there is a premise. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row keyOf)
open Rime (B Key)
open Refine.Mldsa (Poly AllRed IsMatrix)

def key (a : Array U8 32#usize) : Key := fixed 32 a.val
def seed (a : Array U8 48#usize) : Seed := fixed 48 a.val
def dig (a : Array U8 64#usize) : Dig := fixed 64 a.val
/-- The first n bytes of a stream. -/
def first (o : Stream) (n : ℕ) : Bytes := List.ofFn (o.cut 0 n)
/-- The first count blocks of 136 bytes of a stream. -/
def blocks (o : Stream) (count : ℕ) : List Bytes := (List.range count).map fun m => List.ofFn (o.cut (136 * m) 136)

/-- Word p of a run of polynomials. -/
def word (v : List Poly) (p : ℕ) : ℕ := ((v[p / 256]!).val[p % 256]!).val
/-- The first n polynomials as residues. -/
def fqs (n : ℕ) (v : List Poly) : Vec n Fq := fun i => (word v i.val : Fq)
/-- The n polynomials of v have words below q, and hold the integers x mod± q. -/
def Centred (n : ℕ) (v : List Poly) (x : Vec n ℤ) : Prop := v.length = n ∧ AllRed v n ∧ ∀ i, modpm (word v i.val) q = x i
/-- The code's matrix holds the transform of A. -/
def IsMat (m : mldsa.ring.Matrix) (A : Mat) : Prop :=
  ∃ B : Vector (Vector Fips204.Rq 5) 6, IsMatrix m B ∧ Fips204.toMat B = A

/-- X computes the functions O in hash.rs and φ in ext.rs. The calls of ML-KEM return on keys that passed their check and
on ciphertexts of their length. -/
structure Computes [X : all_live.Ext] (φ : Fns) (O : Oracles) : Prop where
  h : ∀ a b : Slice U8, hash.h a b ⦃ v => fixed 256 v.val = O.fips (bytes a.val ++ bytes b.val) ⦄
  matrix : ∀ rho, hash.matrix rho ⦃ m => IsMat m (O.mat (key rho)) ⦄
  secret : ∀ s (one two : Slice Poly), one.length = 5 → two.length = 6 → hash.secret s one two ⦃ one' two' =>
    Centred 5 one'.val (keyOf (O.key (dig s))).1 ∧ Centred 6 two'.val (keyOf (O.key (dig s))).2 ⦄
  deal : ∀ s (purpose : U8) (party draw : U16) (len : Usize), len.val ≤ 2 ^ 20 → hash.deal s purpose party draw len ⦃ v =>
    bytes v.val = first (O.h "deal" (bytes s.val ++ [byte purpose] ++ le16 party.val ++ le16 draw.val)) len.val ⦄
  parcel_pad : ∀ ss (len : Usize), len.val ≤ 2 ^ 20 → hash.parcel_pad ss len ⦃ v =>
    bytes v.val = first (O.h "parcel-pad" (bytes ss.val)) len.val ⦄
  parcel_tag : ∀ ss (party : U16) (head hidden : Slice U8), head.length ≤ 2 ^ 30 → hidden.length ≤ 2 ^ 30 →
    hash.parcel_tag ss party head hidden ⦃ v =>
    bytes v.val = first (O.h "parcel-tag" (bytes ss.val ++ le16 party.val ++ bytes head.val ++ bytes hidden.val)) 32 ⦄
  parcel_digest : ∀ p : Slice U8, p.length ≤ 2 ^ 30 → hash.parcel_digest p ⦃ v =>
    bytes v.val = first (O.h "parcel" (bytes p.val)) 32 ⦄
  group : ∀ b : Slice U8, b.length ≤ 2 ^ 30 → hash.group b ⦃ v => bytes v.val = first (O.h "group" (bytes b.val)) 64 ⦄
  token : ∀ gid (party : U16) k fresh, hash.token gid party k fresh ⦃ v =>
    bytes v.val = first (O.h "token" (bytes gid.val ++ le16 party.val ++ bytes k.val ++ bytes fresh.val)) 64 ⦄
  nonce : ∀ tk (k : U16) (count : Usize), count.val ≤ 2 ^ 12 → hash.nonce tk k count ⦃ v =>
    v.val.map (fun b => bytes b.val) = blocks (O.h "nonce" (bytes tk.val ++ le16 k.val)) count.val ⦄
  seed : ∀ tk, hash.seed tk ⦃ v => bytes v.val = first (O.h "seed" (bytes tk.val)) 48 ⦄
  commit : ∀ gid (party : U16) (sd : Slice U8), sd.length ≤ 2 ^ 30 → hash.commit gid party sd ⦃ v =>
    bytes v.val = first (O.h "commit" (bytes gid.val ++ le16 party.val ++ bytes sd.val)) 64 ⦄
  commit_pad : ∀ gid (party : U16) (sd : Slice U8) (k : U16) (len : Usize), sd.length ≤ 2 ^ 30 → len.val ≤ 2 ^ 20 →
    hash.commit_pad gid party sd k len ⦃ v =>
    bytes v.val = first (O.h "commit-pad" (bytes gid.val ++ le16 party.val ++ bytes sd.val ++ le16 k.val)) len.val ⦄
  session : ∀ gid mu (digests sum : Slice U8), digests.length ≤ 2 ^ 30 → sum.length ≤ 2 ^ 30 →
    hash.session gid mu digests sum ⦃ v =>
    bytes v.val = first (O.h "session" (bytes gid.val ++ bytes mu.val ++ bytes digests.val ++ bytes sum.val)) 64 ⦄
  label : ∀ ssid (hashes : Slice U8), hashes.length ≤ 2 ^ 30 → hash.label ssid hashes ⦃ v =>
    bytes v.val = first (O.h "label" (bytes ssid.val ++ bytes hashes.val)) 64 ⦄
  pad : ∀ tk lb (draw : U16) (count : Usize), count.val ≤ 2 ^ 12 → hash.pad tk lb draw count ⦃ v =>
    v.val.map (fun b => bytes b.val) = blocks (O.h "score-pad" (bytes tk.val ++ bytes lb.val ++ le16 draw.val)) count.val ⦄
  coins : ∀ tk lb (len : Usize), len.val ≤ 2 ^ 20 → hash.coins tk lb len ⦃ v =>
    bytes v.val = first (O.h "coin" (bytes tk.val ++ bytes lb.val)) len.val ⦄
  mask : ∀ (pair : Slice U8) lb (k : U16) (len : Usize), pair.length ≤ 2 ^ 30 → len.val ≤ 2 ^ 20 →
    hash.mask pair lb k len ⦃ v =>
    bytes v.val = first (O.h "mask" (bytes pair.val ++ bytes lb.val ++ le16 k.val)) len.val ⦄
  kem_len : ext.KEM ⦃ n => n.val = 1568 ⦄
  ek : ∀ d, ext.kem_public d ⦃ v => bytes v.val = bs (φ.ek (dig d)) ⦄
  valid : ∀ ek : Slice U8, ext.kem_valid ek ⦃ b => b = (decide (ek.length = 1568) && φ.valid (fixed 1568 ek.val)) ⦄
  enc : ∀ (ek : Slice U8) m, ek.length = 1568 → φ.valid (fixed 1568 ek.val) → ext.encaps ek m
    ⦃ v => bytes v.1.val = bs (φ.enc (fixed 1568 ek.val) (key m)).1 ∧ key v.2 = (φ.enc (fixed 1568 ek.val) (key m)).2 ⦄
  dec : ∀ d (ct : Slice U8), ct.length = 1568 → ext.decaps d ct ⦃ k => key k = φ.dec (dig d) (fixed 1568 ct.val) ⦄
  dealing : ∀ s (row : Array U8 3#usize) (keys : Slice (alloc.vec.Vec U8)), hash.dealing s row keys ⦃ v =>
    bytes v.val = first (O.h "dealing" (bytes s.val ++ bytes row.val ++ (owned keys.val).flatten)) 64 ⦄
end AllLive.Tie
