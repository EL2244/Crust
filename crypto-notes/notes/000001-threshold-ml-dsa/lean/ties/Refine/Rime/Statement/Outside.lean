import Refine.Rime.Statement.World
import Refine.Gauss.Statement
import Refine.Mldsa.Abs
import Rust.Rime.Funs
/-! # The calls that leave the translated code

The files hash.rs and ext.rs are not translated with the protocol. Their functions are the fields of an instance X of the
class Ext, and the claims hold for each X that computes fixed functions in the sense below. ML-KEM-1024 is taken as total
functions, and no claim ties it to FIPS 203. Three calls of the shaped form are fields of Ext with no law. -/
noncomputable section
namespace Rime.Tie
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed

def key (a : Array U8 32#usize) : Key := fixed 32 a.val
def seed (a : Array U8 48#usize) : Seed := fixed 48 a.val
def dig (a : Array U8 64#usize) : Dig := fixed 64 a.val
/-- The crate's name of a row's suite. -/
def suiteName [Form] (ρ : Row) : params.Suite :=
  if Form.mode = .flags then .Flags65 else if ρ.dist = .uniform then .Masked65 else .Gaussian65
/-- The first n bytes of a stream. -/
def first (o : Encoding.Stream) (n : ℕ) : Bytes := (o.cut 0 n).bytes
/-- A length that leaves room below the largest word for the heads that the code puts before it. -/
def Room (n : ℕ) : Prop := n + 2 ^ 22 ≤ Usize.max

/-- X computes the functions φ and the streams O. The calls of ML-KEM return on keys that passed their check and on
ciphertexts of their length. -/
structure Computes [X : rime.Ext] (φ : Fns) {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) : Prop where
  shake256 : ∀ y out, hash.shake256 y out ⦃ r => bytes r.val = first (O.shake256 (bytes y.val)) out.length ⦄
  shake128 : ∀ y out, hash.shake128 y out ⦃ r => bytes r.val = first (O.shake128 (bytes y.val)) out.length ⦄
  f : ∀ k purpose (start : U32) (count : Usize) label, start.val + count.val ≤ 2 ^ 32 → count.val ≤ 2 ^ 16 → hash.f k purpose start count label
    ⦃ r => r.val.map (fun b => fixed 136 b.val) = (List.range count.val).map fun m => φ.F (key k) purpose.val (start.val + m) (dig label) ⦄
  identity : ∀ k, ext.identity k ⦃ r => bytes r.val = if φ.made (key k) then (φ.pub (key k)).bytes else [] ⦄
  sign : ∀ k ctx msg rnd, ctx.length < 256 → ext.sign k ctx msg rnd
    ⦃ r => r.map (bytes ·.val) = (φ.sign (key k) (bytes ctx.val) (bytes msg.val) (key rnd)).map B.bytes ⦄
  verify : ∀ vk ctx msg sig, ext.verify vk ctx msg sig ⦃ r => r = true ↔ vk.length = 2592 ∧ sig.length = 4627 ∧
    φ.verify (fixed 2592 vk.val) (bytes ctx.val) (bytes msg.val) (fixed 4627 sig.val) = true ⦄
  /-- The coordinator's last test is FIPS 204's Verify on the two streams, within the bounds of the crate mldsa. -/
  stock : ∀ set pk ctx msg sig, ext.verify_stock set pk ctx msg sig ⦃ r => r = true ↔ Fips204.verify (Refine.Mldsa.par set) (xof O)
    Refine.Mldsa.used (bytes pk.val) (bytes msg.val) (bytes sig.val) (bytes ctx.val) = some (some true) ⦄
  ek : ∀ d, ext.kem_public d ⦃ r => bytes r.val = (φ.ek (dig d)).bytes ⦄
  valid : ∀ ek, ek.length = 1568 → ext.kem_valid ek ⦃ r => r = φ.valid (fixed 1568 ek.val) ⦄
  enc : ∀ ek m, ek.length = 1568 → φ.valid (fixed 1568 ek.val) → ext.encaps ek m
    ⦃ ct k => bytes ct.val = (φ.enc (fixed 1568 ek.val) (key m)).1.bytes ∧ key k = (φ.enc (fixed 1568 ek.val) (key m)).2 ⦄
  dec : ∀ d ct, ct.length = 1568 → ext.decaps d ct ⦃ k => key k = φ.dec (dig d) (fixed 1568 ct.val) ⦄
end Rime.Tie
