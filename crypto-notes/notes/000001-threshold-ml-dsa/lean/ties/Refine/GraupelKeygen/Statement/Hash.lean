import Refine.GraupelKeygen.Statement.Calls
import Refine.GraupelReshare.Statement.Hash
import Rust.GraupelKeygenHash.Funs
/-! # The bodies of the hashes

The last six functions of src/hash.rs, and the hashes of graupel and graupel-reshare that key generation calls, are SHA3-512,
cSHAKE256 and KMACXOF256 on labelled, encoded inputs. So the laws on hashes hold for the crates' own code. A dealt point is
drawn with no bound on its tries, so its claim covers each stream that holds enough values, and no claim says that all do.
The digest, tags, pads, commitments and the streams of masks and errors are calls of moulin-core, which Refine.MoulinCore covers. -/
noncomputable section
namespace Refine.GraupelKeygen.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust Finset
open Refine.Graupel (ascii)
open Refine.Graupel.Hash (Stream two below xof hashBytes parts)
open Refine.GraupelFhe (Limbs prime)
open Fips204.Keccak (sha3 kmacXof256)

/-- The crates' own hashes, with the other calls of K. -/
@[reducible] def own (K : graupel_keygen.Ext) : graupel_keygen.Ext :=
  { K with
    toGraupelReshare := Refine.GraupelReshare.Hash.own K.toGraupelReshare
    hash_projection_row := graupel_keygen_hash.hash.projection_row
    hash_claim_weights := graupel_keygen_hash.hash.claim_weights
    hash_form_weights := graupel_keygen_hash.hash.form_weights
    hash_pair_key_half := graupel_keygen_hash.hash.pair_key_half
    hash_half := graupel_keygen_hash.hash.half
    hash_point := graupel_keygen_hash.hash.point }

def sha (label : String) (l : List Bytes) : Bytes := sha3 64 (hashBytes (label, l))
def kmac (key : Bytes) (label : String) (l : List Bytes) : Stream := kmacXof256 key (parts l) (ascii label)
/-- The stream of a label and a number under a coin, whose values enter in eight bytes each. -/
def onCoin (label : String) (sid : Bytes) (coin : List Moulin.Fp) (n : ℕ) : Stream :=
  xof label [sid, coin.flatMap fun x => le 8 x.val, two n]
/-- Value i of those below m that a stream gives. -/
def valueAt (m : ℕ) (f : Stream) (i : ℕ) : ZMod m := below m (i + 1) f (.last i)
structure Standard (U : Outside) : Prop where
  committee : ∀ T o keys, U.committee T o keys = sha "graupel/committee" (two T :: two keys.length :: le 8 o :: keys)
  pairHalf : ∀ s a b c low high, U.pairHalf s a b c low high = Mldsa.read (kmac s "graupel/keygen/pair" [two a, two b, c, low, high]) 0 32
  matrix : ∀ ρ, ∀ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ), U.matrix ρ = Fips204.toMat A
  half : ∀ seed kind n p, U.half seed kind n p = valueAt p (xof "graupel/uniform-half" [seed, kind, two n, le 4 p])
  projection : U.projection = onCoin "graupel/keygen/projection"
  claim : ∀ sid coin c p, U.claim sid coin c p = valueAt p (onCoin "graupel/keygen/claim" sid coin c)
  forms : ∀ sid coin, U.forms sid coin = valueAt _ (onCoin "graupel/keygen/forms" sid coin 0)
  keyId : ∀ x, U.keyId x = sha "graupel/key" [x]
  storedKey : ∀ k sid low high, U.storedKey k sid low high = Mldsa.read (kmac k "graupel/stored" [sid, two low, two high]) 0 32
  record : ∀ x keys, U.record x keys = sha "graupel/record" [x, keys]
  coinKey : ∀ hk h r, U.coinKey hk h r = Mldsa.read (kmac hk "graupel/coin-key" [h, r]) 0 32
/-- The stream f gives the residues of x in turn, prime after prime: try number t reads 28 bits of four bytes, and the
tries at n are those that are kept. -/
def Drawn (f : Stream) (x : ℕ → Graupel.ZQ) : Prop := ∃ at' : ℕ → ℕ, StrictMono at' ∧ ∀ n < 6 * 15420,
  let word (t : ℕ) := number (Mldsa.read f (4 * t) 4) % 2 ^ 28; let p := prime (n / 15420)
  word (at' n) = (x (n % 15420)).val % p ∧ ∀ t < at' n, (∀ m < n, at' m < t) → p ≤ word t

/-- Each stream of a point or of a pad holds enough values, and U reads them. -/
def Enough (U : Outside) : Prop := ∀ (pad : Bool) key sid i j dg, key.length = 32 → i ≤ 128 → j ≤ 128 → Drawn (kmac key
  (if pad then "graupel/keygen/encrypt" else "graupel/keygen/point") [sid, two i, two j, dg]) (U.point pad key sid i j dg)

/-- The crates' functions are the standard ones. -/
def Claim : Prop := (∀ U₀ : Outside, ∃ U, Standard U ∧ U.point = U₀.point ∧ ∀ K, @Hashes (own K) U ∧ (@Kems K U₀ → @Kems (own K) U) ∧
    (Enough U → @Points (own K) U) ∧ (@Forms K U₀ → @Forms (own K) U)) ∧
  ∀ (word key : Slice U8) sid (i j : Usize) dg (count : Usize) label x, bytes word.val = ascii label → word.val.length ≤ 32 →
    key.val.length = 32 → i.val ≤ 128 → j.val ≤ 128 → count.val = 15420 →
    Drawn (kmac (bytes key.val) label [bytes sid.val, two i.val, two j.val, bytes dg.val]) x →
    graupel_keygen_hash.hash.point word key sid i j dg count ⦃ v => Limbs 15420 v.val.val x ⦄
end Refine.GraupelKeygen.Hash
