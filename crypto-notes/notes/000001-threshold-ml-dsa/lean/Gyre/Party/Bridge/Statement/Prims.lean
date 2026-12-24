import Gyre.Party.Statement.Game
import Gyre.Keyed.Statement.Real
/-! # The bridge from bytes to typed inputs: the primitives

The primitives of `Gyre.Keyed` made from the fixed functions of the code. `Statement/Codec` has the one-to-one map from typed inputs of the oracle to
the bytes that hash.rs absorbs under each label. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical Finset
open Gyre.Engine (Setup Party Rows Ext Event)
open Gyre.Keyed (Key Digest Long Primitives)

abbrev Seed32 := Fin 32 → Fin 256
/-- Bytes and bits of a key, low bit first. A sum of keys is an exclusive or of bytes. -/
def bitsOf (b : Seed32) : Key := fun j => ((b ⟨j.val / 8, by omega⟩).val / 2 ^ (j.val % 8) : ℕ)
def bytesOf (k : Key) : Bytes := List.ofFn fun i : Fin 32 => byte (∑ t : Fin 8, (k ⟨8 * i.val + t.val, by omega⟩).val * 2 ^ t.val)
def keyOf (b : Bytes) : Key := bitsOf fun i => b.getD i.val 0
def digestOf (b : Bytes) : Digest := fun i => (b.getD i.val 0 : Fin 256)
def digestBytes (d : Digest) : Bytes := List.ofFn fun i => (d i : Fin 256)
/-- What the code asks of ML-KEM-1024 and of the identity signatures of ML-DSA-87: the sizes of keys, ciphertexts and signatures, that a key from a seed is valid, that a valid
key encapsulates, and that each ciphertext of the right size decapsulates under each seed. No standard is tied to `κ`. -/
structure Sizes (κ : Fixed) : Prop where
  kem : ∀ s : Seed, (κ.kemKey (List.ofFn s)).length = kemBytes ∧ κ.validKey (κ.kemKey (List.ofFn s))
  wraps : ∀ ek r, r.length = 32 → κ.validKey ek → ∃ c ∈ κ.encapsulate ek r, c.1.length = kemBytes ∧ c.2.length = 32
  decap : ∀ dk ct, dk.length = 64 → ct.length = kemBytes → ∃ k ∈ κ.decapsulate dk ct, k.length = 32
  vk : ∀ s : Seed32, (κ.keygen (List.ofFn s)).1.length = 2592
  sig : ∀ (s : Seed32) m r, r.length = 32 → (κ.sign (κ.keygen (List.ofFn s)).2 m r).length = sigBytes
/-- The primitives of the code. A signature draws 32 fresh bytes, and an encapsulation 32 bytes of coins. -/
def prims (κ : Fixed) : Primitives where
  sig := ⟨Bytes, Bytes, Bytes, (fun s : Seed32 => κ.keygen (List.ofFn s)) <$> sample (unif _),
    fun sk m => (fun r : Seed32 => some (κ.sign sk m (List.ofFn r))) <$> sample (unif _), fun vk m s => pure (κ.verify vk m s)⟩
  kem := ⟨Bytes, Bytes, Bytes, (fun s : Seed => (κ.kemKey (List.ofFn s), List.ofFn s)) <$> sample (unif _),
    fun ek => (fun k : Key => let c := (κ.encapsulate ek (bytesOf k)).getD (zeros kemBytes, zeros 32); (c.1, keyOf c.2)) <$> sample (unif _),
    fun dk ct => pure (keyOf ((κ.decapsulate dk ct).getD (zeros 32)))⟩
  checks vk m s := κ.verify vk m s
  opens dk ct := keyOf ((κ.decapsulate dk ct).getD (zeros 32))
  wrap ek k := let c := (κ.encapsulate ek (bytesOf k)).getD (zeros kemBytes, zeros 32); (c.1, keyOf c.2)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
instance (κ : Fixed) : Inhabited (prims κ).kem.CT := ⟨([] : Bytes)⟩
end Gyre.Party.Bridge
