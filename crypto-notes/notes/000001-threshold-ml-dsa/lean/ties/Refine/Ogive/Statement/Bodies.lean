import Refine.Ogive.Statement.Values
import Refine.Rime.Statement.Bodies
import Rust.AllLiveHash.Funs
import Rust.NunatakHash.Funs
import Rust.OgiveHash.Funs
/-! # What the outside calls compute

Three calls of frame.rs, and the files of hashes in the crates below, are translated a second time, down to the Keccak permutation
of the crate mldsa. With these bodies the laws of Computes hold at SHAKE256, KMACXOF256, cSHAKE256 and FIPS 204, with loops cut at
the bounds of mldsa. So ML-KEM-1024 alone keeps a law, and no claim ties it to FIPS 203. -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Result Rust
open Rime.Tie (key dig)

/-- The calls of ML-KEM-1024 return and compute κ, on keys that passed their check and on ciphertexts of their length. -/
structure Kem [rime.Ext] (κ : Rime.Tie.Fns) : Prop where
  ek : ∀ d, rime.ext.kem_public d ⦃ r => bytes r.val = (κ.ek (dig d)).bytes ⦄
  valid : ∀ ek, ek.length = 1568 → rime.ext.kem_valid ek ⦃ r => r = κ.valid (fixed 1568 ek.val) ⦄
  enc : ∀ ek m, ek.length = 1568 → κ.valid (fixed 1568 ek.val) → rime.ext.encaps ek m
    ⦃ ct k => bytes ct.val = (κ.enc (fixed 1568 ek.val) (key m)).1.bytes ∧ key k = (κ.enc (fixed 1568 ek.val) (key m)).2 ⦄
  dec : ∀ d ct, ct.length = 1568 → rime.ext.decaps d ct ⦃ k => key k = κ.dec (dig d) (fixed 1568 ct.val) ⦄
/-- The instance with the translated bodies in place of all calls that Computes names, but those of ML-KEM. -/
abbrev translated (X : ogive.Ext) : ogive.Ext :=
  have : all_live_hash.Ext := {}
  have : ogive_hash.Ext := @ogive_hash.Ext.mk X.toAllLive X.toNunatak X.toRime
  { toAllLive := { X.toAllLive with hash_h := all_live_hash.hash.h }
    toNunatak := { X.toNunatak with
      hash_coin_words := nunatak_hash.hash.coin_words, hash_oracle_words := nunatak_hash.hash.oracle_words }
    toRime := Rime.Tie.hashed (Rime.Tie.keyed X.toRime)
    frame_Framed_new := fun form tag => do let f ← ogive_hash.frame.Framed.new form tag; ok ⟨f.sponge⟩
    frame_Framed_part := fun f x => do let f ← ogive_hash.frame.Framed.part ⟨f.sponge⟩ x; ok ⟨f.sponge⟩
    frame_Framed_open := fun f => ogive_hash.frame.Framed.open ⟨f.sponge⟩ }
/-- The functions of the standards, beside the functions κ for ML-KEM. The hash of framed inputs is SHAKE256, F is KMACXOF256,
identity keys are those of ML-DSA-87, and the weights come from cSHAKE256. -/
def standard (κ : Rime.Tie.Fns) : Fns :=
  ⟨Fips204.Keccak.shake256, κ.stock, fun a b => Fips204.Keccak.cshake256 (Rime.ascii "nunatak/coin") (a ++ b)⟩
def Bodies : Prop := ∀ (X : ogive.Ext) κ, @Kem X.toRime κ → @Computes (translated X) (standard κ)
end Refine.Ogive
