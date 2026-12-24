import Refine.RangeKeys.Statement
import Refine.Nilas.Statement.Bodies
/-!
# The crate with its own hashes

The claims hold for all answers of the calls that Runs names. Here the crate's own bodies of the hashes and of ML-DSA stand
in these calls. ML-KEM lies outside this tie and is any four calls that return with its lengths. The stream of values has no
bound on its loop, so the claim takes as given that cSHAKE256 never runs out of values below q.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust Spec

structure Kem where
  (key : A64 → Result (alloc.vec.Vec U8)) (valid : Slice U8 → Result Bool)
  (encaps : Slice U8 → A32 → Result (Option (alloc.vec.Vec U8 × A32))) (decaps : A64 → Std.Array U8 1568#usize → Result A32)
def Kem.Returns (K : Kem) : Prop := (∀ s, K.key s ⦃ k => k.val.length = 1568 ⦄) ∧ (∀ k, K.valid k ⦃ _ => True ⦄) ∧
  (∀ k r, K.encaps k r ⦃ y => ∀ z ∈ y, z.1.val.length = 1568 ⦄) ∧ ∀ s c, K.decaps s c ⦃ _ => True ⦄
/-- The crate's bodies as its outside calls. -/
@[reducible] def made (K : Kem) : range_keys.Ext := { Refine.Nilas.made with
  ext_valid_key := K.valid, ext_open := ok, ext_kem_key := K.key, ext_decapsulate := K.decaps, ext_encapsulate := K.encaps
  hash_g_values := range_keys_hash.hash.g_values }
/-- **The bodies meet Runs** on the functions of the standards, which have the lengths that the game asks. -/
def Joins : Prop := (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) → ∀ K : Kem, K.Returns →
  ∃ O : Oracles, Refine.Nilas.IsReal O.toOracles ∧ Runs (made K) O ∧ Code.Lengths O

end Refine.RangeKeys
