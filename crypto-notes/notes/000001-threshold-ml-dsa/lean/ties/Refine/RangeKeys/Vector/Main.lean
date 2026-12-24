import Refine.RangeKeys.Vector.Statement
import Refine.RangeKeys.Vector.Proof.Met
import Refine.RangeKeys.Proof.Combines
import Refine.RangeKeys.Proof.Card
import Refine.RangeKeys.Proof.Lives
import Fips204.Witness.Check
import Fips204.Witness.Xofs
import Fips204.Main
/-! # A signature of the crate's vectors verifies -/
namespace Refine.RangeKeys.Vector
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Fips204 Fips204.Witness Fips204.Keccak
set_option maxRecDepth 100000

/-- FIPS 204's Verify takes the stated signature, and refuses it on another message. -/
theorem verified : Verified :=
  ⟨verifies_spec (.inr (.inl rfl)) (by decide +kernel), verifies_spec (.inr (.inl rfl)) (by decide +kernel)⟩
/-- The key begins with the seed that the crate's label gives. -/
theorem seeded : Seeded := by
  have e : bytes range_keys.label.RHO.val = unhex "72616e67652d6b6579732f72686f" := by
    unfold range_keys.label.RHO; decide +kernel
  rw [Seeded, e, cshake256, map_cshake _ _ _ (by simp [unhex, unhex.go]) 32 (by omega), Fips204.Keccak.bytepad_fun,
    Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
/-- The translated verifier takes and refuses as the standard's does. -/
theorem onCode : OnCode := fun k now ctx M M' σ hk e h1 h2 c m m' s => by
  have le : Bound.Le .least Refine.Mldsa.used := by unfold Bound.Le; decide
  have yes := (Fips204.Main.monotone _ _ key [0] signature [] []).2.2.1 _ _ le _ verified.1
  have no := (Fips204.Main.monotone _ _ key [1] signature [] []).2.2.1 _ _ le _ verified.2
  beta_reduce at yes no
  have C := (cards Witness.quiet Witness.grp).2 k now ctx
  refine ⟨spec_mono (C M σ hk) fun b hb => hb.2 ⟨h1, h2, by rw [e, m, s, c]; exact yes⟩, spec_mono (C M' σ hk) fun b hb => ?_⟩
  cases b with
  | false => rfl
  | true => have := (hb.1 rfl).2.2; rw [e, m', s, c, no] at this; simp at this
/-- Some value holds the key in the form that the claim on the code asks for. -/
theorem met : Met := met_of key key_length (expands verified)

end Refine.RangeKeys.Vector
