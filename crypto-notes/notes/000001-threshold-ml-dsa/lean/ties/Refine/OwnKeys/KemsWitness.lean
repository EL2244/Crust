import Refine.OwnKeys.Crate
/-! # The premise on the calls of ext.rs can be met -/
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result own_key_timelock OwnKeysHash

/-- For each KEM and each test of keys, some outside calls compute them. -/
theorem kems_met (k : MlKem) (valid : Key → Bool) : ∃ K : Ext, Kems K k valid :=
  ⟨{ calls (N := 0) (Nat.zero_le _) k (Classical.arbitrary _) with
      ext_keygen := fun s => ok (k.keygen s), ext_public_key := fun s => ok (k.keygen s).1,
      ext_valid_key := fun e => ok (valid e), ext_encaps := fun e m => ok (k.encaps e m),
      ext_decaps := fun d c => ok (k.decaps d c) },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Refine.OwnKeys
