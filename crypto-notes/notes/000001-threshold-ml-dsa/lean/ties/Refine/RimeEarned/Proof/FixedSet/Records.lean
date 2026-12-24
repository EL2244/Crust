import Refine.RimeEarned.Proof.FixedSet.Group
/-! # The claims on descriptions, Check and Recover -/
namespace Refine.RimeEarned.FixedSet
theorem recovers_all : Recovers := fun _ C =>
  ⟨identity_key_spec C, fun _ _ title keys h => describe_spec C h title keys, description_id_spec C, group_spec C, recover_spec C,
    open_box_spec C, fun _ _ i s h hi hs => load_spec C h i hi s hs⟩
end Refine.RimeEarned.FixedSet
