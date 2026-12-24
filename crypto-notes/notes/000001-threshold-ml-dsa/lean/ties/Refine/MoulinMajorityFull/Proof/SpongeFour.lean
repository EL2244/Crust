import Refine.MoulinMajorityFull.Proof.SpongeFourJoin
import Refine.MoulinMajorityFull.Proof.SpongeFourLanes
import Refine.MoulinMajorityFull.Proof.SpongeOpen
open Rust
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP

theorem lanes_hold (X : MoulinMajority.Rust.Ext) : Lanes X := by
  refine ⟨four_join (streams X), four_words, fun y rounds h hX => ?_⟩
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (lanes_code y rounds h)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (vec_spec ((List.range 32).flatMap fun j => MoulinMajority.le 8 (wordOfFour
    (fun l => X.calls.shake256 (laneInput (bytes y.val) rounds.val l)) j)) (by have := Code.usize_big; simp [List.length_flatMap]; omega))
  rw [moulin_majority_full.hash.lanes, if_pos h, ea, eb]
  refine congrArg ok (alloc.vec.Vec.ext _ _ (bytes_injective (ha.trans (.trans ?_ hb.symm))))
  exact List.flatMap_congr fun j _ => by rw [wordOfFour, wordOfFour, X.calls.shake256_eq, hX _ (Nat.mod_lt _ (by decide))]
end Refine.MoulinMajorityFull.Keccak
