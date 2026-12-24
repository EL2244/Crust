import Refine.MoulinCore.Proof.Sponge.FourJoin
import Refine.MoulinCore.Proof.Sponge.FourLanes
import Refine.MoulinCore.Proof.Sponge.Open
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP

/-- The calls on four lanes give what their models give. -/
theorem lanes_hold (X : moulin_core.Ext) (Y : moulin_core_hash.Ext) : Lanes X Y := by
  refine ⟨four_join (streams X), four_words, fun y rounds h hX => ?_⟩
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (lanes_code y rounds h)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (vec_spec ((List.range 32).flatMap fun j => le 8 (wordOfFour
    (fun l => X.shake256 (laneInput (Rust.bytes y.val) rounds.val l)) j)) (by have := Code.usize_big; simp [List.length_flatMap]; omega))
  rw [moulin_core.hash.lanes, if_pos h, ea, eb]
  refine congrArg ok (alloc.vec.Vec.ext _ _ (Rust.bytes_injective (ha.trans (.trans ?_ hb.symm))))
  exact List.flatMap_congr fun j _ => by rw [wordOfFour, wordOfFour, hX _ (Nat.mod_lt _ (by decide))]
end Refine.MoulinCore.Keccak
