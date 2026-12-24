import Refine.Yedoma.Proof.Adders.FollowColumns
import Refine.Yedoma.Proof.Adders.FollowTables
import Refine.Yedoma.Proof.Adders.Add
import Refine.Yedoma.Proof.Adders.Tables
/-! # The claims on sums, products, adders and tables -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP

theorem addersFollow : AddersFollow := by
  intro C σ W S I G R T c s h l p a b n hl hp
  refine ⟨fun _ _ e => wires_follows T h l n rfl e, fun _ _ e => xor_follows T h l rfl e, fun _ _ e => no_follows T h a e,
    fun _ _ e => place_follows T h p l rfl rfl (by omega) (by omega) e, fun _ _ e => mul_follows T h a b e,
    fun _ _ e => every_follows T h l rfl e, fun _ _ e => equal_follows T h l rfl e,
    fun h16 _ _ e => spec_mono (onehot_follows T h l a h16 rfl e) fun _ x => ⟨x.1, x.2.1⟩,
    fun columns top hn hc _ _ e => spec_mono (add_follows T h columns n top hn hc rfl e) fun _ x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩⟩
theorem sumsHold : SumsHold := sums_hold
theorem addHolds : AddHolds := add_holds
theorem addersHold : AddersHold := ⟨sumsHold, addHolds⟩
end Refine.Yedoma.Proof
