import Refine.Graupel.Statement.Readers
import Refine.Graupel.Proof.Start
/-! # The identifier of a key, and the readers of a share -/
namespace Refine.Graupel
open Aeneas Aeneas.Std Aeneas.Std.WP graupel
theorem held_spec (N : Usize) (x : Slice U8) (h : x.length = N.val) : key.held N x ⦃ z => z.val.val = x.val ⦄ := by
  unfold key.held
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Array.to_slice_mut, lift, bind_tc_ok]
  step as ⟨s, hs⟩
  subst hs
  rw [Array.from_slice_val _ _ (by simpa using h)]
theorem readers : Readers := ⟨held_spec, Keys.report_spec, fun C g h => group_id_spec C g h, fun k => by
  simp [key.KeyShare.impl.order, key.KeyShare.impl.committee, key.KeyShare.impl.group, key.KeyShare.impl.party,
    key.KeyShare.impl.share, key.KeyShare.impl.pair_keys, key.KeyShare.impl.coin_key,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref]⟩
end Refine.Graupel
