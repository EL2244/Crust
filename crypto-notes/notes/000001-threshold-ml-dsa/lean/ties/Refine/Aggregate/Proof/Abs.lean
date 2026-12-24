import Refine.Aggregate.Statement.Values
import Rust.AggregateVerify.Types.ApiPublicKey
open Aggregate.Iop.Fields Refine.Aggregate

namespace Aggregate.Reader
open Aeneas Aeneas.Std Aggregate.Iop

noncomputable def _root_.Refine.Aggregate.toK (x : U64) : K := word x.val
noncomputable def _root_.Refine.Aggregate.toE2 (z : Array U64 2#usize) : E2 := of2 z.val[0]!.val z.val[1]!.val
noncomputable def _root_.Refine.Aggregate.pt2 (l : List (Array U64 2#usize)) : ℕ → E2 := pt (l.map toE2)
noncomputable def _root_.Refine.Aggregate.pt4 (l : List (Array U64 4#usize)) : ℕ → E4 := pt (l.map toE4)

@[simp] theorem _root_.Refine.Aggregate.wd_val (x : U64) : (wd x).val = x.val := rfl
@[simp] theorem _root_.Refine.Aggregate.byte_val (x : U8) : (byte x).val = x.val := rfl
@[simp] theorem _root_.Refine.Aggregate.wds_length (l : List U64) : (wds l).length = l.length := by simp [wds]
@[simp] theorem _root_.Refine.Aggregate.bytes_length (l : List U8) : (bytes l).length = l.length := by simp [bytes]
theorem _root_.Refine.Aggregate.toE2_eq (z : Array U64 2#usize) : toE2 z = e2 (wd z.val[0]!, wd z.val[1]!) := rfl
abbrev _root_.Refine.Aggregate.KeySlice : Type := Aeneas.Std.Slice
  (aggregate_verify.api.public_key.PublicKey × core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner)

end Aggregate.Reader
