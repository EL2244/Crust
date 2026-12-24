import Refine.AllLive.Proof.Ranges
/-! # Signer::key and owns, and the masks' bytes -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
variable {φ : Fns} {O : Oracles} {r : Row}

theorem array_full {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
    ok (!decide (a.val = b.val)) := ne_of_eq _ (slice_eq a b)
theorem dig_first {v : Array U8 64#usize} {o : Stream} (h : bytes v.val = first o 64) : dig v = o.cut 0 64 := by
  rw [dig, Rust.fixed, h, first]; exact fix_ofFn _
theorem wide16 (u : U16) : (core.convert.num.FromUsizeU16.from u).val = u.val := by simp
theorem bs_fixed {N : Usize} (a : Array U8 N) : bs (fixed N.val a.val) = bytes a.val := ofFn_fixed _ _ (by simp)
theorem bs_dig (a : Array U8 64#usize) : bs (dig a) = bytes a.val := bs_fixed a
theorem IsSigner.gid {x : party.Signer} {a : Signer r} (h : IsSigner φ O x a) : dig x.g.gid = a.g.gid := by
  obtain ⟨rec, hg, e⟩ := h.group
  rw [e]; exact hg.gid
theorem IsSigner.row {x : party.Signer} {a : Signer r} (h : IsSigner φ O x a) : IsRow x.g.row r := h.group.elim fun _ k => k.1.row

theorem owns_spec [all_live.Ext] {r' : Row} {x : party.Signer} {a : Signer r} (h : IsSigner φ O x a) {o : party.Owner} {a' : Signer r'}
    (ho : Owns o a') : party.Signer.owns x o ⦃ res => res = if ForeignTo a' a then .Err .Refused else .Ok () ⦄ := by
  unfold party.Signer.owns
  have e1 : (o.gid.val = x.g.gid.val) ↔ a'.g.gid = a.g.gid := by
    rw [← ho.1, ← h.gid]
    exact ⟨fun e => by unfold dig; rw [e], fun e => (Rust.fixed_inj (by simp) (by simp)).1 e⟩
  have e2 : o.i = x.i ↔ a'.i.val = a.i.val := by
    have k1 := ho.2; have k2 := h.i
    exact ⟨fun e => by rw [e] at k1; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, slice_eq, Array.val_to_slice, decide_eq_true_eq, e1, e2, ForeignTo]
  by_cases c1 : a'.g.gid = a.g.gid <;> by_cases c2 : a'.i.val = a.i.val <;> simp [c1, c2]
theorem foreign_iff {a' a : Signer r} : ForeignTo a' a ↔ Foreign a' a := or_congr_right (not_congr Fin.val_inj)

theorem key_spec [all_live.Ext] (hr : r ∈ rows) (x : party.Signer) {keys : r.Party → Key} (h : bytes x.keys.val = each keys)
    (j : U16) (p : r.Party) (hj : j.val = p.val + 1) : party.Signer.key x j ⦃ s => bytes s.val = bs (keys p) ⦄ := by
  have hl : x.keys.val.length = 32 * r.N := by rw [← each_length keys, ← h, bytes, List.length_map]
  have := p.isLt
  have := (tame hr).sizes
  have e := part_each keys [] p
  rw [List.append_nil, ← h] at e
  rw [← e, bs_part _ _ _ (by rw [bytes_length]; omega)]
  have big := usize_big
  unfold party.Signer.key
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (Usize.mul_spec (by rw [wide16]; show 32 * _ ≤ _; omega)) fun b hb =>
    spec_bind (Usize.mul_spec (by rw [wide16]; show 32 * _ ≤ _; omega)) fun c hc => ?_
  rw [wide16] at hb hc
  have hb' : b.val = 32 * p.val := by rw [hb]; show 32 * _ = _; omega
  have hc' : c.val = 32 * p.val + 32 := by rw [hc]; show 32 * _ = _; omega
  refine spec_mono (vec_range x.keys b c (by omega) (by omega)) fun s hs => ?_
  rw [hs, bytes_take, bytes_drop, hb', hc', Nat.add_sub_cancel_left]
end AllLive.Tie
