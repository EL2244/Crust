import Refine.Ogive.Proof.Making.Order
import Refine.Ogive.Proof.Making.Coins
/-! # Pads, MACs and digests on the links of a run -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {ρ : Row} {J s : ℕ} {x : making.Run} {r : Run}

omit X in
theorem two_cases {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with | [a, b], _ => exact ⟨a, b, rfl⟩
omit X in
theorem array_at {α : Type} [Inhabited α] {N : Usize} (a : Array α N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, e⟩
  rw [e, getElem!_pos a.val _ (by simpa using h)]
omit X in
theorem owned_at (l : List (alloc.vec.Vec U8)) {i : ℕ} (h : i < l.length) : (owned l)[i]! = bytes (l[i]!).val := by simp [owned, h]
omit X in
theorem empty_bytes : bytes (Std.Array.empty U8).to_slice.val = [] := by
  rw [to_slice_val, List.length_eq_zero_iff.1 (Std.Array.empty U8).property]; rfl
omit X in
theorem round_cast (n : Usize) (h : n.val ≤ 8192) : (UScalar.cast .U16 n).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
theorem _root_.Refine.Ogive.IsRun.link (h : IsRun ρ J s x r) (side : Usize) (h2 : side.val < 2) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link) x.links side ⦃ l =>
      IsLink l r.links[side.val]! ∧ r.links[side.val]!.form = .three ⦄ := by
  obtain ⟨a, b, c⟩ := h.links
  have l := a.length_eq
  step as ⟨y, e⟩
  have m : side.val < r.links.length := by omega
  rw [getElem!_pos r.links _ m]
  exact ⟨e ▸ a.get (by omega) m, c _ (List.getElem_mem m)⟩
theorem _root_.Refine.Ogive.IsRun.seenAt (h : IsRun ρ J s x r) {side : ℕ} (h2 : side < 2) : bytes (x.seen.val[side]!).val = r.seen[side]! := by
  rw [← h.seen]; simp [h2]
theorem both_spec {a b : Bytes} (h : owned x.last.val = [a, b]) (hl : a.length + b.length ≤ 2 ^ 30) :
    making.Run.both x ⦃ v => Same v (a ++ b) ⦄ := by
  have := usize_big
  have e0 := owned_at x.last.val (i := 0) (by simp); have e1 := owned_at x.last.val (i := 1) (by simp)
  rw [h] at e0 e1
  replace e0 : a = _ := e0
  replace e1 : b = _ := e1
  unfold making.Run.both
  refine spec_bind (array_at _ _ (by decide)) fun u eu => spec_bind (array_at _ _ (by decide)) fun v ev => ?_
  subst eu ev e0 e1
  refine spec_mono (join_spec _ _ (by simp only [bytes_length] at hl; simp only [Slice.length, deref_val]; exact hl.trans (by omega))) fun w e => ?_
  rw [Same, e, deref_val, deref_val, bytes_append]; rfl
theorem run_chain_spec (h : IsRun ρ J s x r) (side : Usize) (h2 : side.val < 2) :
    making.Run.chain x side ⦃ c => bytes c.val = r.chains[side.val]! ⦄ := by
  unfold making.Run.chain
  refine spec_bind (array_at _ _ h2) fun w ew => ?_
  simp only [kept_eq, bind_tc_ok, if_true]
  step as ⟨c, ec, _⟩
  rw [← h.chains.1, owned_at _ (by simpa using h2), ← ew, ec]; simp

variable (hX : Computes φ) (h : IsRun ρ J s x r) (side round : Usize) (sender : U16) (h2 : side.val < 2) (hr : round.val ≤ 8192)
include hX h h2 hr
theorem mac_spec (a b : Slice U8) : making.Run.mac x side round sender a b ⦃ w =>
    bytes w.val = r.mac φ side.val round.val sender.val (bytes a.val) (bytes b.val) ⦄ := by
  unfold making.Run.mac
  simp only [lift, bind_tc_ok]
  refine spec_bind (h.link side h2) fun l hl => spec_bind (stream_lit hX hl.1 "pool/mac") fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (word_spec hX f _) fun _ f => spec_bind (array_at _ _ h2) fun z ez => spec_bind (part_spec hX f _) fun _ f =>
    spec_bind (part_spec hX f _) fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_mono (secret_spec hX f _) fun d e => ?_
  rw [e, to_slice_val, ez, h.seenAt h2, round_cast round hr]; rfl
theorem padded_spec (a : Slice U8) : making.Run.padded x side round sender a ⦃ w =>
    bytes w.val = r.hide φ side.val round.val sender.val (bytes a.val) ∧ w.val.length = a.length ⦄ := by
  unfold making.Run.padded
  simp only [lift, bind_tc_ok]
  refine spec_bind (h.link side h2) fun l hl => spec_bind (stream_lit hX hl.1 "pool/pad") fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (word_spec hX f _) fun _ f => spec_bind (stream_spec hX f _) fun d e => ?_
  have l : d.val.length = a.length := by rw [← bytes_length, e, read_length]; simp
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (xor_spec _ _ l.le) fun w ew => (spec_ok _).2 ⟨?_, ew.1.trans l⟩
  rw [vec_mk_val, ew.2]
  show xor (bytes d.val) _ = _
  rw [e, round_cast round hr, Run.hide, bytes_length]; rfl
omit hX h h2 hr in
theorem hide_length (r : Run) (side round sender : ℕ) (a : Bytes) : (r.hide φ side round sender a).length = a.length := by simp [Run.hide]
omit hX h h2 hr in
theorem closed_length (r : Run) (side round sender : ℕ) (a b : Bytes) : (r.closed φ side round sender a b).length = a.length + 32 := by
  simp [Run.closed, Run.mac, hide_length]
theorem close_spec (a b : Slice U8) (ha : a.length ≤ 2 ^ 30) : making.Run.close x side round sender a b ⦃ y => IsRun ρ J s y
    { r with last := r.last.set side.val (r.closed φ side.val round.val sender.val (bytes a.val) (bytes b.val)) } ⦄ := by
  have := usize_big
  unfold making.Run.close
  refine spec_bind (padded_spec hX h side round sender h2 hr a) fun p ep => spec_bind (mac_spec hX h side round sender h2 hr _ b) fun w ew => ?_
  simp only [full_index, bind_tc_ok]
  refine spec_bind (join_spec _ _ (by simp only [Slice.length, deref_val, ep.2, to_slice_val, w.property] at ha ⊢; scalar_tac)) fun v ev => ?_
  step
  step as ⟨u, back, eu, eb⟩
  step as ⟨z, ez⟩
  refine { h with last := ?_ }
  show owned z.val = _
  rw [← h.last, ez, eb, Run.closed, ← ep.1, ← deref_val p, ← ew, ← to_slice_val w, ← bytes_append, ← ev, eu]
  simp [owned, List.map_set]
theorem holds_spec (a b : Slice U8) (ha : 32 ≤ a.length) : making.Run.holds x side round sender a b ⦃ y =>
    y = decide (r.Holds φ side.val round.val sender.val (bytes a.val) (bytes b.val)) ⦄ := by
  have := mac_eq
  unfold making.Run.holds
  step as ⟨p, ep⟩
  step as ⟨u, eu, _⟩
  refine spec_bind (mac_spec hX h side round sender h2 hr _ b) fun w ew => ?_
  simp only [full_index, bind_tc_ok]
  step as ⟨v, ev, _⟩
  refine spec_mono (same_spec _ _) fun y e => ?_
  have ep : p.val = (bytes a.val).length - 32 := by rw [bytes_length]; scalar_tac
  rw [e, to_slice_val, ew, ev, eu, Run.Holds, bytes_drop, ← ep]
  simp [bytes_take]
omit sender in
theorem run_fold_spec (lower : Bool) (a : Slice U8) : making.Run.fold x side round lower a ⦃ y => IsRun ρ J s y
    { r with seen := r.seen.set side.val (r.seenAfter φ side.val round.val (lower = true) (bytes a.val)), last := r.last.set side.val [] } ⦄ := by
  unfold making.Run.fold
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "pool/seen") fun _ f => spec_bind (array_at _ _ h2) fun z ez => spec_bind (part_spec hX f _) fun _ f =>
    spec_bind (word_spec hX f _) fun g f => spec_bind (array_at _ _ h2) fun m em => ?_
  have em : bytes m.deref.val = r.last[side.val]! := by rw [← h.last, owned_at _ (by simpa using h2), deref_val, em]
  refine spec_bind (Pₘ := fun f' => IsFrame f' (Form.three.head ++ "pool/seen") ([r.seen[side.val]!, le 2 round.val] ++
    if lower = true then [r.last[side.val]!, bytes a.val] else [bytes a.val, r.last[side.val]!])) ?_ fun _ f => ?_
  · rw [to_slice_val, ez, h.seenAt h2, round_cast round hr] at f
    split
    · exact spec_bind (part_spec hX f _) fun _ f => spec_mono (part_spec hX f _) fun _ f => by rw [em] at f; exact f
    · exact spec_bind (part_spec hX f _) fun _ f => spec_mono (part_spec hX f _) fun _ f => by rw [em] at f; exact f
  refine spec_bind (public_spec hX f _) fun d ed => ?_
  step as ⟨t, et⟩
  step
  step as ⟨u, back, eu, eb⟩
  step as ⟨w, ew⟩
  refine { h with seen := ?_, last := ?_ }
  · show t.val.map _ = _
    rw [et, Array.set_val_eq, List.map_set, ed, h.seen]
    cases lower <;> simp [Run.seenAfter, H_eq]
  · show owned w.val = _
    rw [← h.last, ew, eb, eu]
    simp [owned, List.map_set]
end Refine.Ogive.Pooling
