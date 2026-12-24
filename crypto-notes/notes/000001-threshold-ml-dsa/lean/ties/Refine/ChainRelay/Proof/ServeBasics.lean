import Refine.ChainRelay.Proof.Basic
/-! Reads and writes of vectors as equations, and the relay with one field written anew. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

theorem idx_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem idx_mut_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem uidx_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val] := by rw [← alloc.vec.Vec.index_slice_index, idx_eq]
theorem uidx_mut_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i = ok (v.val[i.val], v.set i) := by rw [← alloc.vec.Vec.index_mut_slice_index, idx_mut_eq]
theorem sidx_eq {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h); exact e
theorem lift_eq {T : Type} (x : T) : lift x = ok x := rfl
/-- A peer's number as a place. -/
abbrev place (p : U32) : Usize := UScalar.cast .Usize p
@[simp] theorem place_val (p : U32) : (place p).val = p.val := U32.cast_Usize_val_eq p
theorem sub_usize (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  rw [Nat.zero_max]; exact usize_mk_val _ (by scalar_tac)
theorem max_u64 (a b : U64) : core.cmp.Ord.max.trait_default core.cmp.OrdU64 a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step; scalar_tac
theorem min_u64 (a b : U64) : core.cmp.Ord.min.trait_default core.cmp.OrdU64 a b ⦃ r => r.val = min a.val b.val ⦄ := by
  step; scalar_tac
theorem max_usize (a b : Usize) :
    core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step; scalar_tac
theorem peer_eq (a b : U32) : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (chain_relay.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (a.val ≠ b.val)) := by
  rw [ne_of_eq _ (slice_eq a b)]; simp
theorem bytes_eq (a b : Slice U8) :
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq a b = ok (decide (a.val = b.val)) := rfl
theorem time_lt (a b : core.time.Duration) : core.cmp.PartialOrd.lt.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (a.nanos < b.nanos)) :=
  lt_default chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b
theorem time_le (a b : core.time.Duration) : core.cmp.PartialOrd.le.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (a.nanos ≤ b.nanos)) :=
  le_default chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b
theorem time_gt (a b : core.time.Duration) : core.cmp.PartialOrd.gt.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (b.nanos < a.nanos)) :=
  gt_default chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b
theorem findIdx_lt {α : Type} {p : α → Bool} {l : List α} {k : ℕ} (h : l.findIdx? p = some k) : k < l.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem find_of_findIdx {α : Type} {p : α → Bool} {l : List α} {k : ℕ} (h : l.findIdx? p = some k) :
    l.find? p = some (l[k]'(findIdx_lt h)) := by
  obtain ⟨hk, hp, hq⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact List.find?_eq_some_iff_getElem.2 ⟨hp, k, hk, rfl, fun j hj => by simpa using hq j hj⟩
theorem find_of_none {α : Type} {p : α → Bool} {l : List α} (h : l.findIdx? p = none) : l.find? p = none := by
  simpa using h
theorem map_eraseIdx {α β : Type} (g : α → β) (l : List α) (i : ℕ) : (l.eraseIdx i).map g = (l.map g).eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [ih]

section
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
theorem Rep.max (h : Rep LI HI C r s) : Usize.max = 2 ^ 64 - 1 := usize_max h.fixed.words
theorem Rep.n (h : Rep LI HI C r s) : C.n = r.n.val := h.fixed.n
theorem Rep.grace (h : Rep LI HI C r s) : C.grace = r.settings.grace.nanos := congrArg (·.grace) h.fixed.settings
theorem Rep.hold (h : Rep LI HI C r s) : C.hold = r.settings.hold.nanos := congrArg (·.hold) h.fixed.settings
theorem Rep.timeout (h : Rep LI HI C r s) : C.timeout = r.settings.timeout.nanos := congrArg (·.timeout) h.fixed.settings
theorem Rep.most (h : Rep LI HI C r s) : C.announced = r.settings.announced.val := congrArg (·.announced) h.fixed.settings
theorem Rep.queue (h : Rep LI HI C r s) : C.waiting = r.settings.waiting.val := congrArg (·.waiting) h.fixed.settings
theorem Rep.rate (h : Rep LI HI C r s) :
    C.rate = r.settings.rate.map fun y : core.num.niche_types.NonZeroU64Inner => y.val.val :=
  congrArg (·.rate) h.fixed.settings
theorem Rep.cycle (h : Rep LI HI C r s) : s.cycle = r.cycle.val := by rw [← h.state]; rfl
theorem Rep.outer (h : Rep LI HI C r s) : s.outer = r.outer.val := by rw [← h.state]; rfl
theorem Rep.earned (h : Rep LI HI C r s) : s.earned = r.earned.val := by rw [← h.state]; rfl
theorem Rep.step (h : Rep LI HI C r s) : s.step = r.step.val := by rw [← h.state]; rfl
theorem Rep.freeAt (h : Rep LI HI C r s) : s.freeAt = r.free_at.nanos := by rw [← h.state]; rfl
theorem Rep.counts (h : Rep LI HI C r s) : s.counts = toCounts r.counts := by rw [← h.state]; rfl
theorem Rep.peers_len (h : Rep LI HI C r s) : s.peers.length = r.peers.val.length := by simp [h.peers]
theorem Rep.wants_len (h : Rep LI HI C r s) : s.wants.length = r.wants.val.length := by simp [h.wants]
theorem Rep.waiting_len (h : Rep LI HI C r s) : s.waiting.length = r.waiting.val.length := by simp [h.waiting]
theorem Rep.kept_len (h : Rep LI HI C r s) : s.kept.length = r.kept.val.length := by simp [h.kept]
theorem Rep.actions_len (h : Rep LI HI C r s) : s.actions.length = r.actions.val.length := by simp [h.actions]
theorem Rep.setWaiting (h : Rep LI HI C r s) {v : alloc.vec.Vec core.Waiting} {l} (e : v.val.map toWaiting = l) :
    Rep LI HI C { r with waiting := v } { s with waiting := l } := ⟨h.fixed, by rw [← h.state, ← e]; rfl⟩
theorem Rep.setKept (h : Rep LI HI C r s) {v : alloc.vec.Vec core.Kept} {l} (e : v.val.map toKept = l) :
    Rep LI HI C { r with kept := v } { s with kept := l } := ⟨h.fixed, by rw [← h.state, ← e]; rfl⟩
theorem Rep.setWants (h : Rep LI HI C r s) {v : alloc.vec.Vec core.Want} {l} (e : v.val.map toWant = l) :
    Rep LI HI C { r with wants := v } { s with wants := l } := ⟨h.fixed, by rw [← h.state, ← e]; rfl⟩
theorem Rep.setCycles (h : Rep LI HI C r s) (a b : U64) :
    Rep LI HI C { r with cycle := a, outer := b } { s with cycle := a.val, outer := b.val } :=
  ⟨h.fixed, by rw [← h.state]; rfl⟩
theorem Rep.emit (h : Rep LI HI C r s) {v : alloc.vec.Vec core.Action} {a} (e : v.val = r.actions.val ++ [a]) :
    Rep LI HI C { r with actions := v } (s.emit (toAction a)) :=
  ⟨h.fixed, by rw [← h.state]; simp [toState, Spec.State.emit, e]⟩
theorem Rep.count (h : Rep LI HI C r s) {c : core.Counts} (f) (e : toCounts c = f s.counts) :
    Rep LI HI C { r with counts := c } (s.count f) :=
  ⟨h.fixed, by rw [Spec.State.count, ← e, ← h.state]; rfl⟩
theorem Rep.sent (h : Rep LI HI C r s) (d : core.time.Duration) (v : alloc.vec.Vec core.Action) (c : core.Counts) :
    Rep LI HI C { r with free_at := d, actions := v, counts := c }
      { s with freeAt := d.nanos, actions := v.val.map toAction, counts := toCounts c } :=
  ⟨h.fixed, by rw [← h.state]; rfl⟩
theorem Rep.to (h : Rep LI HI C r s) {t} (e : s = t) : Rep LI HI C r t := e ▸ h
end

end Refine.ChainRelay
