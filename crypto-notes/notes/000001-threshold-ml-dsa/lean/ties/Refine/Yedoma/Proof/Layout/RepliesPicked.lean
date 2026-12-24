import Refine.Yedoma.Proof.Layout.RepliesPlaces
/-! # The code picks the lines of digits as the specification does -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma
open Refine.SeedEngine (Words64)
open Deal (Lines pairs)
variable {S : Type} {I : sign.Shown S} {s : S}
abbrev Both := Array (alloc.vec.Vec U32) 2#usize
abbrev bothOf (l : List Both) : List (List (List ℕ)) := l.map (natLists ·.val)

theorem hand_digits_f {lots} (list : Slice (Usize × Usize)) (lines : Slice U32) (out : Slice Both)
    (h : Pairs (fun _ => True) lots (bothOf out.val)) (hn : lines.val.length = 2 * list.val.length)
    (hx : ∀ x ∈ pairs list.val, x.1 < lots.length ∧ x.2 < lots[x.1]!.lanes) :
    layout.hand_digits list lines out ⦃ r => bothOf r.val = (nats lines.val).zipIdx.foldl (digitStep (pairs list.val)) (bothOf out.val) ⦄ := by
  unfold layout.hand_digits layout.hand_digits_loop
  refine index_loop _ (fun k x => Pairs (fun _ => True) lots (bothOf x.val) ∧
      ((nats lines.val).zipIdx.drop k).foldl (digitStep (pairs list.val)) (bothOf x.val) =
        (nats lines.val).zipIdx.foldl (digitStep (pairs list.val)) (bothOf out.val)) _ 0#usize _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h3⟩
    have hi : i.val < lines.val.length := by simpa using hi
    have hi' : i.val < (nats lines.val).zipIdx.length := by simpa [nats] using hi
    rw [List.drop_eq_getElem_cons hi', List.foldl_cons] at h3
    simp only [layout.hand_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    step as ⟨g, lane, hg⟩
    have hk' : i.val / 2 < list.val.length := by omega
    have eg : (pairs list.val)[i.val / 2]! = (g.val, lane.val) := by
      have : list.val[i.val / 2] = (g, lane) := by simp only [← hk]; exact hg.symm
      simp [pairs, hk', this]
    obtain ⟨b1, b2⟩ := hx (g.val, lane.val) (by
      rw [← eg, getElem!_pos (pairs list.val) _ (by simpa [pairs] using hk')]; exact List.getElem_mem _)
    dsimp only at b1 b2
    step as ⟨w, hw⟩
    step as ⟨j, hj⟩
    have hg' : g.val < x.val.length := by have := h1.1; simp at this; omega
    step as ⟨a, back, ha, hb⟩
    have hj' : j.val < a.val.length := by have : a.val.length = 2 := by simp
                                          omega
    step as ⟨v, back1, hv, hb1⟩
    have hr := h1.2 g.val (natLists a.val) (by simp [hg', ha])
    have hl : lane.val < v.val.length := by
      have := hr.length (g := j.val) (row := nats v.val) (by rw [List.getElem?_map, List.getElem?_eq_getElem hj', hv]; rfl)
      have c : j.val = 0 ∨ j.val = 1 := by omega
      rcases c with c | c <;> simp [c, nats] at this <;> simp at b2 <;> omega
    step as ⟨old, back2, _, hb2⟩
    have key : digitStep (pairs list.val) (bothOf x.val) (nats lines.val).zipIdx[i.val] = bothOf (back (back1 (back2 w))).val := by
      simp only [digitStep, List.getElem_zipIdx, Nat.zero_add, eg, hb, hb1, hb2, Slice.set_val_eq, Array.set_val_eq,
        alloc.vec.Vec.set_val_eq, List.map_set, ← hj]
      rw [List.modify_eq_set_get _ (by simpa using hg')]
      congr 1
      simp only [List.get_eq_getElem, List.getElem_map, ← ha]
      rw [List.modify_eq_set_get _ (by simpa using hj')]
      simp [natLists, nats, ← hv, hw, List.map_set]
    exact ⟨_, rfl, key ▸ digitStep_pairs h1 trivial, key ▸ h3⟩
  · rintro it it' x e ⟨-, h⟩
    simp only [layout.hand_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.drop_of_length_le (by simp [nats])] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem picked_f (h64 : Words64) {p : profile.Profile} {o : items.Order} (hp : (Profile.of p).Valid) (ho : (Order.of o).Small)
    (l : layout.Slot) (h : (Slot.of l).Formed (.of p)) {out} (e : (Slot.of l).picked (.of p) (.of o) (repliesOf I s) = some out) :
    layout.Slot.picked I l p o s ⦃ r => bothOf r.val = out ⦄ := by
  have h3 : l.sorts.val.length ≤ 3 := by simpa [Slot.of] using h.lots.1
  have hU := usize_big
  unfold layout.Slot.picked layout.Slot.picked_loop0 layout.Slot.picked_loop1
  refine spec_bind (index_loop _
    (fun k x => bothOf x.val = ((l.sorts.val.map Lot.of).take k).map fun x => .replicate 2 (.replicate x.lanes noLane))
    (fun r => bothOf r.val = (l.sorts.val.map Lot.of).map fun x => .replicate 2 (.replicate x.lanes noLane)) 0#usize _ _ (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.sorts.val.length := by simpa using hi
    have hl : x.val.length = i.val := by simpa [hi.le] using congrArg List.length hx
    simp only [layout.Slot.picked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨st, hst⟩
    step with Pure.lanes_spec st (hst ▸ count_le h hi) as ⟨n, hn⟩
    step with alloc.vec.from_elem_spec core.clone.CloneU32 seed_engine.program.NONE n rfl as ⟨v, hv, _⟩
    step with alloc.vec.from_elem_spec core.clone.CloneU32 seed_engine.program.NONE n rfl as ⟨v', hv', _⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), ho]
    simp only [bothOf, List.map_append] at hx ⊢
    rw [hx]
    simp [hv, hv', nats, none_val, hn, hst, Array.make]
  · intro it it' x e hx
    simp only [layout.Slot.picked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
  · intro x hx
    rw [picked_eq] at e
    refine opt_follows _ _ _ (fun x z => bothOf x.val = z ∧ Pairs (fun k => k = noLane ∨ k < (Slot.of l).digits.count) (Slot.of l).lots z)
      _ _ x (by simp [Profile.of]) e ⟨hx, pairs_replicate (.inl rfl)⟩ ?_ ?_
    · rintro i it it' x _ z hi e ⟨rfl, hx⟩ r
      simp only [List.length_range, List.getElem_range] at hi r
      have hz := pickedStep_pairs h hi hx r
      obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 r
      cases e2
      have hk : i.val < (Lines.of l.digits).pools.length := h.digits.2 ▸ hi
      simp only [layout.Slot.picked_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      step with Pure.needs_spec h64 hp ho (alloc.vec.Vec.deref l.sorts) i (by rw [deref_val]; exact small_of h) as ⟨v, hv⟩
      simp only [deref_val] at hv
      have hb := Pure.needs_length (P := .of p) (O := .of o) (small_of h) i.val
      have hl : v.val.length = (needs (.of p) (.of o) (l.sorts.val.map .of) i.val).length := by rw [← hv]; simp [pairs]
      step as ⟨n, hn⟩
      have hn' : n.val = 2 * (needs (.of p) (.of o) (l.sorts.val.map .of) i.val).length := by rw [hn, ← hl]; simp
      step with kept_f l.digits (alloc.vec.Vec.deref l.digit_top) i n h.digits.1 hk (by rw [hn', deref_val]; exact e1) as ⟨w, hw⟩
      have hc := (kept_shape h.digits.1 hk e1).1
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with hand_digits_f (lots := (Slot.of l).lots) (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref w) x.slice
        ⟨hx.1, fun g rows e => ⟨(hx.2 g rows e).1, fun _ _ _ _ => trivial⟩⟩
        (by rw [← hw] at hc; simp only [deref_val, hl]; simp only [nats, List.length_map] at hc; exact hc)
        (fun y m => Pure.needs_mem (by simp only [deref_val, hv] at m; exact m)) as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, hz⟩
      simp only [deref_val, hw, hv] at ho
      exact ho
    · rintro it it' x e hx
      simp only [layout.Slot.picked_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hx.1⟩

end Refine.Yedoma
