import Refine.Yedoma.Proof.Script.FollowFetch
/-! # The late places of Fetch, Mark and Top follow their steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] {c : sign.Script} {t : Script} {S : Type}

/-- The late places of one part. -/
def keepLate (slots done : ℕ) (x : ℕ × ℕ) : Grows Unit := do
  on (Build.named x.1 x.2)
  (List.range slots).forM fun r => do
    on (Build.turnTo r)
    let w ← on (Build.lateKeep (← entry (← places x.1 x.2).early r) done)
    edit x.1 x.2 fun y => { y with fetched := y.fetched ++ [w] }
theorem keeps_keepLate (slots done x) : Keeps (keepLate slots done x) := (Keeps.on _).bind fun _ => .forM (fun _ =>
  (Keeps.on _).bind fun _ => (keeps_places ..).bind fun _ => (Keeps.entry ..).bind fun _ => (Keeps.on _).bind fun _ => keeps_edit ..) _
theorem keepLate_follows (a part : Usize) {u} (h : keepLate c.p.slots.val c.done.val (a.val, part.val) (.of c) = some (u, t)) :
    sign.Script.keep_late c a part ⦃ c' => IsScript c' t ⦄ := by
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := named_call e rfl rfl; obtain ⟨p, ep, rfl⟩ := e
  unfold sign.Script.keep_late
  simp only [add_zero_word, ep, bind_tc_ok]
  rw [forM_as_fold] at h
  refine spec_bind (Pₘ := fun x => IsScript { c with program := x.1, tries := x.2 } t) ?_ fun x hx => (spec_ok _).2 hx
  refine range_follows _ _ (fun _ (x : X.Program × alloc.vec.Vec sign.Try) _ s => IsScript { c with program := x.1, tries := x.2 } s) _ _ (p, c.tries)
    rfl h rfl ?_ fun it it' ⟨p, v⟩ e hx => by
      simp only [sign.Script.keep_late_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]; exact ⟨_, rfl, hx⟩
  rintro i it it' ⟨p, v⟩ _ _ _ s - e rfl h
  replace h := run_bind.1 h; obtain ⟨_, _, e1, h⟩ := h
  replace e1 := turn_call e1 rfl; obtain ⟨p1, ep, rfl⟩ := e1
  dsimp only at h ep
  replace h := run_bind.1 h; obtain ⟨_, _, e1, h⟩ := h
  replace e1 := places_of e1 rfl rfl; obtain ⟨ha, hp, rfl, rfl⟩ := e1
  replace h := run_bind.1 h; obtain ⟨_, _, e1, h⟩ := h
  replace e1 := run_entry.1 e1; obtain ⟨hk, e1⟩ := e1; cases e1
  dsimp only [Places.of] at h ha hp hk
  replace h := run_bind.1 h; obtain ⟨w, _, e1, h⟩ := h
  replace e1 := (on_answers e1).2; obtain ⟨p3, ek, rfl⟩ := e1
  simp only [word_of_val] at ek
  dsimp only at h
  replace h := edit_of h rfl rfl; obtain ⟨ha', hp', hsm, ed⟩ := h
  dsimp only at ha' hp' hsm ed
  obtain ⟨v4, e4, hv4⟩ := vec_push v.val[a.val].parts.val[part.val].fetched w (by have := hsm.2.1; simp [Places.of] at this; omega)
  obtain rfl := ed { v.val[a.val].parts.val[part.val] with fetched := v4 } (by simp [Places.of, hv4])
  simp only [sign.Script.keep_late_loop.body, e, ep, vec_get _ _ ha, arr_get _ _ hp, vec_get _ _ hk, yedoma.seed_engine.program.runs.Program.late,
    ek, vec_mut _ _ ha, arr_mut _ _ hp, e4, bind_tc_ok, uncurry_apply_pair, spec_ok]
  exact ⟨_, rfl, rfl⟩
theorem Script.Fine.count (h : (Script.of c).Fine) : c.tries.val.length ≤ 16 := by simpa [Script.of] using h.2.2.2.1

theorem afterwards_follows (hc : (Script.of c).Fine) (side : Usize) :
    Moves (sign.Script.late c side) (afterwards side.val (.of c)) IsScript := by
  intro t h
  unfold afterwards at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := pack_call e; obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
  obtain ⟨all, el, hall⟩ := spec_imp_exists (living_follows c side hc.count)
  unfold sign.Script.late
  simp only [el, pack_word, ep, bind_tc_ok]
  refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
  · rw [← hall] at e
    refine for_follows _ (keepLate c.p.slots.val c.done.val) _ _ (by simp) e (keeps_keepLate _ _) ?_
      fun it it' c' e => by simp [sign.Script.late_loop.body, e]
    intro i it it' c' t' hi e hs run
    obtain ⟨e1, e2, e3⟩ := hs.code
    have hi' : i.val < all.val.length := by simpa using hi
    obtain ⟨a, b, hy⟩ : ∃ a b, all.val[i.val] = (a, b) := ⟨_, _, rfl⟩
    simp only [List.getElem_map, hy] at run
    simp only [sign.Script.late_loop.body, e, vec_get _ _ hi', hy, bind_tc_ok, uncurry_apply_pair]
    step with keepLate_follows (c := c') a b (by rw [e1, e3]; exact run) as ⟨c2, h2⟩
    exact ⟨_, rfl, h2⟩
  · rintro c1 rfl
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    replace e := pack_call e; obtain ⟨p, ep, rfl⟩ := e
    simp only [ep, bind_tc_ok]
    step with rules.1 as ⟨r, hr⟩
    obtain ⟨p, e, rfl⟩ := tagged_call h hr (by norm_num)
    simp at e
    simp [e]

theorem mark_follows (h64 : Words64) (hc : (Script.of c).Fine) (I : sign.Shown S) (x : S) (a part : Usize) :
    Moves (sign.Script.mark I c a part x) (mark (shownBy I x) a.val part.val (.of c)) IsScript := by
  intro t h
  unfold mark at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := attempt_of e rfl; obtain ⟨ha, rfl, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := places_of e rfl rfl; obtain ⟨ha0, hp, rfl, rfl⟩ := e
  have h3 : part.val < 3 := by simpa using hp
  replace h := run_bind.1 h; obtain ⟨v0, _, e, h⟩ := h
  replace e := run_reply.1 e; obtain ⟨e, rfl⟩ := e
  obtain ⟨v, ev, rfl⟩ := spec_imp_exists (shifted_follows h64 I c.p c.tries.val[a.val].facts part
    (alloc.vec.Vec.deref c.tries.val[a.val].parts.val[part.val].shift) x hc.1 h3 (hc.fits ha) v0
    (by simpa [Places.of, Try.of, Script.of, alloc.vec.Vec.deref] using e))
  obtain ⟨k, sh, ek, es, -, -, e3⟩ := parts_shape part h3
  have hs := (shape_small part.val).1
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := edit_of e rfl rfl; obtain ⟨ha', hp', -, ed⟩ := e
  obtain rfl := ed { c.tries.val[a.val].parts.val[part.val] with v } rfl
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := named_call (i := sign.OPEN) e rfl (by simp [sign.OPEN]); obtain ⟨p, ep, rfl⟩ := e
  dsimp only at h ep
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := run_entry.1 e; obtain ⟨hb, e⟩ := e; cases e
  have hb' : part.val < c.tries.val[a.val].facts.bits.val.length := by simpa using h3
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := turn_call (a := c.tries.val[a.val].facts.bits.val[part.val]) e (by simp [Try.of, Facts.of, nats]); obtain ⟨p1, ep1, rfl⟩ := e
  dsimp only at h ep1
  obtain ⟨i, em, hi⟩ : ∃ i, 3#usize * sh.slots = ok i ∧ i.val = 3 * (partShape part.val).slots :=
    e3 ▸ spec_imp_exists (Usize.mul_spec (x := 3#usize) (y := sh.slots) (by scalar_tac))
  replace h := run_bind.1 h; obtain ⟨w1, _, e, h⟩ := h
  replace e := want_call (w := .Mark a part 0#usize) e hi rfl; obtain ⟨-, p2, v2, ew1, rfl⟩ := e
  dsimp only at h ew1
  replace h := run_bind.1 h; obtain ⟨w2, _, e, h⟩ := h
  replace e := want_call (w := .Mark a part 1#usize) e hi rfl; obtain ⟨-, p3, v3, ew2, rfl⟩ := e
  dsimp only at h ew2
  replace h := run_bind.1 h; obtain ⟨w3, _, e, h⟩ := h
  replace e := want_call (w := .Mark a part 2#usize) e e3 rfl; obtain ⟨-, p4, v4, ew3, rfl⟩ := e
  dsimp only at h ew3
  obtain ⟨l, el, hl⟩ := spec_imp_exists (plain_word w1 0#usize (by simp))
  obtain ⟨r, er, hr⟩ := spec_imp_exists (plain_word w2 0#usize (by simp))
  replace h := run_bind.1 h; obtain ⟨u, _, e, h⟩ := h
  replace e := open_dot_call (d := ⟨l, r, sh.slots, 1#usize, 1#usize, 3#usize⟩) (r := c.done) e (by rw [product_mk, hl, hr, e3]; rfl) rfl
  obtain ⟨p5, ek5, rfl⟩ := e
  dsimp only at h ek5
  change yedoma.seed_engine.program.Program.open_dot p4 _ _ c.online _ = _ at ek5
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := edit_of e rfl rfl; obtain ⟨ha2, hp2, -, ed⟩ := e
  dsimp only at ha2 hp2 ed
  obtain rfl := ed { (_ : sign.Places) with mark := some u } rfl
  obtain ⟨rl, erl, hrl⟩ := spec_imp_exists rules.2.2.1
  obtain ⟨p6, e6, rfl⟩ := tagged_call h hrl (by norm_num)
  dsimp only at e6
  have hm : massert (part < 3#usize) = ok () := by simp [massert, h3]
  have hp3 : part.val < (c.tries.val[a.val].parts.set part c.tries.val[a.val].parts.val[part.val]).val.length := by simpa using hp
  have same : c.tries.val[a.val].parts.set part c.tries.val[a.val].parts.val[part.val] = c.tries.val[a.val].parts :=
    arr_same _ _ hp
  unfold sign.Script.mark
  simp only [ek, es, vec_get _ _ ha, arr_get _ _ hp, ev, vec_mut _ _ ha, hm, arr_mut _ _ hp, same, ep, arr_get _ _ hb', ep1, em, ew1, el,
    ew2, er, ew3, ek5, vec_mut _ _ ha2, arr_mut _ _ hp2, erl, e6, bind_tc_ok, uncurry_apply_pair, spec_ok]

theorem marks_all (h64 : Words64) (hc : (Script.of c).Fine) (I : sign.Shown S) (x : S) (all : Slice (Usize × Usize)) {u}
    (h : (pairs all.val).forM (fun y => mark (shownBy I x) y.1 y.2) (.of c) = some (u, t)) :
    sign.Script.mark_all I c all x ⦃ c' => IsScript c' t ⦄ := by
  refine for_follows _ _ _ _ (by simp) h (fun _ => keeps_mark ..) ?_ fun it it' c' e => by simp [sign.Script.mark_all_loop.body, e]
  intro i it it' c' t' hi e hs run
  have hi' : i.val < all.val.length := by simpa using hi
  obtain ⟨a, b, hy⟩ : ∃ a b, all.val[i.val] = (a, b) := ⟨_, _, rfl⟩
  simp only [List.getElem_map, hy] at run
  simp only [sign.Script.mark_all_loop.body, e, slice_get _ _ hi', hy, bind_tc_ok, uncurry_apply_pair]
  step with mark_follows h64 (hs.fine hc) I x a b _ run as ⟨c2, h2⟩
  exact ⟨_, rfl, h2⟩

end Refine.Yedoma.Sign
