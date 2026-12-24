import Refine.Yedoma.Proof.Batch.FollowPicks
/-! # The code follows the steps on digits -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

variable (B : Below) {c : batch.Batch} {b : Mind} {r : X.Run} (h : Is c b)
/-- The turn on one lane, as the step writes it. -/
noncomputable abbrev lane (b : Mind) (y : Replies) (l : Slot) (mixed : List ℕ) (i : ℕ) (all : List (List ℕ)) (a : ℕ × ℕ) : Plays (List (List ℕ)) :=
  match a with
  | (line, lane) => if line = noLane then pure all else may do
    let x ← l.lots[i / 2]?
    let z ← x.digits[i % 2]?
    let part := 64 * (← Pieces.number y l.digitTop line) + 2 ^ z.bits * (← Pieces.number y z.rest lane)
    let (k, place, v) := (b.vectorOf x z lane, ← z.place[lane]?, ← mixed[line]?)
    given (l.digitTop.length ≤ 4 ∧ 4 ≤ z.bits ∧ z.bits + z.rest.length ≤ 6 ∧ lane < lanes ∧ v < 1021 ∧ place < (← all[k]?).length)
      (all.modify k (·.set place ((v + (b.p.codeOf.shortConstant + 2 * 1021 - part) % 1021) % 1021)))
omit h in
theorem lane_keeps {y l mixed i all a s all' t} (e : lane b y l mixed i all a s = some (all', t)) : t = s := by
  obtain ⟨line, k⟩ := a
  simp only [lane, run_ite] at e
  split at e
  · cases e; rfl
  · exact (run_may.1 e).2

include B h
theorem digits_of_follows (i g side : Usize) (hi : i.val < c.layout.slots.val.length) {j} (hg : g.val = j / 2) (hs : side.val = j % 2)
    (list mixed : Slice U32) (all : Slice (alloc.vec.Vec U32)) {all' t}
    (e : (nats list.val).zipIdx.foldlM (lane b (replies c.run) (Slot.of c.layout.slots.val[i.val].2) (nats mixed.val) j) (natLists all.val) c.run =
      some (all', t)) : batch.Batch.digits_of c (i, g, side) list mixed all ⦃ a => natLists a.val = all' ⦄ := by
  obtain ⟨ep, -⟩ := h.fields
  have W := B.words
  unfold batch.Batch.digits_of batch.Batch.lift batch.Batch.digits_of_loop
  step with (((B.profiles W).2.2 _).2.2.2 (by rw [← ep]; exact h.formed.1)).1 as ⟨code, hc, hk⟩
  rw [← ep] at hc hk
  step with (B.codes.2.2 _ _ hc hk).2.2.2.2.2.2.1 as ⟨k, hk'⟩
  have hk2 : k.val < 1021 := by rw [hk']; exact Nat.mod_lt _ (by decide)
  have hM : seed_engine.fp.MOD.val = 1021 := by simp [seed_engine.fp.MOD]
  step as ⟨m, hm⟩
  step as ⟨cst, hcst⟩
  refine list_follows _ _ _ (fun _ x y s => natLists x.val = y ∧ s = c.run) _ _ _ _ (by simp) e ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' x _ _ y s - hk en ⟨rfl, rfl⟩ hk' e
    have keep := lane_keeps e
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, List.length_zipIdx, nats_length] at hk'
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, List.getElem_zipIdx, nats, List.getElem_map, Nat.zero_add, lane,
      run_ite] at e
    simp only [batch.Batch.digits_of_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    have hN : seed_engine.program.NONE.val = noLane := by simp [seed_engine.program.NONE, noLane, U32.rMax]
    split at e
    · next hz =>
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hN, hu, hz]))]
      cases e
      simp
    · next hz =>
      rw [if_pos (by simp only [bne_iff_ne, ne_eq]; exact fun x => hz (by rw [← hu, x, hN]))]
      simp only [run_may, Option.bind_eq_bind, Option.bind_eq_some_iff, given_eq] at e
      obtain ⟨⟨x', hx, z, hz', u', hu', v, hv, place, hp, val, hval, row, hrow, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩, -⟩ := e
      step as ⟨u1, hu1⟩
      step as ⟨ln, hln⟩
      have eln : ln.val = list.val[k.val].val := by rw [hln, hu1]; simp
      step with digit_follows B h i g side k ln hi (hg ▸ hx) (hs ▸ hz') (eln ▸ hu') hv hp h1 h2 h3 h4 as ⟨a, p, o, ha, hp', ho, ho'⟩
      step as ⟨u2, hu2⟩
      step as ⟨ln', hln'⟩
      have eln' : ln'.val = list.val[k.val].val := by rw [hln', hu2]; simp
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hval
      obtain ⟨w, hw, rfl⟩ := hval
      obtain ⟨a1, hw⟩ := List.getElem?_eq_some_iff.1 hw
      step as ⟨w', hw'⟩
      obtain rfl : w' = w := by rw [hw', ← hw]; simp only [eln']
      step as ⟨d, hd⟩
      step as ⟨d', hd'⟩
      step with (B.short.2.1 w' d' h5 (by rw [hd', hM]; exact Nat.mod_lt _ (by decide))).1 as ⟨f, hf⟩
      simp only [natLists, List.getElem?_map, Option.map_eq_some_iff, ← ha] at hrow
      obtain ⟨rw', hrw, rfl⟩ := hrow
      obtain ⟨a2, hrw⟩ := List.getElem?_eq_some_iff.1 hrw
      step as ⟨v1, back, hv1, hback⟩
      obtain rfl : v1 = rw' := by rw [hv1, hrw]
      rw [nats_length, ← hp'] at h6
      step as ⟨v2, back', hv2, hback'⟩
      refine ⟨_, rfl, ?_, keep⟩
      simp only [hback, hback', natLists, Slice.set_val_eq, alloc.vec.Vec.set_val_eq, List.map_set, ← ha, ← hp']
      rw [List.modify_eq_set_getElem? , List.getElem?_map, List.getElem?_eq_getElem a2, hrw]
      simp only [Option.map_some, Option.map_eq_map, Option.getD_some, nats, List.map_set, hf, hd', hd, hcst, hm, hM, ho, *]
  · rintro it it' x en ⟨h, -⟩
    simp only [batch.Batch.digits_of_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

/-- The turn on one slot. -/
noncomputable abbrev slot (b : Mind) (y : Replies) (all : List (List ℕ)) (a : ℕ × Slot) : Plays (List (List ℕ)) :=
  match a with
  | (_, l) => do
    let picked ← may (l.picked b.p b.o y)
    let mixed ← Mind.look (b.d.mixed l.digits)
    (List.range (2 * picked.length)).foldlM (init := all) fun all i => do
      (← entry (← entry picked (i / 2)) (i % 2)).zipIdx.foldlM (init := all) (lane b y l mixed i)
theorem digits_in_follows (i : Usize) (hi : i.val < c.layout.slots.val.length) (all : Slice (alloc.vec.Vec U32)) {n all' t}
    (e : slot b (replies c.run) (natLists all.val) (n, .of c.layout.slots.val[i.val].2) c.run = some (all', t)) :
    t = c.run ∧ batch.Batch.digits_in c i all ⦃ a => natLists a.val = all' ⦄ := by
  simp only [slot, run_bind, run_may, run_look] at e
  obtain ⟨P, _, ⟨e1, rfl⟩, mixed, _, ⟨⟨t', e2⟩, rfl⟩, e⟩ := e
  have inner : ∀ {j a s a' s'}, (entry P (j / 2) >>= fun u => entry u (j % 2) >>= fun v => v.zipIdx.foldlM
      (lane b (replies c.run) (.of c.layout.slots.val[i.val].2) mixed j) a : Plays (List (List ℕ))) s = some (a', s') → s' = s := by
    intro j a s a' s' e
    simp only [run_bind, run_entry] at e
    obtain ⟨_, _, ⟨_, e1⟩, _, _, ⟨_, e2⟩, e⟩ := e
    cases e1; cases e2
    exact foldlM_keeps (fun _ _ x => x = s) e rfl fun _ _ _ _ _ _ hs e => (lane_keeps e).trans hs
  refine ⟨foldlM_keeps (fun _ _ x => x = c.run) e rfl fun _ _ _ _ _ _ hs e => (inner e).trans hs, ?_⟩
  have big := usize_big
  unfold batch.Batch.digits_in batch.Batch.digit_lines batch.Batch.digits_in_loop
  step as ⟨sl, hsl⟩
  obtain ⟨n, l⟩ := sl
  obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hsl]
  simp only [uncurry_apply_pair]
  step with picked_follows B h _ hi e1 as ⟨pk, hpk⟩
  step with (B.plays B.words _ _ h.fields.2.2.2.2.2.2 c.run _ 0#usize (slice [])).2.1 _ e2 as ⟨z, hz⟩
  have hl : pk.val.length ≤ 3 := by
    have : ∀ {l : List ℕ} {f : List (List (List ℕ)) → ℕ → Option (List (List (List ℕ)))} {a b}, (∀ a k b, f a k = some b → b.length = a.length) →
        l.foldlM f a = some b → b.length = a.length := by
      intro l f a b hf e
      induction l generalizing a with
      | nil => cases e; rfl
      | cons k l ih =>
        obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
        rw [ih e2, hf _ _ _ e1]
    have e3 := this (fun a k b e => by
      obtain ⟨m, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      exact List.foldlRecOn (motive := fun x : List (List (List ℕ)) => x.length = a.length) _ _ rfl fun _ h _ _ => by simp [h]) e1
    rw [← hpk, List.length_map, List.length_map] at e3
    exact e3 ▸ (h.slot hi).lots.1
  step as ⟨m, hm⟩
  refine range_follows _ _ (fun _ x y s => natLists x.val = y ∧ s = c.run) _ _ _ (by simp [hm, ← hpk]) e ⟨rfl, rfl⟩ ?_ ?_
  · rintro g it it' x _ _ y s hg en ⟨rfl, rfl⟩ e
    have keep := inner e
    simp only [run_bind, run_entry] at e
    obtain ⟨_, _, ⟨h1, e1⟩, _, _, ⟨h2, e2⟩, e⟩ := e
    cases e1; cases e2
    subst hpk
    simp only [natLists, List.length_map, List.getElem_map] at h1 h2 e
    simp only [batch.Batch.digits_in_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    step as ⟨i4, hi4⟩
    simp only [← hi3, ← ha, ← hi4] at h2 e
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step with digits_of_follows B h i i1 i2 hi hi1 hi2 v.deref w.deref x (by rw [deref_val, deref_val, hv, hw]; exact hz ▸ e) as ⟨o, ho⟩
    exact ⟨_, rfl, ho, keep⟩
  · rintro it it' x en ⟨h, -⟩
    simp only [batch.Batch.digits_in_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem digits_follows (e : b.digits c.run = some ((), r)) : batch.Batch.digits c ⦃ c' => c' = { c with run := r } ⦄ := by
  obtain ⟨ep, -, hs, hp, -⟩ := h.fields
  have big := usize_big
  have hn : c.layout.profile.slots.val ≤ 13 := by
    have := h.formed.1.packs; have := h.formed.1.sizes
    rw [show b.layout.profile = _ from ep] at *
    simp only [Profile.of] at *
    omega
  obtain ⟨_, _, e0, e⟩ := run_bind.1 e
  obtain ⟨rfl, rfl⟩ := of_shown e0
  obtain ⟨room, t1, e1, e⟩ := run_bind.1 e
  obtain ⟨all, t2, e2, e⟩ := run_bind.1 e
  have one : ∀ {i s a s'}, (do pure (List.replicate (← b.powersAt i).2 0) : Plays (List ℕ)) s = some (a, s') → s' = s := by
    intro i s a s' e
    obtain ⟨⟨w, n⟩, _, e, e'⟩ := run_bind.1 e
    cases e'
    exact (powersAt_code hp e).1
  obtain rfl : t1 = c.run := by
    rw [mapM_as_fold] at e1
    exact foldlM_keeps (fun _ _ x => x = c.run) e1 rfl fun _ _ _ _ _ _ hs e => by
      obtain ⟨_, _, e, e'⟩ := run_map.1 e
      cases e'; exact (one e).trans hs
  rw [hs] at e2
  have A : t2 = c.run ∧ batch.Batch.all_digits c ⦃ v => natLists v.val = all ⦄ := by
    have keep : t2 = c.run := by
      refine (foldlM_keeps (fun _ _ x => x = c.run) e2 rfl fun k hk a _ _ _ hs e => ?_)
      subst hs
      simp only [slotsOf, List.length_map, List.getElem_map] at hk e
      simp only [run_bind, run_may, run_look] at e
      obtain ⟨P, _, ⟨e1, rfl⟩, mixed, _, ⟨⟨t', e2⟩, rfl⟩, e⟩ := e
      refine foldlM_keeps (fun _ _ x => x = c.run) e rfl fun _ _ _ _ _ _ hs e => ?_
      simp only [run_bind, run_entry] at e
      obtain ⟨_, _, ⟨_, e1⟩, _, _, ⟨_, e2⟩, e⟩ := e
      cases e1; cases e2
      exact foldlM_keeps (fun _ _ x => x = c.run) e hs fun _ _ _ _ _ _ hs e => (lane_keeps e).trans hs
    refine ⟨keep, ?_⟩
    unfold batch.Batch.all_digits batch.Batch.slots batch.Batch.all_digits_loop0 batch.Batch.all_digits_loop1
    simp only [bind_tc_ok]
    step as ⟨m, hm⟩
    apply spec_bind (Pₘ := fun v => natLists v.val = room)
    · refine map_follows _ _ _ (fun x y s => natLists x.val = y ∧ s = c.run) _ _ _ (by simp [hm, ep, Profile.of]) e1 ⟨rfl, rfl⟩ ?_ ?_
      · rintro i it it' x _ _ y s hi en hy ⟨rfl, rfl⟩ e
        have keep := one e
        obtain ⟨⟨w, n⟩, _, e, e'⟩ := run_bind.1 e
        cases e'
        obtain ⟨-, a, ha, v, hv, -, hc⟩ := powersAt_code hp e
        simp only [List.getElem_range, Option.mem_def, List.length_range, ep, Profile.of, natLists, List.length_map] at ha hv hi hy
        obtain ⟨a1, ha⟩ := List.getElem?_eq_some_iff.1 ha
        obtain ⟨a2, hv⟩ := List.getElem?_eq_some_iff.1 hv
        simp only [batch.Batch.all_digits_loop0.body, en, bind_tc_ok, uncurry_apply_pair, batch.Batch.room]
        step as ⟨i1, hi1⟩
        step as ⟨a', ha'⟩
        obtain rfl : a' = a := by rw [ha', ← ha]; simp only [hi1]
        step as ⟨i2, hi2⟩
        step as ⟨v', hv'⟩
        obtain rfl : v' = v := by rw [hv', ← hv]; simp only [hi2]
        step with hc as ⟨k, hk⟩
        step as ⟨z, hz⟩
        step as ⟨o, ho⟩
        exact ⟨_, rfl, by simp [natLists, ho, hz, hk, nats], keep⟩
      · rintro it it' x en ⟨h, -⟩
        simp only [batch.Batch.all_digits_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, h⟩
    · rintro v rfl
      refine list_follows _ _ _ (fun _ x y s => natLists x.val = y ∧ s = c.run) _ _ _ _ (by simp [slotsOf]) e2 ⟨rfl, rfl⟩ ?_ ?_
      · rintro i it it' x _ _ y s - hi en ⟨rfl, rfl⟩ hi' e
        simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, slotsOf, List.length_map, List.getElem_map] at e hi'
        simp only [batch.Batch.all_digits_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
        apply spec_bind (lend _)
        rintro ⟨o, back⟩ ⟨ho, hback⟩
        simp only [uncurry_apply_pair]
        obtain ⟨keep, D⟩ := digits_in_follows (n := 0) B h i hi' o (by rw [ho]; exact e)
        step with D as ⟨o', ho'⟩
        exact ⟨_, rfl, by rw [hback, ho'], keep⟩
      · rintro it it' x en ⟨h, -⟩
        simp only [batch.Batch.all_digits_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, h⟩
  obtain ⟨rfl, A⟩ := A
  unfold batch.Batch.digits batch.Batch.digits_loop
  step with A as ⟨v, hv⟩
  subst hv
  refine loop.spec_decr_nat (fun x => x.1.val.length) (fun x => ∃ s, x.2 = { c with run := s } ∧
    ((natLists x.1.val).zipIdx.reverse.forM (m := Plays) fun (points, i) => if points = [] then pure () else do
      giveResidues (← entry (← entry (← entry b.layout.powers (i / 3)) (i % 3)) 0) points) s = some ((), r)) _ _ _ ?_ ⟨_, rfl, e⟩
  rintro ⟨v, _⟩ ⟨s, rfl, e⟩
  simp only [batch.Batch.digits_loop.body]
  step as ⟨o, v', ho, hv'⟩
  rcases List.eq_nil_or_concat v.val with hv | ⟨l, p, hv⟩
  · simp only [hv, natLists, List.map_nil, List.zipIdx_nil, List.reverse_nil, List.getLast?_nil] at e ho
    cases e
    simp [ho]
  · simp only [hv, List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, natLists, List.map_append, List.map_cons, List.map_nil,
      List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.length_map, Nat.zero_add] at e ho hv'
    obtain ⟨_, t, e1, e⟩ := run_bind.1 (show (_ >>= fun _ => _ : Plays Unit) s = _ from e)
    simp only [ho]
    step as ⟨z, hz⟩
    simp only [run_ite] at e1
    split at e1
    · next hc =>
      rw [if_pos (by simpa [hz, nats] using hc)]
      cases e1
      exact (spec_ok _).2 ⟨⟨_, rfl, by rw [hv']; exact e⟩, by simp [hv, hv']⟩
    · next hc =>
      rw [if_neg (by simpa [hz, nats] using hc)]
      simp only [run_bind, run_entry, hp] at e1
      obtain ⟨_, _, ⟨h1, e2⟩, _, _, ⟨h2, e3⟩, _, _, ⟨h3, e4⟩, e1⟩ := e1
      cases e2; cases e3; cases e4
      simp only [columnsOf, List.length_map, List.getElem_map, ← hv'] at h1 h2 h3 e1
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3⟩
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi1 hi3
      simp only [← hi1, ← ha, ← hi3] at h2 h3 e1
      step as ⟨u, hu⟩
      simp only [← hu] at h3 e1
      step with alloc.vec.Vec.index_usize_spec u 0#usize h3 as ⟨w, hw⟩
      simp only [yedoma.seed_engine.run.Run.give_residues, hw, show (0#usize : Usize).val = 0 from rfl, of_giveResidues e1, bind_tc_ok, spec_ok]
      exact ⟨⟨_, rfl, by rw [hv']; exact e⟩, by simp [hv, hv']⟩

end Refine.Yedoma.Proof.Batch
