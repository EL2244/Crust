import Refine.Seed.Proof.Session.Posts

/-! # The plan's calls, pads, columns, the frame and the reply -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

open _root_.Seed.Session (share column Whole)

/-! ## The plan's calls -/

section Plan
variable {pl : setup.Plan} (h : PlanOk pl)
include h
theorem rows_call : setup.Plan.rows pl ⦃ r => r.val = rowsOf pl ⦄ := (plans.2.2 pl h).1
theorem keyed_call (k : Usize) (hk : k.val ≤ pl.count.val) :
    setup.Plan.keyed pl k ⦃ r => r.val = pl.first.val + k.val * pl.every.val ⦄ := (plans.2.2 pl h).2.2.1 k hk
theorem pad_len_call (u : Usize) : setup.Plan.pad_len pl u ⦃ r => r.val = padLen pl u.val ⦄ := (plans.2.2 pl h).2.2.2.2.2.1 u
theorem pad_at_call (u : Usize) (h1 : 1 ≤ u.val) (h2 : u.val ≤ rowsOf pl + 1) :
    setup.Plan.pad_at pl u ⦃ r => r.val = padAt pl u.val ⦄ := (plans.2.2 pl h).2.2.2.2.2.2.1 u h1 h2
theorem mask_at_call (u : Usize) (h1 : 1 ≤ u.val) (h2 : u.val ≤ rowsOf pl + 1) :
    setup.Plan.mask_at pl u ⦃ r => r.val = maskAt pl u.val ⦄ := (plans.2.2 pl h).2.2.2.2.2.2.2.1 u h1 h2
theorem pairs_len_call : setup.Plan.pairs_len pl ⦃ r => r.val = pairsLen pl ⦄ := (plans.2.2 pl h).2.2.2.2.2.2.2.2
end Plan

theorem width21 : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl

variable {st : setup.Setup}

theorem setup_sizes (h : SetupOk st) : st.n.val ≤ 128 ∧ 1 ≤ st.f.val ∧ st.f.val ≤ 42 ∧ 2 * st.f.val + 1 ≤ st.t.val ∧
    st.t.val ≤ st.n.val ∧ st.n.val + st.f.val < 2 * st.t.val := by
  obtain ⟨a, b, c, d, -⟩ := h; omega

theorem dealtLen_le (h : PlanOk st.plan) : dealtLen st ≤ 2 ^ 27 := by have := pairsLen_le h; unfold dealtLen; omega

theorem setSlice_get (l s : List U16) (a : ℕ) (h : a + s.length ≤ l.length) :
    (l.setSlice! a s).length = l.length ∧
    ∀ i, (l.setSlice! a s)[i]! = if a ≤ i ∧ i < a + s.length then s[i - a]! else l[i]! := by
  have e : l.setSlice! a s = l.take a ++ (s ++ l.drop (a + s.length)) := by
    simp only [List.setSlice!]
    rw [min_eq_left (by omega), List.take_length, List.append_assoc]
  rw [e]
  refine ⟨by simp; omega, fun i => ?_⟩
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_take, min_eq_left (show a ≤ l.length by omega),
    List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

theorem pad_pairOf {tl : ℕ} (l : List F) (h : 21 + tl + 21 ≤ l.length) :
    padList (pairOf tl l).1 = l.take (21 + tl) ∧ List.ofFn (pairOf tl l).2 = (l.drop (21 + tl)).take 21 := by
  refine ⟨?_, ofFn_getD l _ 21 h⟩
  rw [List.take_add]
  exact congrArg₂ _ (by have := ofFn_getD l 0 21 (by omega); simp only [Nat.zero_add] at this; exact this) (ofFn_getD l 21 tl (by omega))

section
variable [varve.Ext] {H : Calls} (hH : CallsAre H)
include hH

/-- The pads and masks of all rows at one address. -/
theorem pairs_is (st : setup.Setup) (h : PlanOk st.plan) (run : Std.Array U8 48#usize) (j k : U16) (κ : Std.Array U8 32#usize)
    (hj : j.val < 256) (hk : k.val < 256) :
    table.pairs st run j k κ ⦃ z => Is z.val.val (pairsList (st := st) fun v => pairOf _ (H.pad (dig run) (v.val + 1) j.val k.val
      (H.key (dig run) (v.val + 1) j.val k.val (key κ)) (padLen st.plan (v.val + 1) + 21))) ⦄ := by
  have big := usize_big
  have hW := width21
  have R := rows_le h
  have L := pairsLen_le h
  have E := pairsLen_eq st
  obtain ⟨y, hy⟩ : ∃ y : Pairs (model st), (fun v : Rows st => (pairOf _ (H.pad (dig run) (v.val + 1) j.val k.val
    (H.key (dig run) (v.val + 1) j.val k.val (key κ)) (padLen st.plan (v.val + 1) + 21)) : (model st).Pair v)) = y := ⟨_, rfl⟩
  rw [hy]
  unfold table.pairs table.pairs_loop
  (try dsimp only); refine spec_bind (pairs_len_call h) ?_; rintro n hn
  (try dsimp only); refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU16 0#u16 n rfl) ?_; rintro v ⟨hv, -⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (rows_call h) ?_; rintro i hi
  step as ⟨i2, hi2⟩
  refine index_loop _ (fun u (x : zeroize.Zeroizing (alloc.vec.Vec U16)) => 1 ≤ u ∧ x.val.val.length = pairsLen st.plan ∧
    (∀ c, x.val.val[c]!.val < 3329) ∧ ∀ c, c < padAt st.plan u ∨ padAt st.plan (rowsOf st.plan + 1) ≤ c ∧ c < maskAt st.plan u →
      fv x.val.val[c]! = (pairsList y).getD c 0) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simp [hv, hn], fun c => Reduced.at (by rw [hv]; intro x hx; rw [List.eq_of_mem_replicate hx]; decide) c,
      fun c hc => by simp [padAt_one h, maskAt] at hc; omega⟩ ?_ ?_
  · rintro u it it' x hu e ⟨a0, a1, a2, a3⟩
    obtain ⟨w, hw⟩ : ∃ w : Rows st, u.val = w.val + 1 := ⟨rowAt st (u.val - 1), by rw [rowAt_val h (by omega)]; omega⟩
    have s1 := padAt_succ h w.val
    have s2 := padAt_mono h (k := w.val + 1) (l := rowsOf st.plan) (by omega)
    have s3 := pad_ge st.plan (w.val + 1)
    have s4 := pad_le st.plan (w.val + 1)
    have s5 : maskAt st.plan (w.val + 1) = padAt st.plan (rowsOf st.plan + 1) + 21 * w.val := by simp [maskAt]
    have s6 : maskAt st.plan (w.val + 1 + 1) = padAt st.plan (rowsOf st.plan + 1) + 21 * (w.val + 1) := by simp [maskAt]
    unfold table.pairs_loop.body table.short_key table.pair
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (pad_len_call h u) ?_; rintro m hm
    (try dsimp only); refine spec_bind (pad_at_call h u a0 (by omega)) ?_; rintro pad hpad
    (try dsimp only); refine spec_bind (mask_at_call h u a0 (by omega)) ?_; rintro mask hmask
    simp only [bind_assoc]
    (try dsimp only); refine spec_bind (CallsAre.key_is hH run _ _ _ κ) ?_; rintro sk hsk
    step as ⟨m21, hm21⟩
    (try dsimp only); refine spec_bind (CallsAre.pad_is hH run _ _ _ sk m21 (by have := pad_le st.plan u.val; omega)) ?_; rintro both ⟨b1, b2⟩
    have cu : (UScalar.cast .U32 u).val = w.val + 1 := by simp; omega
    rw [hw] at hm hpad hmask a3
    rw [hsk, cu, cast8' _ hj, cast8' _ hk, hm21, hm, hW] at b2
    replace b2 : Is both.val _ := b2
    have bl : both.val.length = m.val + 21 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨s, back, e1, e2, e3⟩
    step as ⟨s1', e4, e5⟩
    (try dsimp only); refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s1' (by omega)) ?_; rintro s2' rfl
    step as ⟨i1, hi1⟩
    obtain ⟨l1, g1⟩ := setSlice_get x.val.val s2'.val pad.val (by scalar_tac)
    rw [← show (back s2').val = x.val.val.setSlice! pad.val s2'.val by rw [e3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!]] at l1 g1
    step as ⟨s3', back1, e6, e7, e8⟩
    step as ⟨s4', e9, e10⟩
    (try dsimp only); refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s3' s4' (by scalar_tac)) ?_; rintro s5' rfl
    obtain ⟨l2, g2⟩ := setSlice_get (back s2').val s5'.val mask.val (by scalar_tac)
    rw [← show (back1 s5').val = (back s2').val.setSlice! mask.val s5'.val by rw [e8]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!]] at l2 g2
    have i1' : Is s2'.val _ := e4 ▸ b2.slice 0 m.val
    have i2' : Is s5'.val _ := e9 ▸ b2.drop m.val
    have l3 : s2'.val.length = m.val := by scalar_tac
    have l4 : s5'.val.length = 21 := by scalar_tac
    obtain ⟨Q, q1⟩ := pads_drop h y w (masksList y)
    obtain ⟨Q', q2⟩ := masks_drop h y w []
    obtain ⟨p1, p2⟩ := pad_pairOf (tl := padLen st.plan (w.val + 1) - 21) _ (by rw [← b2.len]; omega)
    rw [← pairsList_eq] at q1
    rw [List.append_nil] at q2
    have yw := congrFun hy w
    rw [show 21 + (padLen st.plan (w.val + 1) - 21) = m.val by omega] at p1 p2
    refine ret ⟨_, rfl, by omega, l2.trans (l1.trans a1), fun c => ?_, fun c hc => ?_⟩
    · show (back1 s5').val[c]!.val < _
      rw [g2, g1]
      split_ifs
      exacts [Reduced.at i2'.red _, Reduced.at i1'.red _, a2 c]
    · show fv (back1 s5').val[c]! = _
      rw [hw] at hc
      rw [g2, g1]
      split_ifs with c1 c2
      · obtain ⟨d, rfl⟩ : ∃ d, c = mask.val + d := ⟨c - mask.val, by omega⟩
        rw [i2'.getD, hmask, ← getD_drop (pairsList _), Nat.add_sub_cancel_left]
        refine .symm ((congrArg (·.getD d 0) (q2.trans (congrArg (· ++ Q') (yw ▸ p2)))).trans ?_)
        have := b2.len
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
      · obtain ⟨d, rfl⟩ : ∃ d, c = pad.val + d := ⟨c - pad.val, by omega⟩
        rw [i1'.getD, hpad, ← getD_drop (pairsList _), Nat.add_sub_cancel_left]
        refine .symm ((congrArg (·.getD d 0) (q1.trans (congrArg (· ++ Q) (yw ▸ p1)))).trans ?_)
        have := b2.len
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega)]; rfl
      · exact a3 c (by omega)
  · rintro it it' x e ⟨-, a1, a2, a3⟩
    unfold table.pairs_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, is_iff.2 ⟨reduced_of _ fun c _ => a2 c, fvs_eq _ _ (a1.trans (pairs_length h y).symm) fun c hc => ?_⟩⟩
    rw [a3 c (by rw [hi2, hi, maskAt]; omega), List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
end

theorem through_fst {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] (J : Finset F) (y : F → A × B)
    (x : F) : (through J y x).1 = through J (fun i => (y i).1) x := by simp [through, Prod.fst_sum]

/-- The member's point of the polynomials that share the pads and masks at j. -/
theorem column_is (h : SetupOk st) (r : session.Member) (hd : table.Head) (j : U16) (len : Usize) {D : Finset F}
    {Y : F → (model st).Row} (h1 : words hd.dealers = numbers D) (h2 : Are r.shares.val ((rising D).map fun i => rowList (Y i)))
    (h3 : st.t.val ≤ #D) (h4 : len.val ≤ pairsLen st.plan) :
    session.Member.column r st hd j len ⦃ z =>
      Is z.val.val ((pairsList (through (low st.t.val D) (fun i => (Y i).1) (fv j))).take len.val) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes h
  have hp := h.2.2.2.2
  have l : hd.dealers.val.length = #D := by rw [← numbers_length, ← h1, words, Rust.nats_length]
  have lt : ((rising D).take st.t.val).length = st.t.val := by rw [List.length_take, rising_length]; omega
  unfold session.Member.column
  step as ⟨s, e1, e2⟩
  have i1 : Is s.val ((rising D).take st.t.val) := by simpa [e1] using (Is.of_numbers h1).slice 0 st.t.val
  (try dsimp only); refine spec_bind (through_is s _ len j i1 (by rw [deref_eq]; exact h2) (by omega) (by simp [rising_length]) fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hy)
    rw [row_length hp, dealtLen]; omega) ?_; rintro v hv
  rw [lt, ← List.map_take] at hv
  have := mix_vals (rowAxes st) ((rising_rises D).nodup.sublist (List.take_sublist st.t.val _)) Y (fv j) (n := len.val)
    (by rw [rowAxes_length hp, dealtLen]; omega)
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine ret ?_
  rw [← through_fst, ← List.take_append_of_le_length (l₂ := List.ofFn (n := 246) (through (low st.t.val D) Y (fv j)).2)
    (by rw [pairs_length hp]; exact h4), ← rowList_eq]
  exact this ▸ hv

theorem erase_spec (r : session.Member) : session.Member.erase r ⦃ o => o = { r with shares := alloc.vec.Vec.new _ } ⦄ := by
  unfold session.Member.erase
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (wipe_ok _) ?_; rintro s -
  exact ret rfl

/-! ## The frame of a run -/

theorem idxOf_numbers (M : Finset F) (i : F) : (numbers M).idxOf i.val = (rising M).idxOf i := by
  unfold numbers
  induction rising M with
  | nil => rfl
  | cons a l ih => 
    simp only [List.map_cons, List.idxOf_cons, ih]
    rw [show (a.val == i.val) = (a == i) from Bool.eq_iff_iff.2 (by
      rw [beq_iff_eq, beq_iff_eq, (ZMod.val_injective 3329).eq_iff])]

theorem nodes_eq {M : Finset F} {i : F} (hi : i ∈ M) (f : ℕ) :
    nodesL (numbers M) ((numbers M).idxOf i.val) f = (0 :: following f M i).map ZMod.val := by
  have pos : 0 < (rising M).length := List.length_pos_of_mem (mem_rising.2 hi)
  rw [nodesL, idxOf_numbers, following, List.map_cons, List.map_map, numbers, List.length_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun k _ => ?_)
  have := Nat.mod_lt ((rising M).idxOf i + k + 1) pos
  rw [getElem!_pos (List.map _ _) _ (by simpa using this), Function.comp, List.getD_eq_getElem _ _ this, List.getElem_map]

theorem cast_vals (l : List F) : (l.map ZMod.val).map (Nat.cast : ℕ → F) = l := cast_residues l

/-- The nodes are distinct, and they are the machine's. -/
theorem nodes_nodup (hs : SetupOk st) {M : Finset F} (hM : M ⊆ (model st).committee ()) (h : st.t.val ≤ #M) {i : F}
    (hi : i ∈ M) : (0 :: following st.f.val M i).Nodup := by
  obtain ⟨a1, a2, a3, a4, -⟩ := setup_sizes hs
  obtain ⟨b1, b2⟩ := following_spec hi (f := st.f.val) (by omega)
  refine List.nodup_cons.2 ⟨fun c => ?_, b1⟩
  have := (mem_committee a1).1 (hM (b2 _ c).1)
  simp at this

/-- The code's frame holds the run, the members and their keys. -/
structure FrameIs (H : Calls) (st : setup.Setup) (π : Process) (m : Member (model st) (types st)) (fr : deal.Frame)
    (s : deal.Sharing) : Prop where
  run : dig fr.run = (runOf (planOf H st π m) (env H st π) m).1
  n : fr.n = st.n
  members : nats fr.members.val = numbers (members (env H st π) m)
  single : Single fr s
  deg : s.degree = st.f
  len : s.len.val = dealtLen st
  zero : s.zero = false
  range : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ st.n.val
  keys : fr.keys.val.length = fr.members.val.length
  valid : ∀ k ∈ fr.keys.val, H.kemValid (octets k)
  key : ∀ j, ∀ k ∈ m.joins j, (fr.keys.val.map octets).getD ((nats fr.members.val).idxOf j.val) [] = k.1

theorem frame_of {H π} {m : Member (model st) (types st)} {fr : deal.Frame} (hs : SetupOk st)
    (hj : ∀ j, ∀ x ∈ m.joins j, j ∈ (model st).committee () ∧ H.kemValid x.1)
    (e : (dig fr.run, fr.n, words fr.members, fr.keys.val.map octets, fr.sharings.val.map fun s => (s.degree, s.len.val, s.zero)) =
      ((runOf (planOf H st π m) (env H st π) m).1, st.n, numbers (members (env H st π) m),
        (present (rising (members (env H st π) m)) m.joins).map (·.2.1), [(st.f, dealtLen st, false)])) :
    ∃ s, FrameIs H st π m fr s := by
  obtain ⟨a1, a2, a3, a4, -⟩ := setup_sizes hs
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  obtain ⟨s, hs1, hs2⟩ := List.map_eq_singleton_iff.1 e5
  simp only [Prod.mk.injEq] at hs2
  have rg : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ st.n.val := fun j hj =>
    numbers_range a1 (dom_sub m.joins) _ (by
      show _ ∈ numbers (members (env H st π) m)
      rw [← e3]; exact List.mem_map_of_mem hj)
  have lm : fr.members.val.length = #(members (env H st π) m) := by rw [← numbers_length, ← e3, words, Rust.nats_length]
  have tot := present_total (rising (members (env H st π) m)) m.joins (fun j => (m.joins j).getD ([], [])) fun j h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_dom.1 (mem_rising.1 h)).2
    rw [hx]; rfl
  rw [tot, List.map_map] at e4
  refine ⟨s, e1, e2, e3, ⟨hs1, by rw [hs2.1]; omega, hs2.2.1 ▸ dealtLen_le hs.2.2.2.2, ?_, fun j hj => by
    have := rg j hj; omega⟩, hs2.1, hs2.2.1, hs2.2.2, rg, ?_, fun k hk => ?_, fun j k hk => ?_⟩
  · have := card_le_card (dom_sub (st := st) m.joins)
    rw [card_committee a1] at this
    exact lm.le.trans (this.trans a1)
  · rw [lm, ← rising_length]; simpa using congrArg List.length e4
  · obtain ⟨j, h, e⟩ := List.mem_map.1 (e4 ▸ List.mem_map_of_mem hk : octets k ∈ List.map _ _)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_dom.1 (mem_rising.1 h)).2
    rw [← e, Function.comp, hx]; exact (hj j x hx).2
  · have mem : j ∈ rising (members (env H st π) m) := mem_rising.2 (mem_dom.2 ⟨(hj j k hk).1, by rw [hk]; rfl⟩)
    rw [e4, show nats fr.members.val = _ from e3, idxOf_numbers, List.getD_eq_getElem _ _ (by
      simpa using List.idxOf_lt_length_of_mem mem), List.getElem_map, List.getElem_idxOf, Function.comp, hk]; rfl

/-- From the dealing on, a member holds its frame. -/
theorem World.frame [varve.Ext] {H π id signer m r} (w : World H st π id signer m r) (h : 2 ≤ number m.last) :
    ∃ fr s, r.frame = some fr ∧ FrameIs H st π m fr s := by
  have e := w.holds.2.2.2.2.2.2.2.2.2.1
  rw [if_pos h] at e
  obtain ⟨fr, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨s, hs⟩ := frame_of w.ready.2.1 (fun j x hx => ⟨(w.inv.joined j x hx).1, (w.inv.joined j x hx).2.2.1⟩) e2
  exact ⟨fr, s, e1, hs⟩

/-! ## The reply -/

section
variable [varve.Ext] {H : Calls} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} (w : World H st π id signer m r)
include w

theorem World.ok : SetupOk st := w.ready.2.1
theorem World.plan : PlanOk st.plan := w.ready.2.1.2.2.2.2
theorem World.big : 2 ^ 63 ≤ Usize.max := w.ready.1
theorem World.me : r.me.val = π.me ∧ 1 ≤ π.me ∧ π.me ≤ st.n.val := ⟨w.holds.1, w.ready.2.2.2.2.2.1, w.ready.2.2.2.2.2.2.1⟩
theorem World.me_lt : r.me.val < 256 := by have := w.me; have := (setup_sizes w.ok).1; omega
theorem World.pt_me : pt r.me = (π.me : F) := by rw [pt, fv, w.me.1]
theorem World.me_val : (π.me : F).val = π.me := val_cast (by have := w.me_lt; have := w.me.1; omega)

/-- A post of the machine's body and parts gives the machine's reply. -/
theorem World.post (m' : Member (model st) (types st)) (y : _root_.Seed.Session.Post (model st) (types st))
    (r' : session.Member) (step : session.Step) (ctx : Std.Array U8 48#usize) (body : Slice U8)
    (parts : Slice (alloc.vec.Vec U8)) (h1 : r'.me = r.me) (h2 : r'.hedge = r.hedge)
    (hs : step ≠ .Join → step ≠ .Show → r'.signer = some signer) (h3 : stepNumber (some step) = number m'.last)
    (h4 : dig ctx = contextOf st y.1) (h5 : nats body.val = bodyBytes H st π m' y.2.1)
    (h6 : parts.val.map octets = partsBytes H st π m' y) (hb : body.val.length ≤ 2 ^ 50)
    (hp : parts.val.length ≤ 128) (hq : ∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) :
    session.Member.post r' id step ctx body parts ⦃ o => o.2 = { r' with last := some step, context := ctx } ∧
      Log.outcome octets o.1 = (reply H st π m' id.signing signer y).elim (.inr .Signing) .inl ⦄ := by
  have e := w.holds.2.2.2.2.2.1.1
  refine spec_mono (post_spec w.calls w.laws w.big r' id step ctx body parts signer w.signing.1 w.signing.2 (by
    have := congrArg (·.2.1) e
    have := w.me_lt
    have := w.me.1
    simp only [sourceOf, h2] at *; omega) hs hb hp hq) fun o ho => ⟨ho.1, ?_⟩
  rw [ho.2, reply, h1, h2, e, h3, h4, h5, h6, w.me.1]

omit w in
theorem outcome_some {x m' y o} (e : next H st π m x = some (m', y)) (h1 : Holds H st π m' o.2)
    (h2 : Log.outcome octets o.1 = (reply H st π m' id.signing signer y).elim (.inr .Signing) .inl) :
    Outcome H st π id signer m r x o := by
  unfold Outcome; rw [e]; exact ⟨h1, h2⟩
omit w in
theorem outcome_none {x} (e : next H st π m x = none) :
    Outcome H st π id signer m r x (.Err (refusal H st π m x), if number m.last = 3 ∨ number m.last = 4 then
      { r with dealt := none, held := alloc.vec.Vec.new _ } else r) := by
  unfold Outcome; rw [e]
end

theorem no_parts : (Std.Array.empty (alloc.vec.Vec U8)).to_slice.val = [] := by simp [Std.Array.empty]
theorem no_bytes : (Std.Array.empty U8).to_slice.val = [] := by simp [Std.Array.empty]

end Refine.Seed.Session.Proof
