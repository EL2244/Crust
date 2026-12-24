import Refine.RimeEarned.Proof.FixedSet.Held
/-! # Boxes and Load -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

variable {y : record.Made} {m : Made}
theorem index_full {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem min16 (i j : U16) : (core.cmp.impls.OrdU16.min i j).val = min i.val j.val := by
  unfold core.cmp.impls.OrdU16.min; split <;> scalar_tac
theorem max16 (i j : U16) : (core.cmp.impls.OrdU16.max i j).val = max i.val j.val := by
  unfold core.cmp.impls.OrdU16.max; split <;> scalar_tac
theorem key_id_spec (C : Computes φ) (set key sid) (i j : U16) (h : i.val ≤ 17 ∧ j.val ≤ 17) :
    recover.key_id set key sid i j ⦃ a => bytes a.val = keyId φ (Mldsa.par set) (bytes key.val) (bytes sid.val) i.val j.val ⦄ := by
  have := usize_big
  have ls : sid.to_slice.length = 64 := by simp
  unfold recover.key_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_spec _ _ "id" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (public_spec C h1 _) fun label hl => ?_
  rw [to_slice_val] at hl
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i6, h6⟩
  have e3 : i3.val = 2 ^ 8 * min i.val j.val := by
    rw [h3, core.convert.num.FromU32U16.from_val_eq, h1, min16, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simp only [UScalarTy.U32_numBits_eq]; omega
  have e6 : i6.val = 2 ^ 20 * max i.val j.val := by
    rw [h6, core.convert.num.FromU32U16.from_val_eq, h4, max16, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simp only [UScalarTy.U32_numBits_eq]; omega
  step as ⟨pair, hp⟩
  step as ⟨v, _, lv⟩
  · exact array_clone _
  simp only [wipe.Wiped.new, alloc.vec.Vec.deref_mut, bind_tc_ok, Array.to_slice_mut]
  have lv' : v.slice.length = 1 := lv
  refine spec_bind (C.f key frame.ID pair label v.slice (by rw [lv']; omega) (by rw [lv']; decide)) fun B hB => ?_
  rw [lv'] at hB
  have lB : B.val.length = 1 := by simpa using congrArg List.length hB
  step as ⟨a1, ha1⟩
  · show 0 < B.val.length; omega
  step as ⟨s5, h5, l5⟩
  step as ⟨s6, h6⟩
  have e1 : bytes a1.val = φ.block (bytes key.val) 1 (2 ^ 8 * min i.val j.val + 2 ^ 20 * max i.val j.val) (φ.HR (Mldsa.par set) "id" [bytes sid.val]) := by
    have := congrArg (·[0]?) hB
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lB ▸ Nat.one_pos : 0 < B.val.length), Option.map_some,
      List.range_one, List.getElem?_cons_zero, Option.some.injEq] at this
    rw [ha1]
    refine this.trans ?_
    rw [hl, hp, e3, e6, show frame.ID.val = 1 by unfold frame.ID; rfl]; rfl
  rw [Array.from_slice_val _ _ (by rw [h6]; exact l5), h6, h5, to_slice_val, List.slice_zero_j, bytes_take, e1]; rfl
theorem own_key_spec (C : Computes φ) (set) (root : Slice U8) (h : root.length ≤ 2 ^ 20) :
    recover.own_key set root ⦃ k => bytes k.val = ownKey φ (Mldsa.par set) (bytes root.val) ⦄ := by
  have := usize_big
  unfold recover.own_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_spec _ _ "root/key" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (secret_spec C h1 _) fun w hw => ?_
  rw [index_full, bind_tc_ok]
  refine spec_mono (cut_spec _ _ _ (by simp)) fun k hk => ?_
  rw [hk, part, to_slice_val, bytes_take, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hw]; rfl
theorem close_box_spec (C : Computes φ) (seed gid) (i : U16) (secret : Slice U8) (h : secret.length ≤ 2 ^ 20) : recover.close_box seed gid i secret
    ⦃ r => Same r (closeBox φ (bytes seed.val) (bytes gid.val) i.val (bytes secret.val)) ∧ r.length = secret.length + 64 ⦄ := by
  have := usize_big
  have ls : seed.to_slice.length = 32 := by simp
  have lg : gid.to_slice.length = 64 := by simp
  unfold recover.close_box
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hk_spec _ "mac" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by omega)) fun f ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by omega)) fun f ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by omega)) fun f ⟨h4, l4⟩ => ?_
  refine spec_bind (public_spec C h4 _) fun mac hm => ?_
  have lm : mac.to_slice.length = 64 := by simp
  refine spec_bind (hk_spec _ "box" (by decide) (by decide)) fun f ⟨g0, m0⟩ => ?_
  refine spec_bind (part_spec g0 _ (by omega)) fun f ⟨g1, m1⟩ => ?_
  refine spec_bind (part_spec g1 _ (by omega)) fun f ⟨g2, m2⟩ => ?_
  refine spec_bind (stream_spec C g2 _) fun p ⟨hp, lp⟩ => ?_
  refine spec_bind (xor_spec p.slice secret (lp.trans (by simp))) fun s ⟨hs, ls'⟩ => ?_
  have l7 : s.length = secret.length := ls'.trans (lp.trans (by simp))
  refine spec_mono (join_spec _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun r hr => ?_
  simp only [to_slice_val, deref_val, vec_mk_val] at hr hm hp
  refine ⟨?_, by show r.val.length = _; rw [hr, List.length_append, mac.property]; exact congrArg (· + 64) l7⟩
  rw [Same, hr, bytes_append, hs, show bytes p.slice.val = _ from hp, hm, closeBox, bytes_length]
  rfl
theorem open_box_spec (C : Computes φ) (seed gid) (i : U16) (box : Slice U8) (h : 64 ≤ box.length ∧ box.length ≤ 2 ^ 21) :
    recover.open_box seed gid i box ⦃ (Gives (fun v z => Same v z ∧ v.length = box.length - 64) ·
      (openBox φ (bytes seed.val) (bytes gid.val) i.val (bytes box.val))) ⦄ := by
  have := usize_big
  have ls : seed.to_slice.length = 32 := by simp
  have lg : gid.to_slice.length = 64 := by simp
  unfold recover.open_box
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨len, hlen⟩
  have el : len.val = box.length - 64 := by simpa using hlen
  refine spec_bind (hk_spec _ "box" (by decide) (by decide)) fun f ⟨g0, m0⟩ => ?_
  refine spec_bind (part_spec g0 _ (by omega)) fun f ⟨g1, m1⟩ => ?_
  step as ⟨s2, e2, l2⟩
  refine spec_bind (part_spec g1 _ (by omega)) fun f ⟨g2, m2⟩ => ?_
  refine spec_bind (stream_spec C g2 _) fun p ⟨hp, lp⟩ => ?_
  step as ⟨s4, e4, l4⟩
  refine spec_bind (xor_spec p.slice s4 (by rw [l4]; exact lp)) fun s ⟨hs, ls'⟩ => ?_
  have l7 : s.length = len.val := ls'.trans lp
  have l8 : (alloc.vec.Vec.deref ⟨s⟩).length = len.val := by simpa using l7
  refine spec_bind (hk_spec _ "mac" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by omega)) fun f ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by omega)) fun f ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by omega)) fun f ⟨h4, l4⟩ => ?_
  refine spec_bind (secret_spec C h4 _) fun w hw => ?_
  rw [index_full, bind_tc_ok]
  step as ⟨s11, h11, _⟩
  step as ⟨b, hb⟩
  simp only [to_slice_val, deref_val, vec_mk_val] at hw hp hb
  have es : bytes s.val = xorBytes (φ.HK "box" [bytes seed.val, (bytes box.val).drop (box.length - 64)] (box.length - 64))
      ((bytes box.val).take (box.length - 64)) := by
    rw [hs, show bytes p.slice.val = _ from hp, e2, e4, List.slice_zero_j, bytes_drop, bytes_take, el]; rfl
  have c : b = true ↔ φ.HK "mac" [bytes seed.val, bytes gid.val, le 2 i.val, bytes s.val] = (bytes box.val).drop (box.length - 64) := by
    rw [hb, ← bytes_inj, hw, h11, bytes_drop, el]; rfl
  simp only [openBox, bytes_length, ← es]
  split
  · next t => rw [need_pos (c.1 t)]; exact (spec_ok _).2 ⟨rfl, l7.trans el⟩
  · next t => rw [need_neg (mt c.2 t)]; exact (spec_ok _).2 rfl
theorem group_key_id_spec (h : IsMade y m) (i l : U16) (hi : 1 ≤ i.val ∧ i.val ≤ m.g.ρ.T) (hl : 1 ≤ l.val ∧ l.val ≤ m.g.ρ.T) :
    record.Made.key_id y i l ⦃ s => bytes s.val = m.keyId i.val l.val ⦄ := by
  have T := h.group.row.sizes.T
  have big := usize_big
  unfold record.Made.key_id
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e1 : i1.val = max i.val l.val := by rw [h1, max16]
  have e2 : i2.val = min i.val l.val := by rw [h2, min16]
  have le : i2.val ≤ i1.val := by omega
  step as ⟨i3, h3⟩
  step as ⟨a, ha⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = min i.val l.val := by rw [h5, min16]
  step as ⟨i7, h7⟩
  have e7 : i7.val = min i.val l.val - 1 := by rw [h7, core.convert.num.FromUsizeU16.from_val_eq, e5]
  have ea : a.val = 64 * (max i.val l.val - min i.val l.val) := by rw [ha, core.convert.num.FromUsizeU16.from_val_eq, h3, e1, e2]
  have lg : m.ids.length = m.g.ρ.T := by simpa using congrArg List.length h.ids.2
  have lx : y.ids.val.length = m.g.ρ.T := by rw [← lg, ← h.ids.1]; simp [owned]
  step as ⟨v, hv⟩
  have ev : bytes v.val = m.ids[min i.val l.val - 1]! := by
    rw [← h.ids.1, getElem!_pos _ _ (by simp only [owned, List.length_map]; omega), hv]; simp only [owned, List.getElem_map, e7]
  have lv : v.val.length = 64 * (m.g.ρ.T - (min i.val l.val - 1)) := by
    have := congrArg (·[min i.val l.val - 1]?) h.ids.2
    simp only [List.getElem?_map, List.getElem?_range (show min i.val l.val - 1 < m.g.ρ.T by omega),
      List.getElem?_eq_getElem (show min i.val l.val - 1 < m.ids.length by omega), Option.map_some, Option.some.injEq] at this
    rw [← bytes_length, ev, getElem!_pos _ _ (by omega), this]
  step as ⟨i8, h8⟩
  step as ⟨s, hs, _⟩
  · show i8.val ≤ v.val.length; omega
  rw [hs, List.slice, bytes_take, bytes_drop, ev, h8, Nat.add_sub_cancel_left, ea]; rfl
theorem listed_image_spec (h : IsGroup gx g) (hk : g.ρ.kind = .fixed) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ g.ρ.T) :
    recover.listed_image gx i ⦃ r => Same r (packQ g.images[i.val - 1]!) ⦄ := by
  obtain ⟨lg, all⟩ := h.images
  rw [if_pos hk] at lg
  have k8 := h.row.sizes.k
  have big := usize_big
  have lx : gx.images.val.length = g.ρ.T := all.length_eq.trans lg
  obtain ⟨l6, red, ev⟩ := List.Forall₂.get all (i := i.val - 1) (by omega) (by omega)
  simp only [List.get_eq_getElem] at l6 red ev
  rw [getElem!_pos _ _ (by omega), ← ev]
  unfold recover.listed_image recover.listed_image_loop
  refine spec_bind (image_len_spec h.row) fun n hn => ?_
  step as ⟨o, _, lo⟩
  have lo : o.val.length = 736 * g.ρ.k := lo.trans hn
  refine spec_bind (k2_spec h.row) fun k ek => ?_
  generalize ht : vq (gx.images.val[i.val - 1]'(by omega)).val g.ρ.k = t
  let F : Rq → Bytes := fun w => simpleBitPack (w.map fun e => (e.val : ℤ)) (2 ^ 23 - 1)
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => Mldsa.Written z.val o.val 0 ((t.toList.take k).flatMap F)) _ _ _ _ (by simp)
    (Mldsa.Written.nil _ (Nat.zero_le _)) ?_ ?_
  · rintro l it it' out hl en a3
    have hl : l.val < g.ρ.k := ek ▸ hl
    have lo' : out.val.length = 736 * g.ρ.k := a3.length.trans lo
    unfold nextOf at en
    simp only [recover.listed_image_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i2, h2⟩
    have e2 : i2.val = i.val - 1 := by rw [h2, core.convert.num.FromUsizeU16.from_val_eq]
    step as ⟨v, hv⟩
    have ev : v = gx.images.val[i.val - 1]'(by omega) := by rw [hv]; simp only [e2]
    have lv : v.val.length = g.ρ.k := ev ▸ l6
    step as ⟨a, ha⟩
    have ea : a = v.val[l.val]! := by rw [ha, getElem!_pos]
    step as ⟨i3, h3⟩
    refine spec_bind (pack_row a (ea ▸ ev ▸ red.2 _ hl) out.slice i3 (by show _ ≤ out.val.length; omega)) fun s1 w1 => ?_
    have er : rq a = t[l.val] := by rw [← ht, Mldsa.vq_getElem _ g.ρ.k _ hl, ea, ev]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Mldsa.take_succ_flatMap _ _ _ hl]
    exact a3.append (er ▸ w1) (by rw [Mldsa.length_take_flatMap _ F (fun _ => pack_length _) _ hl.le]; omega)
  · rintro it it' out en a3
    unfold nextOf at en
    simp only [recover.listed_image_loop.body, en, bind_tc_ok]
    rw [ek] at a3
    have whole := a3.whole (by rw [Mldsa.length_take_flatMap _ F (fun _ => pack_length _) _ le_rfl]; exact lo.symm)
    rw [List.take_of_length_le (by simp)] at whole
    exact (spec_ok _).2 ⟨_, rfl, whole.trans (packQ_eq _).symm⟩
theorem pairs_match_spec (C : Computes φ) (h : IsMade y m) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ m.g.ρ.T) (secret : Slice U8)
    (hs : secret.length = 32 * (m.g.ρ.T + 1) + 1) (a e : U16) (ha : 1 ≤ a.val ∧ a.val ≤ e.val) (he : e.val ≤ m.g.ρ.T + 1) :
    recover.pairs_match y i secret a e ⦃ b => (b = true ↔ ∀ l ∈ Ico a.val e.val, m.Matches φ i.val (bytes secret.val) l) ⦄ := by
  have T := h.group.row.sizes.T
  have big := usize_big
  unfold recover.pairs_match recover.pairs_match_loop
  refine span_loop steps16 _ (fun k (b : Bool) => b = true ↔ ∀ l, a.val ≤ l → l < k → m.Matches φ i.val (bytes secret.val) l) _ _ _ _
    ⟨fun _ l h1 h2 => absurd h2 (by omega), fun _ => rfl⟩ ?_ ?_
  · rintro l it it' b h1 h2 en ih
    simp only [recover.pairs_match_loop.body, en, bind_tc_ok, lift]
    have eb : (core.convert.num.FromUsizeBool.from (decide (l > i))).val = if i.val < l.val then 1 else 0 := by
      by_cases d : l > i
      · rw [if_pos (by scalar_tac)]; simp [d, core.convert.num.FromUsizeBool.from]
      · rw [if_neg (by scalar_tac)]; simp [d, core.convert.num.FromUsizeBool.from]
    step as ⟨p, hp⟩
    · rw [eb, core.convert.num.FromUsizeU16.from_val_eq]; split <;> omega
    have ep : p.val = if i.val < l.val then l.val - 1 else l.val := by
      rw [hp, eb, core.convert.num.FromUsizeU16.from_val_eq]; split <;> omega
    have lp : p.val ≤ m.g.ρ.T := by rw [ep]; split <;> omega
    step as ⟨i3, h3⟩
    refine spec_bind (cut_spec _ _ _ (by show _ + 32 ≤ _; omega)) fun key hk => ?_
    refine spec_bind (key_id_spec C _ key y.sid i l (by omega)) fun z hz => ?_
    refine spec_bind (group_key_id_spec h i l hi (by omega)) fun s1 h1' => ?_
    refine spec_bind (same_spec _ _) fun r hr => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    have er : r = true ↔ m.Matches φ i.val (bytes secret.val) l.val := by
      rw [hr, to_slice_val, ← bytes_inj, hz, h1', hk, h.sid, h.group.row.set, part, bytes_take, bytes_drop, h3, ep]; rfl
    rw [Bool.and_eq_true, ih, er]
    refine ⟨fun ⟨u, v⟩ j m1 m2 => ?_, fun u => ⟨fun j m1 m2 => u j m1 (by omega), u _ h1 (by omega)⟩⟩
    by_cases d : j = l.val
    · exact d ▸ v
    · exact u j m1 (by omega)
  · rintro it it' b en ih
    simp only [recover.pairs_match_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ih.trans ?_⟩
    rw [max_eq_right ha.2]
    simp only [mem_Ico, and_imp]
theorem equal_spec (a : Slice SignedPoly) (hl : a.val.length ≤ 16) : recover.equal a a ⦃ (· = true) ⦄ := by
  have := @usize_big
  unfold recover.equal recover.equal_loop
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r : I32 => r.val = 0) (index_loop _ (fun _ (r : I32) => r.val = 0) _ _ _ _ (by simp) rfl ?_ ?_) fun r hr => ?_
  · rintro c it it' r hc e hr
    obtain rfl : r = 0#i32 := IScalar.eq_of_val_eq hr
    have hc : c.val < 256 * a.val.length := by simpa [hn] using hc
    unfold recover.equal_loop.body
    unfold nextOf at e
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩
    step as ⟨p, hp⟩
    step as ⟨u, hu⟩
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    step as ⟨p', hp'⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    obtain rfl : i3 = i := UScalar.eq_of_val_eq (by omega)
    obtain rfl : i4 = i1 := UScalar.eq_of_val_eq (by omega)
    rw [show v = u by rw [hv, hu]; simp only [hp, hp']]
    simp [IScalar.val, IScalar.bv_or, IScalar.bv_xor]
  · rintro it it' r e h
    unfold recover.equal_loop.body
    unfold nextOf at e
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · obtain rfl : r = 0#i32 := IScalar.eq_of_val_eq hr
    simp [core.hint.black_box, ct.open]
theorem drawn_spec (C : Computes φ) (h : IsMade y m) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ m.g.ρ.T) (seed : Slice U8) (hs : seed.length = 32)
    (r : U8) : recover.drawn y i seed r ⦃ (Gives (fun v X => Holds (m.g.ρ.l + m.g.ρ.k) v.val X ∧ Within (256 * (m.g.ρ.l + m.g.ρ.k)) (2 ^ 19) X) ·
      (must .fault (piece φ m.g.ρ (pieceKey φ m.g.ρ.P (bytes seed.val) m.sid (others m.g.ρ.T i.val)) m.sid (others m.g.ρ.T i.val) r.val))) ⦄ := by
  have T := h.group.row.sizes.T
  have et := h.group.row.t
  unfold recover.drawn
  refine spec_bind (others_spec y.g.row.t i (by omega)) fun set ⟨hset, lset⟩ => ?_
  rw [et] at hset
  have ld : set.deref.length ≤ 3 := by simpa using lset
  refine spec_bind (piece_key_spec C h.group.row seed y.sid set.deref (by omega)) fun k hk => ?_
  obtain ⟨sh, hsh⟩ := shape_returns h.group.row h.fixed
  rw [hsh, bind_tc_ok]
  refine spec_bind (piece_draw_spec C h.group.row h.fixed hsh k y.sid set.deref r (by omega)) fun o ho => ?_
  rw [hk, deref_val, hset, h.sid] at ho
  generalize piece φ m.g.ρ _ m.sid _ r.val = z at ho
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | some hv => exact (spec_ok _).2 hv
theorem load_spec (C : Computes φ) (h : IsMade y m) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ m.g.ρ.T) (secret : Slice U8)
    (hs : secret.length = 32 * (m.g.ρ.T + 1) + 1) : recover.load y i secret ⦃ (Gives IsSigner · (load φ m i.val (bytes secret.val))) ⦄ := by
  have T := h.group.row.sizes.T
  have big := usize_big
  have et := h.group.row.t
  unfold recover.load
  simp only [lift, bind_tc_ok, core.hint.black_box]
  have cut32 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) secret { «end» := 32#usize }
      ⦃ s => s.val = secret.val.slice 0 32 ∧ s.length = 32 ⦄ := by
    refine spec_mono (P₀ := fun s => s.val = secret.val.slice 0 32 ∧ s.length = 32) ?_ fun _ h => h
    have : (32#usize).val ≤ secret.length := by show 32 ≤ _; omega
    step*
  obtain ⟨s, is, es, ls⟩ := spec_imp_exists cut32
  obtain ⟨key, ek, hkey⟩ := spec_imp_exists (own_key_spec C y.g.row.set s (by omega))
  simp only [is, ek, bind_tc_ok]
  rw [es, List.slice_zero_j, bytes_take, h.group.row.set] at hkey
  refine spec_bind (key_id_spec C _ key y.sid i i (by omega)) fun a ha => ?_
  refine spec_bind (group_key_id_spec h i i hi hi) fun s2 h2 => ?_
  refine spec_bind (same_spec _ _) fun own hown => ?_
  rw [to_slice_val, ← bytes_inj, ha, h2, hkey, h.sid, h.group.row.set] at hown
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨s3, e3, l3⟩
  have e3' : bytes s3.val = part (bytes secret.val) (32 * m.g.ρ.T) 32 := by
    rw [e3, List.slice, bytes_take, bytes_drop, show i8.val - i6.val = 32 by omega, show i6.val = 32 * m.g.ρ.T by omega]; rfl
  step as ⟨i1, h1⟩
  step as ⟨i2, h2'⟩
  step as ⟨r, hr⟩
  step as ⟨r', hr'⟩
  subst hr'
  have er : num (bytes secret.val) (32 * (m.g.ρ.T + 1)) 1 = r'.val := by
    have : part secret.val i2.val 1 = [r'] := by rw [hr, part, List.drop_eq_getElem_cons (by scalar_tac)]; rfl
    rw [num, ← number_one, ← show i2.val = 32 * (m.g.ρ.T + 1) by omega, part, ← bytes_drop, ← bytes_take]
    exact congrArg (number <| bytes ·) this
  simp only [load, er]
  split
  case isFalse c => rw [need_neg fun a => c (hown.2 a.1)]; exact (spec_ok _).2 rfl
  next c =>
  have e4 : (UScalar.cast .U16 y.g.row.t).val = m.g.ρ.T := by rw [UScalar.cast_val_eq, et]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine spec_bind (pairs_match_spec C h i hi secret hs i4 i5 (by omega) (by omega)) fun b hb => ?_
  rw [show Ico i4.val i5.val = Ioc i.val m.g.ρ.T by ext l; simp only [mem_Ico, mem_Ioc]; omega] at hb
  split
  case isFalse d => rw [need_neg fun a => d (hb.2 a.2.2)]; exact (spec_ok _).2 rfl
  next d =>
  have tries : piece.TRIES.val = 64 := by unfold piece.TRIES; rfl
  split
  case isTrue t => rw [need_neg fun a => by have := a.2.1; scalar_tac]; exact (spec_ok _).2 rfl
  next t =>
  rw [need_pos ⟨hown.1 c, by scalar_tac, hb.1 d⟩, except_ok_bind]
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (drawn_spec C h i hi s3 (by omega) r')
  rw [e3'] at ho
  simp only [eo, bind_tc_ok]
  generalize piece φ m.g.ρ _ m.sid _ r'.val = z at ho
  rcases o with v | e <;> rcases z with _ | X <;> simp only [must_some, must_none, gives_ok, gives_err, gives_ok_err, gives_err_ok] at ho
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ho
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have hd : Holds (m.g.ρ.l + m.g.ρ.k) (alloc.vec.Vec.deref v).val X := by simpa using ho.1
  have k8 := h.group.row.sizes.k
  refine spec_bind (equal_spec _ (by rw [hd.1]; omega)) fun b0 hb0 => ?_
  rw [if_pos hb0]
  refine spec_bind (image_spec h.group.matrix.1 _ hd ho.2) fun w ⟨hw, _⟩ => ?_
  refine spec_bind (listed_image_spec h.group h.fixed i hi) fun u hu => ?_
  refine spec_bind (same_spec _ _) fun b1 hb1 => ?_
  rw [deref_val, deref_val, ← bytes_inj, hw, hu] at hb1
  simp only [must_some, except_ok_bind]
  split
  swap
  · next c' => rw [need_neg (mt hb1.2 c')]; exact (spec_ok _).2 rfl
  next c' =>
  rw [need_pos (hb1.1 c'), except_ok_bind]
  obtain ⟨⟨k, e1⟩, sl, e2⟩ := digests_return C h.group.row i key v.deref (by show (alloc.vec.Vec.deref v).val.length ≤ _; rw [hd.1]; omega)
  have kind : y.g.row.kind = .Fixed := by have := h.group.row.kind.trans h.fixed; revert this; cases y.g.row.kind <;> simp [RimeEarned.kind]
  obtain ⟨ok1, ok2⟩ := sealed_piece (x := ⟨key, v, k, sl⟩) kind e1 e2
  simp only [e1, e2, bind_tc_ok, paired_eq (x := ⟨key, v, k, sl⟩) e1, holds_eq (x := ⟨key, v, k, sl⟩) e2, decide_true, if_true]
  refine spec_bind (pairs_match_spec C h i hi secret hs 1#u16 i ⟨le_rfl, hi.1⟩ (by omega)) fun b2 hb2 => ?_
  replace hb2 : b2 = true ↔ ∀ l ∈ Ico 1 i.val, m.Matches φ i.val (bytes secret.val) l := hb2
  split
  swap
  · next c2 => rw [need_neg (mt hb2.2 c2)]; exact (spec_ok _).2 rfl
  next c2 =>
  rw [need_pos (hb2.1 c2)]
  have N := h.group.row.sizes.N.2.2 h.fixed
  have base : m.g.ρ.base = 1 := if_neg (by rw [h.fixed]; decide)
  refine (spec_ok _).2 ⟨h.group, ⟨rfl, by show m.g.ρ.base ≤ i.val; omega, by show i.val < m.g.ρ.base + m.g.ρ.N; omega⟩,
    (spec_ok _).2 hkey, fun c => absurd h.fixed c, fun set _ _ => ?_, ok1⟩
  rw [ok2]
  exact spec_bind (form_spec h.group.row _ ho.1 ho.2) fun f hf => (spec_ok _).2 hf
end Refine.RimeEarned.FixedSet
