import Refine.Freshet.Proof.Prepare.Judges.Spares
/-! # The sums of the senders on the spares of one dealer -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (push_loop filter_loop red_of_get fq_eq_map)

theorem given_spec (x : coordinator.Judging) (hx : JudgingGood g x) (hs : g.s.Ok) (j r : Usize)
    (hj : j.val < x.counted.dealers.val.length) (hr : r.val < 2) : x.given j r ⦃ v => Red v.val ∧ v.val.length = x.senders.val.length ∧
      fq v.val = (rowsOf x.sums.val).map (·[2 * j.val + r.val]!) ⦄ := by
  have n2 := hs.2
  have big := usize_big
  obtain ⟨⟨hc, -, hr', ls, lr⟩, -, rs, -⟩ := hx
  have ld := (rising_sizes (show g.s.Rising (nats x.counted.dealers.val) from hc.2.1)).2
  have le := (rising_sizes (show g.s.Rising (nats x.senders.val) from hr')).2
  rw [nats_length] at ld le
  replace ls : x.sums.val.length = x.senders.val.length := by simpa [judgingOf] using ls
  obtain ⟨a, ea, ha⟩ := times shape.SPOT_TESTS 2 j (by omega) tests_val
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (uadd a r (by omega))
  unfold coordinator.Judging.given coordinator.Judging.given_loop
  refine spec_mono (push_loop _ (fun k y => y = (x.sums.val[k]!).val[2 * j.val + r.val]!) x.senders.len _ rfl ?_ ?_) ?_
  · intro k it it' o hk e ho
    rw [vec_len_val] at hk
    have lk : (x.sums.val[k.val]!).val.length = 2 * x.counted.dealers.val.length := by
      simpa [judgingOf, countedOf] using lr _ (List.mem_map_of_mem (get_mem (ls ▸ hk)))
    unfold coordinator.Judging.given_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.sums rfl (ls ▸ hk), ea, eb,
      vget (x.sums.val[k.val]!) (show b.val = 2 * j.val + r.val by omega) (by omega)]
    apply spec_bind (vpush o _ (by omega))
    rintro o' ⟨c, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, c, rfl⟩
  · intro it it' o e
    unfold coordinator.Judging.given_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro v ⟨h1, h2⟩
    rw [vec_len_val] at h1 h2
    refine ⟨red_of_get fun k hk => by rw [h2 k (h1 ▸ hk)]; exact (rs.get k).get _, h1, list_ext! (by simp [h1, ls]) fun k hk => ?_⟩
    rw [Refine.RangeKeys.fq_length, h1] at hk
    rw [fq_get, h2 k hk, map_get _ (by simpa [ls] using hk), rowsOf_get, fq_get]

theorem at_slots_spec (hw : Wide) (h : GroupIs grp g) (hf : sh.Fits g) (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (ws : alloc.vec.Vec U32)
    {deal : Bytes} {i : ℕ} (r1 : AllRed rows.val) (r2 : ∀ r ∈ rowsOf rows.val, r.length = g.s.width * sh.spares)
    (r3 : rows.val.length ≤ 5) (w1 : Red ws.val) (w2 : fq ws.val = spotWeights O g sh deal i) :
    coordinator.Judging.examine_loop1 ⟨0#usize, rows.len⟩ grp.setting.n grp.setting.f grp.setting.t grp.setting.slots
      grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members
      grp.basis rows ws (alloc.vec.Vec.new U32) ⦃ a => Red a.val ∧ a.val.length = 2 * rows.val.length ∧
        ∀ u < rows.val.length, ∀ r < 2, (fq a.val)[2 * u + r]! = (spotSums O g sh deal i (rowsOf rows.val)[u]!)[r]! ⦄ := by
  unfold coordinator.Judging.examine_loop1
  refine index_loop _ (fun k (a : alloc.vec.Vec U32) => Red a.val ∧ a.val.length = 2 * k ∧
    ∀ u < k, ∀ r < 2, (fq a.val)[2 * u + r]! = (spotSums O g sh deal i (rowsOf rows.val)[u]!)[r]!) _ 0#usize rows.len _ (by simp)
    ⟨Refine.RangeKeys.Red.nil, rfl, nofun⟩ ?_ ?_
  · rintro s it it' a hs e ⟨h1, h2, h3⟩
    rw [vec_len_val] at hs
    unfold coordinator.Judging.examine_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget rows rfl hs]
    apply spec_bind (sums_spec hw h hf _ _ a (by rw [deref_val]; exact r1.get _) (by rwa [deref_val]) h1
      (by simpa using r2 _ (List.mem_map_of_mem (get_mem hs))) (by rw [deref_val]; exact w2) (by omega))
    rintro a' ⟨s1, s2, s3⟩
    rw [deref_val, ← rowsOf_get] at s3
    refine (spec_ok _).2 ⟨_, rfl, s1, by omega, fun u hu r hr => ?_⟩
    have l : (fq a.val).length = 2 * s.val := by simpa using h2
    rw [s3, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with c | rfl
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, h3 u c r hr]
    · rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, ← List.getElem!_eq_getElem?_getD]
  · intro it it' a e h'
    unfold coordinator.Judging.examine_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

theorem column_spec (n r : Usize) (a : alloc.vec.Vec U32) (ha : Red a.val) (hl : a.val.length = 2 * n.val) (hr : r.val < 2) :
    coordinator.Judging.examine_loop2_loop0 ⟨0#usize, n⟩ a r (alloc.vec.Vec.new U32) ⦃ v => Red v.val ∧ v.val.length = n.val ∧
      fq v.val = (List.range n.val).map fun u => (fq a.val)[2 * u + r.val]! ⦄ := by
  have big : a.val.length ≤ Usize.max := a.property
  unfold coordinator.Judging.examine_loop2_loop0
  refine spec_mono (push_loop _ (fun k y => y = a.val[2 * k + r.val]!) n _ rfl ?_ ?_) ?_
  · intro k it it' o hk e ho
    obtain ⟨b, eb, hb⟩ := times shape.SPOT_TESTS 2 k (by omega) tests_val
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (uadd b r (by omega))
    unfold coordinator.Judging.examine_loop2_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, eb, ec, vget a (show c.val = 2 * k.val + r.val by omega) (by omega)]
    apply spec_bind (vpush o _ (by omega))
    rintro o' ⟨c, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, c, rfl⟩
  · intro it it' o e
    unfold coordinator.Judging.examine_loop2_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro v ⟨h1, h2⟩
    exact ⟨red_of_get fun k hk => by rw [h2 k (h1 ▸ hk)]; exact ha.get _, h1, fq_eq_map h1 fun k hk => by rw [h2 k hk, fq_get]⟩

theorem fits_spec (h : GroupIs grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j : Usize)
    (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (a : alloc.vec.Vec U32) (fits : alloc.vec.Vec Bool) (hj : j.val < x.counted.dealers.val.length)
    (lr : rows.val.length = g.s.slots) (ha : Red a.val) (la : a.val.length = 2 * g.s.slots)
    (hf : fits.val = .replicate x.senders.val.length true) :
    coordinator.Judging.examine_loop2 ⟨0#usize, shape.SPOT_TESTS⟩ x.counted.dealt.shape x.counted.dealt.sid x.counted.dealt.lives
      x.counted.dealt.keys x.counted.dealt.fronts x.counted.dealt.backs x.counted.dealt.out x.counted.dealt.named x.counted.dealers x.counted.deal
      x.counted.sorted x.seeds x.senders x.sums x.slots grp.setting.n grp.setting.f grp.setting.t grp.setting.slots
      grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members
      grp.basis j rows a fits ⦃ v => v.val.length = x.senders.val.length ∧ ∀ k < x.senders.val.length, v.val[k]! = true ↔
        ∀ r < 2, Meets g (nats x.senders.val) ((rowsOf x.sums.val).map (·[2 * j.val + r]!))
          ((List.range g.s.slots).map fun u => (fq a.val)[2 * u + r]!) k ⦄ := by
  unfold coordinator.Judging.examine_loop2
  refine index_loop _ (fun m (v : alloc.vec.Vec Bool) => v.val.length = x.senders.val.length ∧ ∀ k < x.senders.val.length,
    v.val[k]! = true ↔ ∀ r < m, Meets g (nats x.senders.val) ((rowsOf x.sums.val).map (·[2 * j.val + r]!))
      ((List.range g.s.slots).map fun u => (fq a.val)[2 * u + r]!) k) _ 0#usize _ _ (by simp)
    ⟨by simp [hf], fun k hk => by simp [hf, hk]⟩ ?_ ?_
  · rintro r it it' v hr e ⟨h1, h2⟩
    rw [tests_val] at hr
    unfold coordinator.Judging.examine_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    apply spec_bind (column_spec rows.len r a ha (by rw [vec_len_val, lr, la]) hr)
    rintro z ⟨z1, z2, z3⟩
    rw [vec_len_val, lr] at z2 z3
    apply spec_bind (given_spec x hx h.setting.ok j r hj hr)
    rintro y ⟨y1, y2, y3⟩
    apply spec_bind (slots_sift_spec h hx.2.2.2 _ _ _ v.slice (by rw [deref_val]; exact hx.1.2.2.1) (by rwa [deref_val])
      (by rwa [deref_val]) (by rwa [deref_val, deref_val]) (by rwa [deref_val]) (by rw [deref_val]; exact h1))
    rintro s ⟨s1, s2⟩
    simp only [deref_val] at s1 s2
    refine (spec_ok _).2 ⟨_, rfl, s1, fun k hk => ?_⟩
    rw [vec_mk_val, s2 k hk, Nat.forall_lt_succ_right, ← h2 k hk, y3, z3]
    rfl
  · intro it it' v e h'
    unfold coordinator.Judging.examine_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [tests_val] at h'⟩

theorem misfits_spec (S : alloc.vec.Vec U32) (fits : alloc.vec.Vec Bool) (hS : ∀ p ∈ nats S.val, p < 256)
    (hl : fits.val.length = S.val.length) : coordinator.Judging.examine_loop3 ⟨0#usize, fits.len⟩ S (alloc.vec.Vec.new U8) fits ⦃ v =>
      nats v.val = ((List.range S.val.length).filter fun k => !fits.val[k]!).map ((nats S.val)[·]!) ⦄ := by
  have big : fits.val.length ≤ Usize.max := fits.property
  unfold coordinator.Judging.examine_loop3
  refine spec_mono (filter_loop _ (fun y : U8 => y.val) (fun k => !fits.val[k]!) ((nats S.val)[·]!) fits.len ?_ ?_) fun r hr => ?_
  · intro k it it' v hk e hv
    rw [vec_len_val] at hk
    have := hS _ (get_mem (l := nats S.val) (j := k.val) (by rw [nats_length]; omega))
    unfold coordinator.Judging.examine_loop3.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget fits rfl hk, vget S rfl (hl ▸ hk), lift]
    split
    · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨by simp only [*, Bool.not_true], rfl⟩⟩
    · apply spec_bind (vpush v _ (by omega))
      rintro v1 ⟨b1, -⟩
      refine (spec_ok _).2 ⟨_, rfl, Or.inl ⟨by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 ‹_›, _, b1, ?_⟩⟩
      rw [nats_get] at this ⊢
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt this
  · intro it it' v e
    unfold coordinator.Judging.examine_loop3.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rwa [vec_len_val, hl] at hr

theorem examine_fields (x : Judging) (j : ℕ) : let c := x.counted; let i := c.dealers[j]!; let spare := c.sorted[i - 1]!.spare
    let e := x.examine O g j
    e.dealer = i ∧ (e.passes = true ↔ (∀ y < spare.length, Same O g x j y) ∧ 2 * g.s.f ≤ x.senders.length - e.misfits.length) ∧
      (e.caught = true ↔ ¬ ∀ y < spare.length, Same O g x j y) ∧
      e.openings = ((List.range spare.length).flatMap fun y => if spare[y]! < c.dealt.shape.keyLots then [] else (lotAt O g x j y).op) ∧
      ∃ p : ℕ → Bool, e.misfits = ((List.range x.senders.length).filter p).map (x.senders[·]!) ∧ ∀ k, p k = true ↔
        ¬ ∀ r < 2, Meets g x.senders (x.sums.map (·[2 * j + r]!)) ((List.range g.s.slots).map fun u => (spotSums O g c.dealt.shape c.deal i
          ((List.range spare.length).flatMap fun y => (lotAt O g x j y).atSlot g.s u))[r]!) k :=
  ⟨rfl, decide_eq_true_iff.trans (and_congr_left' (forall_congr' fun _ => imp_congr_left List.mem_range)),
    decide_eq_true_iff.trans (not_congr (forall_congr' fun _ => imp_congr_left List.mem_range)), rfl, _, rfl, fun _ => decide_eq_true_iff⟩

theorem examine_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j : Usize)
    (began : (checkingOf x.counted.dealt).Began g O) (hj : j.val < x.counted.dealers.val.length) :
    x.examine grp j ⦃ e => examinedOf e = (judgingOf x).examine O g j.val ∧ e.deal = x.counted.deal ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have big := usize_big
  have ef := U.group.setting.f
  have es := U.group.setting.slots
  obtain ⟨-, f2, -, -, -, -, s5, -⟩ := ok.sizes
  have hc : (countedOf x.counted).Ok g := hx.1.1
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hc.1.1
  have rs : g.s.Rising (nats x.senders.val) := hx.1.2.2.1
  have ei : (judgingOf x).counted.dealers[j.val]! = _ := nats_get _ _
  generalize hi : x.counted.dealers.val[j.val]! = i at ei
  have mi : i.val ∈ nats x.counted.dealers.val := ei ▸ get_mem (l := nats x.counted.dealers.val) (by rwa [nats_length])
  obtain ⟨i1, i2, i3, i4, i5⟩ := lots_of hc mi
  obtain ⟨p, ep, hp⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by rw [wide8]; omega)
  generalize ht : x.counted.sorted.val[i.val - 1]! = t at i4 i5
  have et : (judgingOf x).counted.sorted[i.val - 1]!.spare = nats t.spare.val := congrArg Sorted.spare i4
  have lt : t.spare.val.length = (shapeOf x.counted.dealt.shape).spares := (nats_length _).symm.trans i5.2.1
  have b0 := Nat.mul_le_mul (Group.sizes ok).2.2.2.2 (hf.sizes ok).2.2.2.2.2.2.2.2.2.2.2.1.le
  unfold coordinator.Judging.examine
  rw [began_on U hc.1 began, bind_tc_ok, if_pos rfl, if_neg (by scalar_tac)]
  simp only [vget x.counted.dealers rfl hj, hi, bind_tc_ok, lift, ep, vget x.counted.sorted hp i3, ht]
  apply spec_bind (width_spec U.group)
  intro wd hwd
  apply spec_bind (umul wd _ (by rw [vec_len_val, hwd, lt]; omega))
  intro len hlen
  rw [vec_len_val, hwd] at hlen
  apply spec_bind (vfill _ _ _ rfl)
  intro z hz
  apply spec_bind (vfill _ _ _ (Refine.RangeKeys.clone32 _))
  intro rows hrows
  apply spec_bind (formed_spec U x hx j i t.spare rows hj ei et
    (fun v hv => by rw [hrows] at hv; rw [List.eq_of_mem_replicate hv, hz]; intro y hy; rw [List.eq_of_mem_replicate hy]; decide)
    (by rw [hrows, es, rowsOf, List.map_replicate, hz, hlen, fq, List.map_replicate]; rfl))
  rintro ⟨rw, b, ops⟩ ⟨r1, r2, r3, r4⟩
  have lr : rw.val.length = g.s.slots := by simpa using congrArg List.length r2
  simp only [uncurry_apply_pair]
  apply spec_bind (spot_weights_spec U hf _ i)
  rintro ws ⟨w1, w2⟩
  apply spec_bind (at_slots_spec U.wide U.group hf rw ws r1 (fun r hr => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 (r2 ▸ hr)
    exact lt ▸ pieces_length (fun _ => (List.length_map _).trans List.length_range) _) (by omega) w1 w2)
  rintro a ⟨a1, a2, a3⟩
  rw [lr] at a2 a3
  apply spec_bind (vfill _ _ _ rfl)
  intro f0 hf0
  apply spec_bind (fits_spec U.group x hx j rw a f0 hj lr a1 a2 (by rw [hf0, vec_len_val]))
  rintro fits ⟨c1, c2⟩
  apply spec_bind (misfits_spec x.senders fits (fun p hp => by have := (rs.2 p hp).2; omega) c1)
  intro mf hmf
  have lm : mf.val.length ≤ x.senders.val.length := by
    rw [← nats_length, hmf, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have main (ps : Bool) (h : ps = true ↔ b = true ∧ 2 * g.s.f ≤ x.senders.val.length - mf.val.length) :
      examinedOf ⟨x.counted.deal, i, ps, ¬ b, ops, mf⟩ = (judgingOf x).examine O g j.val := by
    obtain ⟨e1, e2, e3, e4, p, e5, e6⟩ := examine_fields (O := O) (g := g) (judgingOf x) j.val
    simp only [ei, et, nats_length] at e1 e2 e3 e4 e6
    generalize Judging.examine O g _ _ = E at *
    have em : E.misfits = nats mf.val := by
      rw [hmf, e5, show (judgingOf x).senders = nats x.senders.val from rfl, nats_length]
      refine congrArg _ (List.filter_congr fun k hk => ?_)
      rw [Bool.eq_iff_iff, e6, Bool.not_eq_true', Bool.eq_false_iff, Ne, c2 k (List.mem_range.1 hk), not_iff_not]
      refine forall₂_congr fun r hr => iff_of_eq (congrArg (Meets g _ _ · k) (List.map_congr_left fun u hu => ?_))
      rw [a3 u (List.mem_range.1 hu) r hr, r2, range_map_get _ (List.mem_range.1 hu)]; rfl
    rw [← r3] at e2 e3
    rw [em, nats_length, show (judgingOf x).senders.length = _ from nats_length _, ← h, ← Bool.eq_iff_iff] at e2
    obtain ⟨_, _, _, _, _⟩ := E
    exact Examined.mk.injEq .. ▸ ⟨e1.symm, e2.symm, Bool.eq_iff_iff.2 (decide_eq_true_iff.trans e3.symm), r4.trans e4.symm, em.symm⟩
  split
  · step as ⟨d, hd⟩
    step as ⟨e, he⟩
    exact main _ (by rw [decide_eq_true_iff, and_iff_right ‹_›]; scalar_tac)
  · exact (spec_ok _).2 ⟨main _ ⟨nofun, fun c => absurd c.1 ‹_›⟩, rfl⟩

end Refine.Freshet.Prepare.Judges
