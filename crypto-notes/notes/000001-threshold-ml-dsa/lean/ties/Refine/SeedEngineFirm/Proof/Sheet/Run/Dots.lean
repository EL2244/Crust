import Refine.SeedEngineFirm.Proof.Sheet.Run.Bits
import Refine.SeedEngineFirm.Proof.Sheet.Run.Joins
import Refine.SeedEngineFirm.Proof.Sheet.Run.Stars
import Refine.SeedEngineFirm.Proof.Tally
/-! # Rows on bits, residues, dots and stars -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook IsStar)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Vectors (triples)
open Fit (slice_at)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}

/-- load adds the rows of a vector on bits or residues. -/
theorem load_spec (W : Words64) (h : Staged c p st lines last) (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i ∈ c.taken lines r) {a} (ha : IsLoad a (loads c.P r)[i]!)
    (hr : LaneRing (loads c.P r)[i]!.ring) {d lin} (hd : IsPoints (deg c.P) (loads c.P r)[i]!.ring (loads c.P r)[i]!.count d lin) {v}
    (hs : IsSheet s { p with book := w.book }) (hv : IsInner v w) (e : laneRows c (loads c.P r)[i]! lin w = some (.ok (), w')) (b : entries w'.book < 2 ^ 30) :
    firm.account.sheet.Sheet.load s (c.P, st) a d v ⦃ x s' v' => x = .Ok () ∧ IsSheet s' { p with book := w'.book } ∧ IsInner v' w' ⦄ := by
  have C := h.carries h1 h2 hi (.inl hr)
  have hp : c.P.terms = p.terms ∧ c.j = p.j := ⟨h.sheet.1, h.sheet.2.1⟩
  have fix : s.terms = c.P.terms ∧ s.j.val = c.j := ⟨hs.fixed.1.trans hp.1.symm, hs.fixed.2.1.trans hp.2.symm⟩
  generalize (loads c.P r)[i]! = l at ha hr hd e C
  have er : a.ring = l.ring := by rw [ha.2]
  have en : a.ask.count.val = l.count := by rw [ha.2]
  simp only [firm.account.sheet.Sheet.load, uncurry_apply_pair]
  step with carried_spec C ha as ⟨u, hu⟩
  step with all_linear_spec C hr u.deref (by simpa using hu) as ⟨o, ho⟩
  simp only [ho, branch_ok, bind_tc_ok, ringEq_eq, er, decide_eq_true_eq]
  rcases hr with k | k | k <;> simp only [laneRows, IsPoints, k, reduceCtorEq, if_true, if_false] at e hd ⊢
  · obtain rfl : { w with book.k := c.bitRows l lin.ks w.book.k } = w' := (Prod.ext_iff.1 (Option.some.inj e)).2
    obtain ⟨x, rfl, -, pl⟩ := hd.1.bit hd.2
    have f := fine (shelfK.ok hs.book.2.1)
    simp only [store.Data.words, bind_tc_ok]
    step with bits_spec W C ha fix k x.deref (by rw [deref_val]; exact pl) (shelfK.read hs.book.1) f (shelfK.fits b) as ⟨z, s', e1, hz⟩
    exact ⟨e1 ▸ shelfK.sheet hs hz (longer_fold (fun _ _ => longer_append ..) ..)
      (closed_fold (fun _ _ => longer_append ..) (fun _ _ k => closed_append k _) _ f (shelfK.closed hs.book.2.2.1)) b, hv⟩
  · obtain rfl : { w with book.f := rowsOn w.book.f (lin.qs.map inF) } = w' := (Prod.ext_iff.1 (Option.some.inj e)).2
    have len : lin.qs.length = l.count := (hd.1.has hd.2).2.2
    have room := (shelfF.count w.book (rowsOn w.book.f (lin.qs.map inF))).1
    rw [(size_rows ..).1, List.length_map, len, ← Nat.add_assoc, Nat.add_right_comm] at room
    step with add_spec W a.ask.count wholes_holds hs (hp.1 ▸ C.plan.laid.terms) (ring := .Residue) (d := d) (v := lin) (by rw [en, ← show c.P.terms = _ from hp.1]; exact hd)
      (en ▸ (Nat.add_right_cancel room).symm.trans_lt b) as ⟨o, s', r1, r2⟩
    exact ⟨r1, r2, hv⟩
  · obtain ⟨x, rfl, rfl, lx, red⟩ := hd.1.ten hd.2
    rw [shortRows_eq] at e
    obtain rfl := (Prod.ext_iff.1 (Option.some.inj e)).2
    simp only [Vec.ss] at b ⊢
    have room := entries_ended (lin := x.val.map resS) ((List.range l.count).filter fun i => Free c l (dotsIn c (l.places c.P)) i)
      (dotsOf c l (x.val.map resS) (dotsIn c (l.places c.P)) ([], w))
    have up := later_dots (c := c) (l := l) (lin := x.val.map resS) (dotsIn c (l.places c.P)) ([], w)
    have := cap_eq
    have := C.count
    step with fromElem_spec (core.option.Option.Insts.CoreCloneClone core.clone.CloneUsize) (some 0#usize) (by simp [core.option.Option.Insts.CoreCloneClone.clone, liftFun1]) a.ask.count as ⟨row, hrow⟩
    simp only [store.Data.residues, bind_tc_ok]
    step with dots_spec W C ha hp k x.deref (lin := x.val.map resS) (by rw [deref_val]; exact ⟨red, rfl⟩) (by simpa using lx) u.deref (by simpa using hu)
      (sh := ⟨row, alloc.vec.Vec.new _⟩) ⟨hs, hv, ⟨by simp [hrow, en], fun i hi => by simp [hrow, en, hi, Free]⟩, ⟨.nil, le_rfl⟩, nofun⟩ (by omega) as ⟨s1, v1, sh, M⟩
    have joins := fun y m => (M.joins y m).imp_right fun ⟨z, hz, yes, e1, e2⟩ => And.intro
      (show y.1 + y.2.1 ≤ l.count by
        obtain ⟨q, m, k'⟩ := List.mem_filterMap.1 hz
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 k'
        simpa [e1, e2, k] using (C.places q m).2.2.2) fun i (hi : i < y.2.1) => e1 ▸ shared_free C hz yes (e2 ▸ hi)
    generalize dotsOf c l (x.val.map resS) (dotsIn c (l.places c.P)) ([], w) = y at M b room up joins ⊢
    have f := fine (shelfP.ok M.sheet.book.2.1)
    have few := (shelfP.count y.2.book y.2.book.p).2
    have first : s.book.p.lin.len.val = y.2.book.p.lin.length := by rw [up.2.2.2.1]; simpa using (Prove.IsRows.lengths (shelfP.read hs.book.1)).1
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with end_rows_spec W s1.book.p (shelfP.read M.sheet.book.1) f x.deref (lin := x.val.map resS) (by rw [deref_val]; exact ⟨red, rfl⟩) sh.row.slice
      (by rw [List.length_map, lx]; exact M.row) (by simp only [List.length_map] at few ⊢; omega) as ⟨r1, row1, e1, e2, e3⟩
    rw [List.length_map, lx] at e1 e2 e3
    generalize hf : (List.range l.count).filter (fun i => decide (Free c l (dotsIn c (l.places c.P)) i)) = free at b room e1 e3 ⊢
    have mem (i) : i ∈ free ↔ i < l.count ∧ Free c l (dotsIn c (l.places c.P)) i := by simp [← hf]
    have all : y.2.book.shorts ≤ entries y.2.book ∧ y.2.book.spent.length ≤ entries y.2.book := by unfold entries; omega
    step with spend_all_spec W s1.book.spent M.sheet.book.1.shorts.2 ⟨⟨row1⟩, sh.later⟩ s.book.p.lin.len (free := free) M.later.1 e2
      (fun i hi => by simpa only [mem, hi, true_and, first, vec_mk_val] using e3 i hi) (fun z m => ⟨(joins z m).2.1, by have := (joins z m).1; omega⟩)
      (by rw [first, List.length_append]; dsimp only; omega) as ⟨sp, hsp⟩
    rw [first] at hsp
    have S := shelfP.sheet M.sheet e1 (longer_rows ..) (closed_rows f (shelfP.closed M.sheet.book.2.2.1) _)
      (Nat.lt_of_le_of_lt (by simp only [entries, ended, Book.sizes, List.length_append]; omega) b)
    refine ⟨⟨S.fixed, ⟨S.book.1.rows, S.book.1.parts, S.book.1.shorts.1, hsp⟩, ⟨S.book.2.1.rows, ⟨S.book.2.1.parts.1, S.book.2.1.parts.2.1, fun z hz =>
      (List.mem_append.1 hz).elim (S.book.2.1.parts.2.2 z) fun m => ?_⟩, b.trans (by rw [cap_eq]; norm_num)⟩, S.book.2.2⟩, M.inner⟩
    obtain ⟨j, mj, hz⟩ := List.mem_flatMap.1 m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    have hi := List.mem_range.1 hi
    obtain ⟨j1, j2, j3⟩ := joins j mj
    have now := (mem _).2 ⟨by omega, j3 i hi⟩
    have := List.idxOf_lt_length_of_mem now
    exact ⟨by simp only [ended, if_pos now, (size_rows ..).2, List.length_map]; omega, by simp only [ended]; omega⟩
/-- These rows neither refuse nor touch the other vectors. -/
theorem laneRows_ok (c : Scene) (l : Load) (lin : Vec) (w : Making) : ∃ w', laneRows c l lin w = some (.ok (), w') ∧ w'.rest = w.rest ∧ w'.ends = w.ends ∧
    entries w.book ≤ entries w'.book := by
  unfold laneRows
  generalize l.ring = ring
  split
  · exact ⟨_, rfl, rfl, rfl, shelfK.grows (longer_fold (fun _ _ => longer_append ..) ..)⟩
  · exact ⟨_, rfl, rfl, rfl, shelfF.grows (longer_rows ..)⟩
  · have up := later_dots (c := c) (l := l) (lin := lin.ss) (dotsIn c (l.places c.P)) ([], w)
    exact ⟨_, shortRows_eq .., up.2.1, up.2.2.1, by rw [entries_ended]; exact up.1.trans (by omega)⟩
/-- The star of a bundle keeps the rules on stars. -/
theorem star_ok {l : Load} (h : Carries c st l) {n} (hr : l.ring = .Z n) (lin) : ((c.star l lin).lefts.length < cap → (c.star l lin).Ok) ∧
    (c.star l lin).lefts.length ≤ ((c.star l lin).lefts.map (·.2.2.length)).sum := by
  have each (y) (hy : y ∈ starsIn c (l.places c.P)) : ∃ k, 0 < k ∧ (node c.P y.2.2.val).count.val = 256 * k ∧ (ptsOf c y.2.2).length = 256 * k ∧
      (node c.P y.2.1.val).count.val = k * (step c.P y.1.1).count.val ∧ (ptsOf c y.2.1).length = k * (step c.P y.1.1).count.val ∧
      y.1.2.2 + (step c.P y.1.1).count.val ≤ deg c.P * l.count := by
    obtain ⟨q, m, e⟩ := List.mem_filterMap.1 hy
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e
    obtain ⟨f, ef, e⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨k1, k2, -, k4⟩ := h.places q m
    obtain ⟨k, s1, ⟨-, -, s3⟩ | ⟨s2, -⟩⟩ := ((h.plan.laid.toFramed.steps _ k1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f ef).1.1 z e
    swap
    · simp [k2, hr] at s2
    have n17 := ((h.plan.ruled k1).2.wide n (k2.trans hr)).2.1
    have len (w : Wire) {a} (hw : IsWire c.P w.val (step c.P q.1).ring a) (m' : w.val ∈ starWires f) : (ptsOf c w).length = a := by
      obtain ⟨_, _, -, e2, -⟩ := (hr ▸ k2 ▸ hw.2.1 ▸ hw.2.2 ▸ h.store.point hw.1).z (h.there q m _ (by simp [ef, reads, m']))
      simp [ptsOf, e2, Vec.ls, pointsZ]
    have := (h.plan.laid.toFramed.nodes _ s1.1).2.1
    exact ⟨k, by have := s1.2.2; omega, s1.2.2, len _ s1 (by simp [starWires, e]), s3.2.2, len _ s3 (by simp [starWires, e]), by simpa [hr] using k4⟩
  have lefts (a) (ha : a ∈ (c.star l lin).lefts) : a.1 + 256 ≤ deg c.P * l.count ∧ a.2.1 < (c.star l lin).rights.length ∧
      a.2.2.length = ((c.star l lin).rights.getD a.2.1 []).length ∧ 0 < a.2.2.length := by
    obtain ⟨y, hy, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k, k0, k1, k2, k3, k4, k5⟩ := each y hy
    have m : y.2.2 ∈ rightsIn c (l.places c.P) := List.mem_eraseDups.2 (List.mem_map_of_mem hy)
    have lt := List.idxOf_lt_length_of_mem m
    rw [List.mem_range, k1, k3, mul_comm 256 k, Nat.mul_div_mul_left _ _ k0] at hi
    have := Nat.mul_div_le (step c.P y.1.1).count.val 256
    have : (i + 1) * (256 * k) ≤ k * (step c.P y.1.1).count.val := by nlinarith
    have len : ((((ptsOf c y.2.1).drop (i * (256 * k))).take (256 * k)).map ((c.factor l y.1.2.1).l 17 * ·)).length = 256 * k := by
      rw [Nat.succ_mul] at this
      rw [List.length_map, List.length_take, List.length_drop, k4]; omega
    have pos : 0 < 256 * k := by omega
    rw [star_eq, ← k1] at *
    exact ⟨by omega, by rwa [List.length_map], len.trans (by
      show _ = (((rightsIn c _).map _).getD ((rightsIn c _).idxOf _) []).length
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf, k2]), pos.trans_eq len.symm⟩
  refine ⟨fun b => ⟨(degree_of h.plan.laid.terms).1, by simpa [star_eq] using h.count.1, b, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    obtain ⟨k, k0, -, k2, -⟩ := each y hy
    exact k2 ▸ ⟨by omega, Nat.dvd_mul_right ..⟩
  · exact ⟨by simpa [star_eq] using (lefts a ha).1, (lefts a ha).2.1, (lefts a ha).2.2.1⟩
  · simpa using List.card_nsmul_le_sum ((c.star l lin).lefts.map (·.2.2.length)) 1 (List.forall_mem_map.2 fun a ha => (lefts a ha).2.2.2)
/-- star adds the rows of a bundle modulo 2^17. -/
theorem star_spec (W : Words64) (h : Staged c p st lines last) (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i ∈ c.taken lines r) {a} (ha : IsLoad a (loads c.P r)[i]!)
    {n} (hr : (loads c.P r)[i]!.ring = .Z n) {d v} (hd : IsPoints (deg c.P) (.Z n) (loads c.P r)[i]!.count d v) {y : Book} (hs : IsSheet s { p with book := y })
    (b : entries { y with stars := y.stars ++ [c.star (loads c.P r)[i]! (v.ls 17)] } < 2 ^ 30) : firm.account.sheet.Sheet.star s (c.P, st) a d ⦃ x s' =>
      x = .Ok () ∧ IsSheet s' { p with book := { y with stars := y.stars ++ [c.star (loads c.P r)[i]! (v.ls 17)] } } ⦄ := by
  have C := h.carries h1 h2 hi (.inr ⟨n, hr⟩)
  have fix : s.terms = c.P.terms ∧ s.j.val = c.j := ⟨hs.fixed.1.trans h.sheet.1.symm, hs.fixed.2.1.trans h.sheet.2.1.symm⟩
  have n17 : n.val = 17 := by
    obtain ⟨-, q, m, -⟩ : c.Taken lines r i := of_decide_eq_true (List.mem_filter.1 hi).2
    exact ((C.plan.ruled (C.places q m).1).2.wide n ((C.places q m).2.1.trans hr)).2.1
  generalize (loads c.P r)[i]! = l at ha hr hd b C
  obtain rfl : n = 17#usize := UScalar.eq_of_val_eq n17
  obtain ⟨x, rfl, lx, rfl⟩ := hd
  erw [show (Vec.two 17 (pointsZ (deg c.P) 17 (deg c.P) l.count x.val)).ls 17 = pointsZ (deg c.P) 17 (deg c.P) l.count x.val from map_readAt_self _] at b ⊢
  have ok := star_ok C hr (pointsZ (deg c.P) 17 (deg c.P) l.count x.val)
  have few : ((c.star l (pointsZ (deg c.P) 17 (deg c.P) l.count x.val)).lefts.map (·.2.2.length)).sum < 2 ^ 30 ∧ y.stars.length < 2 ^ 30 := by
    simp only [entries, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.length_append] at b; omega
  have few' := ok.2.trans_lt few.1
  obtain ⟨t, ht⟩ := C.wide _ hr
  have := cap_eq
  have := umax W
  have small := C.count
  unfold firm.account.sheet.Sheet.star
  step with small_spec s.terms (fix.1 ▸ C.plan.laid.terms) as ⟨e, he⟩
  rw [fix.1] at he
  have ec : carryOf a.carry = .packed t := by rw [← ht, ha.2]
  cases c1 : a.carry <;> rw [c1] at ec <;> cases ec
  rename_i u
  have hu : triples u.val = l.places c.P := by rw [Load.places, ht]; rfl
  have er : a.ring = .Z 17#usize := by rw [← hr, ha.2]
  have en : a.ask.count.val = l.count := by rw [ha.2]
  have := Nat.mul_le_mul he.1.bounds.2.1 small.2.1.le
  have hm := he.2.1
  simp only [store.Data.wide, bind_tc_ok, er, ne_of_eq program.Ring.Insts.CoreCmpPartialEqRing (ringEq_eq _ _), decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  step with toVec_spec core.clone.CloneU64 (fun _ => rfl) x.deref as ⟨z, hz⟩
  step with Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [hm, en]; omega) as ⟨k, hk⟩
  rw [if_neg (by simp [UScalar.eq_equiv, hz, lx, hk, hm, en, deg])]
  simp only [Sheet.stars, Sheet.stars_loop, uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (o : check.prove.Star × alloc.vec.Vec Wire) => Starred c l (pointsZ (deg c.P) 17 (deg c.P) l.count x.val)
    (rightsIn c (l.places c.P)) o.1 o.2.val ((l.places c.P).take k)) (fun o => o.1 = .Ok () ∧ IsStar o.2 (c.star l (pointsZ (deg c.P) 17 (deg c.P) l.count x.val)))
    _ _ _ (by simp) ⟨he, by simpa [hz] using spots_of lx, .nil, rfl, .nil⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, ws⟩ hk nx S
    have hk : k.val < u.val.length := by simpa using hk
    have split := List.take_append_drop (k.val + 1) (l.places c.P)
    rw [spot_next hu hk] at split ⊢
    simp only [Sheet.stars_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at u.deref k (by simpa using hk), deref_val]
    step with star_at_spec W C fix hr a.ask.slots (by rw [ha.2]) _ (spot_mem hu hk) o ws S ((List.length_take_le' ..).trans_lt small.2.2)
      (by conv_rhs => rw [← split, rightsIn, starsIn, List.filterMap_append, List.map_append, List.eraseDups_append]
          exact List.prefix_append ..)
      (by rw [star_eq, ← split, starsIn, List.filterMap_append, List.flatMap_append, List.length_append, split] at few'
          exact (Nat.le_add_right ..).trans_lt (few'.trans (by norm_num))) as ⟨q, ws', o', e1, S'⟩
    simp only [e1, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, S'⟩
  · rintro it it' ⟨o, ws⟩ nx S
    rw [List.take_of_length_le (by simp [← hu])] at S
    simp only [Sheet.stars_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, S.small, points_of S.lin, S.lefts, S.rights.2⟩
  · rintro ⟨_, o⟩ ⟨rfl, S⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    obtain ⟨f, B, O, Cl, M⟩ := hs
    step with alloc.vec.Vec.push_spec s.book.stars o (by rw [B.parts.1.length_eq]; simp only; omega) as ⟨G, hG⟩
    exact ⟨f, ⟨B.rows, ⟨hG ▸ List.rel_append B.parts.1 (.cons S .nil), B.parts.2⟩, B.shorts⟩, ⟨O.rows, ⟨fun z hz => (List.mem_append.1 hz).elim (O.parts.1 z)
      fun m => List.mem_singleton.1 m ▸ ok.1 (by omega), O.parts.2⟩, b.trans (by rw [cap_eq]; norm_num)⟩, Cl,
      fun z hz => (List.mem_append.1 hz).elim (M z) fun m => by rw [List.mem_singleton.1 m, ← h.sheet.1]; rfl⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
