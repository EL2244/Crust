import Refine.FrazilRobust.Proof.List.Keepers
import Refine.FrazilRobust.Proof.List.Ranges
import Refine.SeedEngine.Proof.Roots.Base
import Refine.SeedEngine.Proof.Wire.Put
/-! # The point of the response, bodies and Release -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.list (Seeds Pass)
open Refine.Frazil.Proof.Lists (Spot spot kSpots pSpots flat_split flat_length kSpots_length pSpots_length nats_take_succ kitAt_lt seedAt_spec
  keeperKeyAt_spec keeperBlindAt_spec bit_spec slice_mid own_pair isSix_at elK_at)
open Refine.Frazil.Proof.Lists (tail_mut set_ne! set_self! nats_at!)

theorem isQ_val {r : U32} {y : Fq} (h : IsQ r y) : r.val = y.val := by rw [← h.2, res, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]
theorem must_some {α β : Type} (e : Abort) (a : α) (f : α → Try β) : must e (some a) >>= f = f a := rfl
theorem under_ceil {L s t : ℕ} (hL : 0 < L) (hs : s ≤ 1280) : t < (1280 - s + L - 1) / L ↔ L * t + s < 1280 := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL, Nat.add_mul, Nat.mul_comm t L]; omega

variable [X : Ext]
theorem add_lane_spec (v places : Slice U32) (L s : Usize) (weight : U32) {w : Fq} {f : ℕ → Fq} (hL : s.val < L.val ∧ L.val ≤ 9)
    (hv : v.val.length = (1280 + L.val - 1) / L.val) (hf : ∀ t < v.val.length, IsQ v.val[t]! (f t)) (hp : Sized 1280 q places.val) (hw : IsQ weight w) :
    list.add_lane v places (L, s) weight ⦃ r => r.val.length = v.val.length ∧
      ∀ t < v.val.length, IsQ r.val[t]! (f t + if L.val * t + s.val < 1280 then w * ((nats places.val)[L.val * t + s.val]! : ℕ) else 0) ⦄ := by
  have := @usize_big; have lp := hp.1
  unfold list.add_lane list.add_lane_loop
  simp only [uncurry_apply_pair]
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun a ha => spec_bind (core.num.Usize.div_ceil_spec a L (by omega)) fun n hn => ?_
  have lt (t : ℕ) : t < n.val ↔ L.val * t + s.val < 1280 := by rw [hn, ha.1]; simpa [lp] using under_ceil (by omega) (by omega)
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = v.val.length ∧ ∀ t < v.val.length,
    IsQ r.val[t]! (f t + if t < k then w * ((nats places.val)[L.val * t + s.val]! : ℕ) else 0)) _ _ _ _ (by simp) ⟨rfl, by simpa using hf⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have b := (lt _).1 hk
    have hk' : k.val < v.val.length := by rw [hv]; exact (under_ceil (s := 0) (by omega) (by omega)).2 (by omega)
    have old := h2 _ hk'
    rw [if_neg (lt_irrefl _), add_zero, getElem!_pos r.val _ (h1 ▸ hk')] at old
    simp only [list.add_lane_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq r k (h1 ▸ hk')]
    refine spec_bind (Usize.mul_spec (by omega)) fun i1 e1 => spec_bind (Usize.add_spec (by omega)) fun i2 e2 => ?_
    have l2 : i2.val < places.val.length := by omega
    rw [slice_index_eq places i2 l2, bind_tc_ok]
    refine spec_bind (SeedEngine.Proof.Roots.mulq hw ⟨hp.2 _ (List.getElem_mem l2), rfl⟩) fun m hm =>
      spec_bind (SeedEngine.Proof.Roots.addq old hm) fun u hu => spec_bind (Slice.update_spec r k u (by simpa [h1] using hk')) fun r' er =>
      (spec_ok _).2 ⟨_, rfl, by simp [er, h1], fun t ht => ?_⟩
    rw [er, Slice.set_val_eq]
    by_cases c : t = k.val
    · rw [c, set_self! _ _ (h1 ▸ hk'), if_pos (by omega), ← e1, ← e2, nats_at _ l2]; exact hu
    · rw [set_ne! _ _ (Ne.symm c)]
      simpa only [show t < k.val + 1 ↔ t < k.val by omega] using h2 t ht
  · rintro it it' r e ⟨h1, h2⟩
    simp only [list.add_lane_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by simpa only [lt] using h2⟩

theorem put_response_spec (W : Words64) (p : Profile) (hp : Sizes p) (me : Usize) (hm : me.val < 32) (places : Slice U32) (out : alloc.vec.Vec U8)
    (hz : Sized 1280 q places.val) (ho : out.val.length < 2 ^ 51) :
    list.put_response p me places out ⦃ r => bytes r.val = bytes out.val ++ pack 23 (Opened.bundled p me.val (nats places.val)) ⦄ := by
  have := hp.lanes; have := hp.f; have := hp.bundles
  unfold list.put_response list.put_response_loop
  refine spec_bind (Frazil.Proof.bundles_served hp.served) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Frazil.Proof.lanes_served hp.served) fun L hL => ?_
  let I (k : ℕ) (z : zeroize.Zeroizing (alloc.vec.Vec U32)) : Prop := z.val.val.length = bundles p ∧ ∀ t < bundles p, IsQ z.val.val[t]!
    (∑ s ∈ Finset.range k with lanes p * t + s < 1280, laneWeight p s me.val * (((nats places.val)[lanes p * t + s]! : ℕ) : Fq))
  refine spec_bind (index_loop _ I (I (lanes p)) _ _ _ (by simp) ⟨by simp [hv.1, hn], fun t ht => ?_⟩ ?_ ?_) fun z ⟨z1, z2⟩ => ?_
  · simp [hv.1, hn, ht, IsQ, res, q]
  · rintro s it it' z hs e ⟨h1, h2⟩
    simp only [list.put_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      alloc.vec.Vec.deref_mut, lift]
    refine spec_bind (Frazil.Proof.lanes_served hp.served) fun L' hL' =>
      spec_bind (Frazil.Proof.lane_weight_on p s me hp.served (hL ▸ hs) hm) fun w hw =>
      spec_bind (add_lane_spec z.val.slice places L' s w (by omega) (by rw [hL']; exact h1) (fun t ht => h2 t (h1 ▸ ht)) hz hw) fun r ⟨r1, r2⟩ =>
      (spec_ok _).2 ⟨_, rfl, r1.trans h1, fun t ht => ?_⟩
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    simpa only [hL', vec_mk_val] using r2 t (h1 ▸ ht)
  · rintro it it' z e q
    simp only [list.put_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hL ▸ q⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_mono (SeedEngine.Proof.put_values_spec W out _ 23#usize (by omega) (by simp; omega) (by simp) fun x hx => ?_) fun r hr => ?_
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (deref_val z.val ▸ hx)
    have := (z2 t (z1 ▸ ht)).1
    rw [getElem!_pos z.val.val t ht] at this
    exact this.trans (by decide)
  · rw [hr, deref_val]
    congr 2
    refine List.ext_getElem (by simp [Opened.bundled, residues, z1]) fun t a _ => ?_
    have a : t < z.val.val.length := by simpa using a
    have := isQ_val (z2 t (z1 ▸ a))
    rw [getElem!_pos z.val.val t a] at this
    simpa only [nats, Opened.bundled, residues, List.getElem_map, List.getElem_range] using this

theorem seal_spec (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (body : list.Body) (d : Digest) (keys : Slice U8) (out : alloc.vec.Vec U8)
    {reject accept : Bytes} (hk : bytes keys.val = reject ++ accept) (hr : reject.length = 32) (ht : body.terms.val.length = h.share.group.profile.t.val)
    (hz : Sized 1280 q body.places.val.val) (hb : l.bodies.val.length ≤ 16) (ho : out.val.length < 2 ^ 50) :
    list.List.seal l h body (d, keys) out ⦃ l' r => l' = { l with chain := l'.chain, bodies := l'.bodies } ∧ l'.bodies.val = l.bodies.val ++ [body] ∧
      bytes l'.chain.val = chainRejected (bytes l.chain.val) reject ∧ r.val.length ≤ out.val.length + 2500 ∧
      bytes r.val = bytes out.val ++ wrapped (bytes d.val) l.bodies.val.length (bytes l.chain.val) ((elsK body.terms.val).flatMap kBytes ++
        locked (bytes d.val) l.bodies.val.length h.keys.me.val accept (pack 23 (Opened.bundled h.share.group.profile h.keys.me.val (nats body.places.val.val)))) ⦄ := by
  have := hh.sizes.t; have := hh.sizes.f; have := hh.sizes.bundles; have := umax W
  have lk : 32 ≤ keys.val.length := by have := congrArg List.length hk; simp at this; omega
  unfold list.List.seal
  simp only [uncurry_apply_pair, group_eq, me_eq, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (put_k_spec W _ out (by simp; omega) ho) fun o1 e1 => ?_
  have l1 := grown e1
  rw [flatK_length, deref_val, elsK, List.length_map, ht] at l1
  refine spec_bind (put_response_spec W _ hh.sizes _ hh.terms.2.2.2.1 _ o1 (by simpa using hz) (by omega)) fun o2 e2 => ?_
  have l2 := grown e2
  simp only [Large.pack_length', Opened.bundled, residues, List.length_map, List.length_range] at l2
  step as ⟨s2, f2, _⟩
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i3 e3 => spec_bind (Usize.add_spec (by simp at e3 ⊢; omega)) fun i4 e4 => ?_
  have e4 : i4.val = o1.val.length := by simp at e3 e4; omega
  refine spec_bind (tail_mut o2 i4 (by omega)) fun ⟨t1, back1⟩ ⟨f1, g1⟩ => spec_bind (Frazil.Proof.lock_spec d _ _ s2 t1) fun u1 ⟨k1, m1⟩ => ?_
  have b1 := g1 u1 (by rw [m1, f1, List.length_drop])
  have b2 : bytes (back1 u1).val = bytes out.val ++ ((elsK body.terms.val).flatMap kBytes ++ bytes u1.val) := by
    rw [b1, bytes_append, bytes_take, e2, List.take_left' (by simp [e4]), e1, List.append_assoc, deref_val]
  have l3 : (back1 u1).val.length = o2.val.length := by rw [b1, List.length_append, List.length_take, m1, f1, List.length_drop]; omega
  refine spec_bind (tail_mut (back1 u1) out.len (by simp; omega)) fun ⟨t2, back2⟩ ⟨f3, g2⟩ =>
    spec_bind (Frazil.Proof.wrap_spec d _ l.chain t2) fun u2 ⟨k2, m2⟩ => ?_
  have b3 := g2 u2 (by rw [m2, f3, List.length_drop])
  step as ⟨s7, f7, _⟩
  refine spec_bind (Frazil.Proof.rejected_spec l.chain s7) fun chain ec => spec_bind (push_at W _ _ (by omega)) fun v ev =>
    (spec_ok _).2 ⟨rfl, ev, ?_, ?_, ?_⟩
  · rw [ec, f7, List.slice, List.drop_zero, bytes_take, hk, List.take_left' (by simpa using hr)]
  · rw [b3, List.length_append, List.length_take, m2, f3, List.length_drop]; simp; omega
  · rw [b3, bytes_append, bytes_take, b2, List.take_left' (by simp), k2, f3, bytes_drop, b2, List.drop_left' (by simp), k1, f1, bytes_drop, e2,
      List.drop_left' (by simp [e4]), f2, bytes_drop, hk, List.drop_left' (by simpa using hr)]
    simp

theorem response_spec (W : Words64) {h : Holder} (hh : FitHolder h) (r : moulin_core.pick.Pick) {x : Chosen} (hr : IsPick r x)
    (hx : MoulinTables.Fit x.pick.c) (μ : alloc.vec.Vec U32) (hm : Sized 1280 q μ.val) :
    draw.response h.share.lanes.deref r.c.to_slice μ.deref ⦃ z => Sized 1280 q z.val.val ∧ nats z.val.val =
      asList (placeOf (lanes h.share.group.profile) (keyLane h.share) (asVec (nats μ.val)) (asChal (taken r).c)) ⦄ := by
  have v := hh.holds.share.vectors.lane
  have s := hh.sizes
  refine spec_mono (responds_holds W _ _ _ (by simp [v.1, s.stored]) (by rw [deref_val]; exact v.2) (by simpa using hm) (by simp) fun c hc => ?_) fun z hz => ?_
  · rw [Array.val_to_slice, show ints r.c.val = _ from hr.2.2.2.1] at hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact hx.2.1 i
  · simp only [deref_val, v.1, s.stored, ← s.lanes, Array.val_to_slice] at hz
    have b := hz ▸ asList_bounded _
    exact ⟨⟨(nats_length _).symm.trans b.1, fun y hy => b.2 _ (List.mem_map_of_mem hy)⟩, hz⟩

theorem body_spec {aes} (W : Words64) {h : Holder} (hh : FitHolder h) (st : stock.Stock) (l : list.List) (seeds : Seeds) {first} (z : Array seed_engine.k.K 8#usize)
    (d : Digest) (out : alloc.vec.Vec U8) {x} (hm : FitShelf h.share.group st.val) (m : Mid h.share.group h.keys.me.val l)
    (lt : l.bodies.val.length < l.picks.val.length) (ln : l.bodies.val.length < l.story.numbers.val.length) (ho : out.val.length < 2 ^ 49)
    (hz : ArePowers (deg h.share.group.profile) z) (hd : bytes d.val = (tale l.story).d)
    (hx : IsSeeds h.share.group.profile h.keys.me.val l.story.signers.val first seeds (keptAt aes h.keys (tale l.story) l.bodies.val.length))
    (held : Held st.val (raw l) 1) (e : (raw l).body aes h st.val = some x) : list.List.body l h st seeds (z, d) out ⦃ r l' out' => r = .Ok () ∧ ∃ y, x = .ok y ∧
      raw l' = y.1 ∧ bytes out'.val = bytes out.val ++ y.2 ∧ l' = { l with chain := l'.chain, bodies := l'.bodies } ∧
      l'.bodies.val.length = l.bodies.val.length + 1 ∧ out'.val.length ≤ out.val.length + 2532 ⦄ := by
  have := m.picks.1; have := m.seats; have := umax W; have := hh.sizes.t; have := hh.sizes.f
  have lt' : l.bodies.val.length < l.positions.val.length := by omega
  have ls : l.bodies.val.length < l.story.positions.val.length := by omega
  have ls' : l.bodies.val.length < (tale l.story).seats.length := by simpa [tale] using ls
  have lb : (raw l).bodies.length = l.bodies.val.length := by simp [raw]
  obtain ⟨ha, hk⟩ := held (raw l).positions[l.bodies.val.length]! (by
    rw [lb, List.drop_eq_getElem_cons (by simpa [raw, Desk.pairs] using lt'), getElem!_pos _ _ (by simpa [raw, Desk.pairs] using lt')]
    exact List.mem_cons_self)
  rw [Opened.body, lb] at e
  rw [position_at l lt'] at e ha hk
  obtain ⟨⟨ready, batch⟩, ea⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨⟨⟨kit, mark⟩, batch'⟩, ek⟩ := Option.isSome_iff_exists.1 hk
  have fk := kit_fit hm ek
  obtain ⟨src, es, fs, small⟩ := kit_at m.stocked ls'
  have seat := seat_kit l.story ls
  obtain ⟨at', index, e0⟩ : ∃ u v, l.story.positions.val[l.bodies.val.length].kit = (u, v) := ⟨_, _, rfl⟩
  obtain ⟨an, kn, e1⟩ : ∃ u v, l.positions.val[l.bodies.val.length] = (u, v) := ⟨_, _, rfl⟩
  rw [e0] at seat
  rw [seat] at es small
  obtain ⟨la, es'⟩ := List.getElem?_eq_some_iff.1 (show l.story.sources.val[at'.val]? = some src from es)
  simp only [e1] at ea ek e
  rw [ea, ek, must_some, must_some] at e
  obtain ⟨y, ey, e⟩ := drawn_bind e
  cases pure_some.1 e
  unfold list.List.body
  simp only [uncurry_apply_pair, group_eq, me_eq, bind_tc_ok, index_eq l.positions l.bodies.len (by simpa using lt'), alloc.vec.Vec.len_val,
    alloc.vec.Vec.length, e1, attempt_eq, kit_eq, ea, ek, index_eq l.story.positions l.bodies.len (by simpa using ls), e0,
    index_eq l.story.numbers l.bodies.len (by simpa using ln), index_eq _ at' la, es', index_eq l.picks l.bodies.len (by simpa using lt)]
  refine spec_bind (Frazil.Proof.first_cell_served _ hh.sizes.served (m.told _ (List.getElem_mem ln))) fun j ⟨ej, lj⟩ => ?_
  have lj' : j.val < kit.bits.val.length := by rw [fk.2.1.1, ← hh.sizes.cells]; exact lj
  obtain ⟨_, -, sm⟩ := spec_imp_exists (Frazil.Proof.small_served hh.sizes.served)
  rw [index_eq _ j lj', bind_tc_ok]
  refine spec_bind ((forms_holds W).2.2 _ z _ sm.1 hz (fk.2.1.2 _ (List.getElem_mem lj'))) fun b eb => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, uncurry_apply_pair, frazil.key.Share.points, lift, alloc.vec.Vec.deref_mut]
  obtain ⟨c, hc, fc⟩ := m.picks.2 _ (List.getElem_mem lt)
  refine spec_bind (slot_spec W hh.holds.share.group.row fs index small) fun slot ⟨s1, s2⟩ => spec_bind (weight_spec h hh l slot m.signers.2.1 s2) fun w ew =>
    spec_bind (response_spec W hh _ hc fc _ (attempt_fit hm ea).data.1) fun places ⟨p1, p2⟩ =>
    spec_bind (seeds_terms_spec seeds _ b w hh.sizes m.signers hx) fun terms et =>
    spec_bind (pad_spec W hh l m.signers story.BODY l.bodies.len terms.slice (by simp [story.BODY, OverP])) fun t ⟨t1, t2⟩ => ?_
  have lu : t.val.length = h.share.group.profile.t.val := t1.trans (by simpa [elsK, m.signers.1] using congrArg List.length et)
  have seed (a n) : (raw l).tale.seed aes h.keys l.bodies.val.length a n = (keptAt aes h.keys (tale l.story) l.bodies.val.length).σ.pointK
      (seedAt (keptAt aes h.keys (tale l.story) l.bodies.val.length).index a + 2 * n) (keptAt aes h.keys (tale l.story) l.bodies.val.length).slot (2 ^ a) :=
    onSource_kept m.stocked ls' aes h.keys (·.pointK _ _ _)
  have cell : (raw l).tale.cell h.share.group.profile l.bodies.val.length = j.val := by rw [ej, Tale.cell, ← nats_at _ ln]; rfl
  have place : (raw l).tale.slot l.bodies.val.length = slot.val := by
    rw [s1]; show (tale l.story).slot _ = _; rw [Tale.slot, seat, es]; rfl
  simp only [seed, cell, place, nats_at _ lj', ← eb, ← ew] at ey
  erw [← et] at ey
  simp only [story.BODY, UScalar.ofNatCore_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at t2
  obtain rfl : y = ⟨elsK t.val, []⟩ := Option.some.inj (ey.symm.trans t2)
  obtain ⟨x0, x1, ex⟩ := List.length_eq_two.1 (show seeds.own.val.length = 2 by simp)
  have own := hx.own
  simp only [ex, elsK, List.map_cons, List.map_nil, List.cons.injEq, and_true] at own
  have w0 : onSource aes h.keys (raw l).tale.sources (raw l).tale.seats[l.bodies.val.length]!.kit.1 (fun σ => Source.ownK σ
      (seedAt (raw l).tale.seats[l.bodies.val.length]!.kit.2 h.keys.me.val + 2 * 0) (2 ^ h.keys.me.val)) = elK x0 :=
    (onSource_kept m.stocked ls' aes h.keys _).trans own.1.symm
  have w1 : onSource aes h.keys (raw l).tale.sources (raw l).tale.seats[l.bodies.val.length]!.kit.1 (fun σ => Source.ownK σ
      (seedAt (raw l).tale.seats[l.bodies.val.length]!.kit.2 h.keys.me.val + 2 * 1) (2 ^ h.keys.me.val)) = elK x1 :=
    (onSource_kept m.stocked ls' aes h.keys _).trans own.2.symm
  clear e ey et t2 hx seed
  simp only [array_at (n := 2#usize) seeds.own 0#usize (by simp), array_at (n := 2#usize) seeds.own 1#usize (by simp), bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.encodeK_spec _ _ (by simp; omega)) fun v2 g2 => spec_bind (SeedEngine.Proof.plusK_spec _ _) fun k7 f7 => ?_
  have := grown g2
  refine spec_bind (SeedEngine.Proof.encodeK_spec _ _ (by simp at this; omega)) fun v4 g4 => ?_
  have keys : bytes v4.val = kBytes (elK x0) ++ kBytes (elK x0 + elK x1) := by rw [g4, g2, f7]; simp [ex]
  have l4 : v4.val.length = 64 := by simpa using congrArg List.length keys
  refine spec_bind (vec_head v4 _ (by simp [l4])) fun s6 r1 => ?_
  have b1 : bytes s6.val = kBytes (elK x0) := by rw [r1, bytes_take, keys]; simp
  refine spec_bind ((tags_holds W d d _ _ 0#usize 0#usize _).1 s6) fun a1 q1 => spec_bind (extend_spec _ _ (by simp; omega)) fun o1 u1 =>
    spec_bind (vec_tail v4 _ (by simp [l4])) fun s8 r2 => ?_
  have b2 : bytes s8.val = kBytes (elK x0 + elK x1) := by rw [r2, bytes_drop, keys]; simp
  refine spec_bind ((tags_holds W d d _ _ 0#usize 0#usize _).1 s8) fun a2 q3 => spec_bind (extend_spec _ _ (by simp [u1]; omega)) fun o2 u2 => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (vec_tail v4 _ (by simp [l4])) fun s11 r3 => spec_bind (copy_into _ s11 (by simp [r3, l4])) fun s12 r4 => ?_
  have acc : bytes ((Array.repeat 32#usize 0#u8).from_slice s12).val = kBytes (elK x0 + elK x1) := by rw [r4, r3, ← r2, b2]
  refine spec_bind (seal_spec W hh l _ d _ o2 (reject := kBytes (elK x0)) (accept := kBytes (elK x0 + elK x1)) (by rw [deref_val]; exact keys) (by simp) lu p1 (by omega) (by simp [u1, u2]; omega))
    fun ⟨l', r⟩ ⟨a1, a2, a3, a4, a5⟩ => (spec_ok _).2 ⟨rfl, _, rfl, ?_, ?_, a1, by simp [a2], by simp [u1, u2] at a4; omega⟩
  · rw [a1]
    simp only [w0, w1]
    simp only [raw, a2, a3, List.map_append, List.map_singleton, sealedOf, acc, p2]
    simp [lt]
  · rw [a5, u2, u1, bytes_append, bytes_append, Array.val_to_slice, Array.val_to_slice, q1, q3, b1, b2, hd]
    simp only [w0, w1, p2]
    simp [raw, lt, Both.bytes]

end Refine.FrazilRobust.Proof.Lists
