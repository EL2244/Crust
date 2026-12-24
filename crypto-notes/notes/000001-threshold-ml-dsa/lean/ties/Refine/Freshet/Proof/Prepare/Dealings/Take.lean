import Refine.Freshet.Proof.Prepare.Dealings.Keys
/-! # Round 4: take and check -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem check_spec [X : Ext] (U : At X O grp g) (x : party.Dealt) (hx : DealtGood g x) :
    x.check ⦃ y r => (checkedOf y, bytes r.val) = (dealtOf x).check ∧ CheckedGood g y ⦄ := by
  have hs := U.group.setting.ok
  have s2 := hs.2
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨g1, g2, g3, -, -, g6, g7, g8⟩, red⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, y1, y2, -⟩ := g1.2.sizes hs
  have bd : ∀ j : ℕ, (x.complaints.val[j]!).val.length ≤ 2 ^ 30 := fun j => by
    by_cases c : j < (dealtOf x).complaints.length
    · have := g8 _ (get_mem c)
      rw [show (dealtOf x).complaints[j]! = _ from owned_get .., bytes_length] at this
      unfold packedLen at this; omega
    · rw [getElem!_neg _ _ (by simpa [dealtOf, owned] using c)]; exact Nat.zero_le _
  simp only [dealtOf, owned, List.length_map, RangeKeys.arrays_length, bytes_length] at g3 g6 g7
  have room : x.reply_len ⦃ _ => True ⦄ := by
    unfold party.Dealt.reply_len party.Dealt.reply_len_loop
    refine index_loop _ (fun k (n : Usize) => n.val ≤ 128 + 2 ^ 31 * k) _ 0#usize x.verdicts.len _ (by simp) (by simp; omega) ?_ ?_
    · rintro i it it' n hi e h
      have hi' : i.val < g.s.n := by rw [← g6]; simpa using hi
      have := bd i.val
      unfold party.Dealt.reply_len_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.verdicts (i := i) rfl (by omega), vget x.complaints (i := i) rfl (by omega)]
      split
      · apply spec_bind (RangeKeys.uadd 64#usize _ (by rw [vec_len_val]; simp only [UScalar.ofNatCore_val_eq]; omega)); intro a ha
        rw [vec_len_val] at ha
        simp only [UScalar.ofNatCore_val_eq] at ha
        apply spec_bind (RangeKeys.uadd n a (by omega)); intro b hb
        exact (spec_ok _).2 ⟨_, rfl, by omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
    · rintro it it' n e h
      unfold party.Dealt.reply_len_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  unfold party.Dealt.check party.Dealt.check_loop
  apply spec_bind room; intro n _
  apply spec_bind (extend_spec _ _ (by rw [with_capacity_val, deref_val, List.length_nil]; omega)); intro v hv
  rw [with_capacity_val, deref_val, List.nil_append] at hv
  simp only [bind_tc_ok, ct.open_slice]
  let I (k : ℕ) (r : alloc.vec.Vec U8) : Prop := bytes r.val = bytes x.verdicts.val ++ (List.range k).flatMap (fun i =>
    if (dealtOf x).verdicts[i]! = (2 : Fin 256) then (dealtOf x).seeds[i]! ++ (dealtOf x).complaints[i]! else []) ∧
    r.val.length ≤ 128 + 2 ^ 31 * k
  apply spec_bind (index_loop _ I (I x.verdicts.val.length) 0#usize x.verdicts.len _ (by simp) ⟨by simp [hv], by simp [hv]; omega⟩ ?_ ?_)
  · rintro r ⟨h, -⟩
    exact (spec_ok _).2 ⟨by rw [h]; simp [Dealt.check, dealtOf, checkedOf], g1, g2, red⟩
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < g.s.n := by rw [← g6]; simpa using hi
    have ev : (dealtOf x).verdicts[i.val]! = 2 ↔ x.verdicts.val[i.val]! = party.COMPLAINT := by
      rw [← byte_injective.eq_iff, ← bytes_get]; unfold party.COMPLAINT; rfl
    have := bd i.val
    unfold party.Dealt.check_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, zref, vget x.verdicts (i := i) rfl (by omega),
      vget x.seeds.val (i := i) rfl (by omega), vget x.complaints (i := i) rfl (by omega), I]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← h1]
    split
    · apply spec_bind (aext 64 r _ (by omega))
      rintro r1 ⟨b1, l1⟩
      apply spec_bind (dext r1 _ (by omega))
      rintro r2 ⟨b2, l2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [if_pos (ev.2 ‹_›), b2, b1, ← arrays_at _ (by omega), ← owned_get, List.append_assoc]
      rfl
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => ‹¬ _› (ev.1 c), List.append_nil], by omega⟩
  · rintro it it' r e h
    unfold party.Dealt.check_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem vput {T : Type} [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[k]!, v.set i) := by
  subst hi
  refine RangeKeys.eq_ok ?_
  step as ⟨x, hx, hb⟩
  exact Prod.ext (by rw [hx, getElem!_pos v.val i.val h]) hb

/-- Points that passed, put at the place of their dealer. -/
theorem held_put {h : Held} {s : Session} (ok : h.Ok g s) {k : ℕ} (hk : k < g.s.n) {a b : Vals} {c d e f : Bytes}
    (ha : a.length = s.shape.low g) (hb : b.length = s.shape.high g) (hc : c.length = 64 * s.shape.keyLots) :
    Held.Ok g { h with
      low := h.low.set k a, high := h.high.set k b, digests := h.digests.set k c, headers := h.headers.set k d
      sieves := h.sieves.set k e
      links := { h.links with back := h.links.back.set k f, heard := h.links.heard.set k true } } s := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨k1, k2, k3, k4⟩, h7, h8⟩ := ok
  refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], ⟨k1, k2, by simp [k3], by simp [k4]⟩, h7, fun i => ?_⟩
  dsimp only
  rw [set_get! _ _ _ (by omega), set_get! _ _ _ (by omega), set_get! _ _ _ (by omega)]
  split
  · exact fun _ => ⟨ha, hb, hc⟩
  · exact h8 i
theorem allRed_set {l : List (alloc.vec.Vec U32)} (h : AllRed l) (k : ℕ) {v : alloc.vec.Vec U32} (hv : Red v.val) :
    AllRed (l.set k v) := fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun c => c ▸ hv

theorem spec_ite {α : Type} {c : Prop} {_ : Decidable c} {a b : Result α} {p : α → Prop} (h1 : c → spec a p) (h2 : ¬ c → spec b p) :
    spec (if c then a else b) p := by
  split
  exacts [h1 ‹_›, h2 ‹_›]
theorem len_ne (s : Slice U8) (a : Usize) : (s.len != a) = true ↔ (bytes s.val).length ≠ a.val := by
  rw [bytes_length]; scalar_tac

/-- The tests that come before a parcel is read. -/
def Takes (O : Oracles) (g : Group) (x : Dealt) (i : ℕ) (front pc : Bytes) : Prop :=
  x.verdicts[i - 1]! = 1 ∧ front.length = x.session.shape.frontLen g ∧ pc.length = x.session.shape.parcelLen g i x.session.me ∧
    Named O front x.session.me (cut x.keys (64 * (i - 1)) 64) pc ∧ Sealed O g x.session.sid i x.lives[i - 1]! front
section
variable {x : Dealt} {i : ℕ} {front pc : Bytes} (h : x.session.on g = .ok ())
include h
theorem take_out (hi : i ∉ g.s.parties) : x.take O g i front pc = .error .Malformed := by
  unfold Dealt.take; dsimp only; rw [h]; exact if_pos hi
theorem take_stay (hi : i ∈ g.s.parties) (c : ¬ Takes O g x i front pc) :
    x.take O g i front pc = .ok (x.verdicts[i - 1]!.val, x) := by
  unfold Dealt.take; dsimp only; rw [h]; exact (if_neg (not_not.2 hi)).trans (if_pos c)
theorem take_bad (hi : i ∈ g.s.parties) (c : Takes O g x i front pc) {e : Spec.Abort}
    (hr : receive O g x.session.shape x.session.sid i x.session.me (front.take g.headerLen) pc x.seeds[i - 1]! = .error e) :
    x.take O g i front pc = .ok (2, { x with verdicts := x.verdicts.set (i - 1) 2, complaints := x.complaints.set (i - 1) pc }) := by
  unfold Dealt.take; dsimp only; rw [h, hr]; exact (if_neg (not_not.2 hi)).trans (if_neg (not_not.2 c))
theorem take_good (hi : i ∈ g.s.parties) (c : Takes O g x i front pc) {r : Received}
    (hr : receive O g x.session.shape x.session.sid i x.session.me (front.take g.headerLen) pc x.seeds[i - 1]! = .ok r) :
    x.take O g i front pc = .ok (0, { x with
      verdicts := x.verdicts.set (i - 1) 0
      held := { x.held with
        low := x.held.low.set (i - 1) r.low, high := x.held.high.set (i - 1) r.high
        digests := x.held.digests.set (i - 1) (front.drop (g.headerLen + 7219))
        headers := x.held.headers.set (i - 1) (headerDig O x.session.sid i (front.take g.headerLen))
        sieves := x.held.sieves.set (i - 1) r.sieve
        links := { x.held.links with
          back := x.held.links.back.set (i - 1) r.link, heard := x.held.links.heard.set (i - 1) true } } }) := by
  unfold Dealt.take; dsimp only; rw [h, hr]; exact (if_neg (not_not.2 hi)).trans (if_neg (not_not.2 c))
end

/-- Each list of the state has a place k. -/
structure Places (x : party.Dealt) (k : ℕ) : Prop where
  (seeds : k < x.seeds.val.val.length) (lives : k < x.lives.val.length) (verdicts : k < x.verdicts.val.length)
  (complaints : k < x.complaints.val.length) (low : k < x.held.low.val.val.length) (high : k < x.held.high.val.val.length)
  (digests : k < x.held.digests.val.length) (headers : k < x.held.headers.val.length)
  (sieves : k < x.held.sieves.val.val.length) (back : k < x.held.links.back.val.length)
  (heard : k < x.held.links.heard.val.length)
theorem places {x : party.Dealt} (h : DealtGood g x) {k : ℕ} (hk : k < g.s.n) : Places x k := by
  obtain ⟨⟨-, ⟨p1, p2, p3, p4, p5, ⟨-, -, p6, p7⟩, -⟩, g3, -, g5, g6, g7, -⟩, -⟩ := h
  simp only [dealtOf, heldOf, linksOf, owned, rowsOf, List.length_map, RangeKeys.arrays_length, bytes_length]
    at g3 g5 g6 g7 p1 p2 p3 p4 p5 p6 p7
  exact ⟨g3 ▸ hk, g5 ▸ hk, g6 ▸ hk, g7 ▸ hk, p1 ▸ hk, p2 ▸ hk, p3 ▸ hk, p4 ▸ hk, p5 ▸ hk, p6 ▸ hk, p7 ▸ hk⟩
theorem is_missing (x : party.Dealt) (k : ℕ) : (dealtOf x).verdicts[k]! = 1 ↔ ¬ (x.verdicts.val[k]! != party.MISSING) = true := by
  rw [show (dealtOf x).verdicts[k]! = _ from bytes_get .., byte_one, bne_iff_ne, not_not]; unfold party.MISSING; rfl

theorem take_spec [X : Ext] (U : On X O grp g) (x : party.Dealt) (i : Usize) (front pc : Slice U8)
    (hx : Own g x.session.group (DealtGood g x)) : x.take grp i front pc ⦃ r y =>
      Steps (·.val) dealtOf (DealtGood g) x r y ((dealtOf x).take O g i.val (bytes front.val) (bytes pc.val)) ⦄ := by
  have hs := U.group.setting.ok
  have s2 := hs.2
  have hn := U.group.setting.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  unfold party.Dealt.take
  apply spec_bind (session_on U.group U.fit x.session)
  rintro (u | e) hr
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ⟨?_, rfl⟩
    unfold Dealt.take; dsimp only
    rw [show Session.on g (dealtOf x).session = _ from hr]; rfl
  have on : (dealtOf x).session.on g = .ok () := hr.1
  have good := hx hr.2
  simp only [branch_ok, bind_tc_ok]
  refine spec_ite (fun c => (spec_ok _).2 ⟨take_out on (by rw [mem_parties, c]; simp), rfl⟩) fun i1 => ?_
  refine spec_ite (fun c => (spec_ok _).2 ⟨take_out on (by rw [mem_parties]; scalar_tac), rfl⟩) fun i2 => ?_
  replace i1 : 1 ≤ i.val := by scalar_tac
  replace i2 : i.val ≤ g.s.n := by scalar_tac
  have hi := mem_parties.2 ⟨i1, i2⟩
  obtain ⟨⟨⟨hm, hf⟩, held, -, g4, -, -, -, g8⟩, r1, r2, r3⟩ := id good
  simp only [dealtOf, sessionOf, bytes_length] at hm hf g4
  have z := places good (show i.val - 1 < g.s.n by omega)
  obtain ⟨-, -, -, -, -, -, -, y0, -, -, -, -, -, y1, y2, -⟩ := hf.sizes hs
  obtain ⟨-, -, z1, -⟩ := Group.sizes hs
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  have stay (c : ¬ Takes O g (dealtOf x) i.val (bytes front.val) (bytes pc.val)) :
      (ok (.Ok x.verdicts.val[i.val - 1]!, x) : Result _) ⦃ r y => Steps (fun a : U8 => a.val) dealtOf (DealtGood g) x r y
        ((dealtOf x).take O g i.val (bytes front.val) (bytes pc.val)) ⦄ :=
    (spec_ok _).2 ⟨(take_stay on hi c).trans (by rw [show (dealtOf x).verdicts[i.val - 1]! = _ from bytes_get .., byte_val]), good⟩
  simp only [ej, bind_tc_ok, lift, zref, zmut, uncurry_apply_pair, vget _ hj z.verdicts, vget _ hj z.lives, vget _ hj z.seeds,
    vput _ hj z.verdicts, vput _ hj z.complaints, vput _ hj z.sieves, vput _ hj z.back, vput _ hj z.heard, vput _ hj z.low,
    vput _ hj z.high, vput _ hj z.digests, vput _ hj z.headers]
  refine spec_ite (fun d => stay fun c => (is_missing x _).1 c.1 d) fun c1 => ?_
  apply spec_bind (front_len_spec U.wide U.group hf)
  intro a ha
  refine spec_ite (fun d => stay fun c => (len_ne _ _).1 d (c.2.1.trans ha.symm)) fun c2 => ?_
  rw [len_ne, not_not, ha] at c2
  apply spec_bind (parcel_len_spec U.wide U.group hf i _ hi hm)
  intro b hb
  refine spec_ite (fun d => stay fun c => (len_ne _ _).1 d (c.2.2.1.trans hb.symm)) fun c3 => ?_
  rw [len_ne, not_not, hb] at c3
  have n1 : 1568 ≤ pc.val.length ∧ pc.val.length ≤
      1568 + packedLen ((shapeOf x.session.shape).low g + (shapeOf x.session.shape).high g) := by
    rw [← bytes_length, c3]; unfold Shape.parcelLen; split <;> omega
  have n2 : pc.val.length < 2 ^ 30 := by have := n1.2; unfold packedLen at this; omega
  have n3 : 128 + 64 * g.s.n ≤ g.headerLen := by unfold Group.headerLen Group.scoresAt Group.rootsAt; omega
  have n4 := c2
  rw [bytes_length, Shape.frontLen] at n4
  apply spec_bind (RangeKeys.umul _ _ (show 64 * _ ≤ _ by omega))
  rintro i8 (hi8 : _ = 64 * _)
  apply spec_bind (RangeKeys.umul _ _ (show 64 * _ ≤ _ by omega))
  rintro i9 (hi9 : _ = 64 * _)
  apply spec_bind (vrange x.keys i8 i9 64 (by omega) (by omega))
  rintro s ⟨e1, l1⟩
  apply spec_bind (named_spec U.runs U.wide front _ s pc m1 (by omega) (by unfold Short; omega) (by unfold Short; omega))
  intro b1 hb1
  rw [e1, bytes_cut, hi8, hj] at hb1
  refine spec_ite (fun c4 => ?_) fun d => stay fun c => d (hb1.2 c.2.2.2.1)
  apply spec_bind (sealed_spec U.at _ i _ front (by omega))
  intro b2 hb2
  rw [to_slice_val, ← arrays_at _ z.lives] at hb2
  refine spec_ite (fun c5 => ?_) fun d => stay fun c => d (hb2.2 c.2.2.2.2)
  have takes : Takes O g (dealtOf x) i.val (bytes front.val) (bytes pc.val) := ⟨(is_missing x _).2 c1, c2, c3, hb1.1 c4, hb2.1 c5⟩
  apply spec_bind (header_len_spec U.group)
  intro hl ehl
  apply spec_bind (sto front hl (by omega))
  rintro hd ⟨e2, l2⟩
  apply spec_bind (receive_spec U.at hf _ i _ hd pc _ hi hm (by omega) n1.1)
  rw [e2, bytes_take, ehl, ← arrays_at _ z.seeds]
  have last (c : U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) (x.verdicts.set j c) j = ok c := by
    rw [vget _ hj (by simpa using z.verdicts)]; simp [hj, z.verdicts]
  rintro (⟨p, lk, sv⟩ | e) hr
  swap
  · obtain ⟨v, ev, hv⟩ := spec_imp_exists (to_vec_spec pc)
    simp only [ev, bind_tc_ok, uncurry_apply_pair, last]
    refine (spec_ok _).2 ⟨(take_bad on hi takes hr).trans ?_, ⟨⟨hm, hf⟩, held, good.1.2.2.1, good.1.2.2.2.1, good.1.2.2.2.2.1,
      by simpa [dealtOf] using good.1.2.2.2.2.2.1, by simpa [dealtOf, owned] using good.1.2.2.2.2.2.2.1, fun c hc => ?_⟩, r1, r2, r3⟩
    · simp only [dealtOf, alloc.vec.Vec.set_val_eq, owned, bytes, List.map_set, hj, hv]
      unfold party.COMPLAINT; rfl
    · simp only [dealtOf, alloc.vec.Vec.set_val_eq, owned, List.map_set] at hc
      refine (List.mem_or_eq_of_mem_set hc).elim (g8 c) fun e => ?_
      rw [e, bytes_length, hv]; exact n1.2
  obtain ⟨hr, q1, q2, q3, q4⟩ := hr
  dsimp only at hr q1 q2 q3 q4
  simp only [bind_assoc_eq, bind_tc_ok, uncurry_apply_pair, last]
  apply spec_bind (key_lots_spec U.wide U.group hf)
  intro kl hkl
  apply spec_bind (RangeKeys.umul _ _ (show 64 * _ ≤ _ by omega))
  rintro i20 (h20 : _ = 64 * _)
  have lf : front.len.val = front.val.length := by simp
  step as ⟨i21, h21⟩
  have e21 : i21.val = g.headerLen + 7219 := by omega
  apply spec_bind (sfrom front i21 (by omega))
  rintro s2 ⟨e3, l3⟩
  apply spec_bind (to_vec_spec s2)
  intro v hv
  apply spec_bind (label_header_spec U.runs U.wide _ _ hd (by unfold Short; omega))
  intro dg hdg
  rw [small_cast8 i (by omega), e2, bytes_take, ehl] at hdg
  refine (spec_ok _).2 ⟨(take_good on hi takes hr).trans ?_, ⟨⟨hm, hf⟩, ?_, good.1.2.2.1, good.1.2.2.2.1, good.1.2.2.2.2.1,
    by simpa [dealtOf] using good.1.2.2.2.2.2.1, good.1.2.2.2.2.2.2⟩, ?_, ?_, r3⟩
  · simp only [dealtOf, heldOf, linksOf, alloc.vec.Vec.set_val_eq, owned, rowsOf, arrays, List.map_set, hj, hdg, hv, e3,
      bytes_drop, e21, show ∀ (l : List U8) k c, bytes (l.set k c) = (bytes l).set k (byte c) from fun _ _ _ => List.map_set]
    unfold party.GOOD; rfl
  · simp only [dealtOf, heldOf, linksOf, alloc.vec.Vec.set_val_eq, owned, rowsOf, arrays, List.map_set, hj]
    exact held_put held (by omega) ((RangeKeys.fq_length _).trans q3) ((RangeKeys.fq_length _).trans q4)
      (by rw [bytes_length, hv, l3, e21, n4]; exact Nat.add_sub_cancel_left ..)
  · simp only [alloc.vec.Vec.set_val_eq]; exact allRed_set r1 _ q1
  · simp only [alloc.vec.Vec.set_val_eq]; exact allRed_set r2 _ q2

end Refine.Freshet.Prepare.Dealings
