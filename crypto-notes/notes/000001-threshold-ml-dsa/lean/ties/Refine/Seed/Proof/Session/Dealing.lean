import Refine.Seed.Proof.Session.Frame

/-! # deal.rs: receive, reopen and deal -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

variable [varve.Ext] {H : Calls} (hH : CallsAre H)
include hH

omit [varve.Ext] hH in
theorem capsule_val : wire.CAPSULE.val = 1568 := by unfold wire.CAPSULE; rfl

theorem receive_is (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (dk part : Slice U8) {s : deal.Sharing} {ys : List (List F)} {w : Wide}
    (h : Single fr s) (hd : dealer.val ∈ nats fr.members.val) (hj : j.val < 256) (hr : Are sums.val ys)
    (hrl : ys.length + skip s = s.degree.val + 1) (hy : ∀ y ∈ ys, 36 ≤ y.length) (hk : nats dk.val = H.kemExpanded w) :
    fr.receive dealer j digests sums dk part ⦃ r => SharesAre r (if part.val.length < 1568 then none else
      pointsL H (dig fr.run) dealer.val j.val s (nodesL (nats fr.members.val) ((nats fr.members.val).idxOf dealer.val)
        s.degree.val) (digests.val.map dig) ys (H.decaps (H.kemExpanded w) ((nats part.val).take 1568))
        ((nats part.val).drop 1568)) ⦄ := by
  have := capsule_val
  unfold deal.Frame.receive
  dsimp only
  split
  · rw [if_pos (by scalar_tac)]; exact ret rfl
  · rw [if_neg (by scalar_tac)]
    step as ⟨c, e1, e2⟩
    (try dsimp only); refine spec_bind (CallsAre.decaps_is hH w dk c hk (by omega)) ?_; rintro o ho
    obtain ⟨κ, rfl, eκ⟩ := Option.map_eq_some_iff.1 ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨rest, e3, e4⟩
    have := points_is hH fr dealer j digests sums κ.val rest h hd hj hr hrl hy
    rwa [eκ, hk, e1, e3, nats_slice, nats_drop, ‹wire.CAPSULE.val = 1568›] at this

theorem reopen_is (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (m : Std.Array U8 32#usize) (rest : Slice U8) {s : deal.Sharing} {ys : List (List F)}
    (h : Single fr s) (hd : dealer.val ∈ nats fr.members.val) (hj : j.val ∈ nats fr.members.val) (hr : Are sums.val ys)
    (hrl : ys.length + skip s = s.degree.val + 1) (hy : ∀ y ∈ ys, 36 ≤ y.length) (hL : Laws H)
    (hl : fr.keys.val.length = fr.members.val.length) (hv : ∀ k ∈ fr.keys.val, H.kemValid (octets k))
    (j1 : 1 ≤ j.val) (j2 : j.val ≤ digests.val.length) (hb : 1568 + rest.val.length ≤ Usize.max) :
    fr.reopen dealer j digests sums m rest ⦃ r =>
      let c := H.encaps ((fr.keys.val.map octets).getD ((nats fr.members.val).idxOf j.val) []) (key m)
      SharesAre r (if H.part (c.1 ++ nats rest.val) = (digests.val.map dig).getD (j.val - 1) 0 then
        pointsL H (dig fr.run) dealer.val j.val s (nodesL (nats fr.members.val) ((nats fr.members.val).idxOf dealer.val)
          s.degree.val) (digests.val.map dig) ys c.2 (nats rest.val) else none) ⦄ := by
  have j256 : j.val < 256 := by obtain ⟨y, hy, e⟩ := List.mem_map.1 hj; exact e ▸ h.small y hy
  unfold deal.Frame.reopen log.part_digest
  (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
  rw [deref_eq, slice_val] at ho
  cases o with
  | none => have := place_none ho; simp [hj] at this
  | some a =>
    obtain ⟨-, ea, la⟩ := place_some ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    have vk := hv k (hk ▸ List.getElem_mem _)
    (try dsimp only); refine spec_bind (encaps_is hH k.slice m vk) ?_; rintro o1 ⟨c, z, rfl, e⟩
    rw [← ea, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← hk, show H.encaps (octets k) (key m) = _ from e.symm]
    have lc : c.val.length = 1568 := by
      have := hL.2.1 _ (key m) vk
      rwa [show H.encaps (octets k) (key m) = _ from e.symm, octets, Rust.nats_length] at this
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    (try dsimp only); refine spec_bind ((CallsAre.log_is hH).1 _) ?_; rintro d hd'
    have := castSize j
    step as ⟨i, hi⟩
    step as ⟨d1, hd1⟩
    rw [array_ne]
    have e1 : (digests.val.map dig).getD (j.val - 1) 0 = dig d1 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, hd1]; congr 2; omega
    rw [slice_val, hp, nats_append] at hd'
    rw [e1, show H.part (octets c ++ nats rest.val) = dig d from hd'.symm]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    by_cases c : d = d1
    · rw [if_neg (by simp [c]), if_pos (by rw [c])]
      exact points_is hH fr dealer j digests sums z.val rest h hd j256 hr hrl hy
    · rw [if_pos (by simp [c]), if_neg fun h => c (dig_inj h)]; exact ret rfl

theorem deal_is (fr : deal.Frame) (me : U16) (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec U16)))
    (seed : source.Source) {s : deal.Sharing} {c0 : zeroize.Zeroizing (alloc.vec.Vec U16)} {lc : List F} (h : Single fr s)
    (hz : s.zero = false) (hme : me.val ∈ nats fr.members.val) (hn : fr.n.val ≤ 128) (hnd : (nats fr.members.val).Nodup)
    (hm : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ fr.n.val) (hL : Laws H)
    (hl : fr.keys.val.length = fr.members.val.length) (hv : ∀ k ∈ fr.keys.val, H.kemValid (octets k))
    (ho : seed.owner.val < 256) (hc : constants.val = [c0]) (hc0 : Is c0.val.val lc) (hcl : lc.length = s.len.val) :
    fr.deal me constants seed ⦃ r => ∃ d, r = some d ∧
      let g := capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed)
      let keys := (List.range' 1 fr.n.val).map fun j => (g j).2
      let xs := nodesL (nats fr.members.val) ((nats fr.members.val).idxOf me.val) s.degree.val
      let ys := rowsL H (dig fr.run) 0 me.val xs keys s lc (sourceOf seed)
      let parts := (List.range' 1 fr.n.val).map fun j =>
        (g j).1 ++ if j ∈ nats fr.members.val then extra H (dig fr.run) 0 me.val xs keys s ys j else []
      (∀ y ∈ ys, y.length = s.len.val + 36) ∧ d.parts.val.map octets = parts ∧
      octets d.body = packF (ys.flatMap (sumAt (H.weigh (dig fr.run) 0 me.val (parts.map H.part) (s.len.val + 35)) · s.len.val)) ∧
      d.own.val.map (words ·.val) = [residues ((carried s (xs.map Nat.cast) ys (s.len.val + 36) me.val).take s.len.val)] ⦄ := by
  have big := usize_big
  have ⟨hs, h1, h2, h3, h4⟩ := h
  have m256 : me.val < 256 := by obtain ⟨y, hy, e⟩ := List.mem_map.1 hme; exact e ▸ h4 y hy
  unfold deal.Frame.deal
  (try dsimp only); refine spec_bind (place_spec _ me) ?_; rintro o hp
  rw [deref_eq, slice_val] at hp
  cases o with
  | none => have := place_none hp; simp [hme] at this
  | some a =>
  obtain ⟨-, ea, la⟩ := place_some hp
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (capsules_is hH fr me seed ho hn hl hv) ?_; rintro o1 ⟨c, z, rfl, e1, e2⟩
  rw [← ea]
  have gl : ∀ j, (capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed) j).1.length ≤ 1568 := by
    intro j
    unfold capsuleL
    split
    · rename_i c
      have lt : (nats fr.members.val).idxOf j < fr.keys.val.length := by
        have := List.idxOf_lt_length_of_mem c.2; rwa [Rust.nats_length, ← hl] at this
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
      exact (hL.2.1 _ _ (hv _ (List.getElem_mem _))).le
    · simp
  generalize capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed) = g at *
  rw [← e2]
  have lc' : c.val.length = fr.n.val := by simpa using congrArg List.length e1
  have lz : z.val.length = fr.n.val := by simpa using congrArg List.length e2
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  generalize hxs : nodesL (nats fr.members.val) a.val s.degree.val = xs
  generalize hys : rowsL H (dig fr.run) 0 me.val xs (z.val.map fun y => key y.val) s lc (sourceOf seed) = ys
  generalize hps : ((List.range' 1 fr.n.val).map fun j => (g j).1 ++ if j ∈ nats fr.members.val then
    extra H (dig fr.run) 0 me.val xs (z.val.map fun y => key y.val) s ys j else []) = ps
  unfold deal.Frame.deal_loop0
  let T := alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16)) ×
    alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))
  let P (x : T) : Prop := x.1.val.map octets = ps ∧ (∃ w, x.2.1.val = [w] ∧ Are w.val ys) ∧
    (∀ y ∈ ys, y.length = s.len.val + 36) ∧ ys.length = s.degree.val + 1 ∧
    x.2.2.val.map (words ·.val) = [residues ((carried s (xs.map Nat.cast) ys (s.len.val + 36) me.val).take s.len.val)]
  refine spec_bind (index_loop _ (fun k (x : T) => if k = 0 then x.1 = c ∧ x.2.1.val = [] ∧ x.2.2.val = [] else P x) P _ _ _
    (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨p, ar, ow⟩ hk e I
    have k0 : k.val = 0 := by simp [hs] at hk; omega
    rw [if_pos k0] at I
    obtain ⟨a1, a2, a3⟩ := I
    dsimp only at a1 a2 a3
    subst a1
    have hs0 : fr.sharings.val[k.val]? = some s := by simp [hs, k0]
    unfold deal.Frame.deal_loop0.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (sharing_at hs0) ?_; rintro s0 rfl
    (try dsimp only); refine spec_bind (nodes_is fr.members.slice a s0.degree la h3 h1 h4) ?_; rintro at' ⟨x1, x2, x3, x4⟩
    rw [slice_val, hxs] at x1
    have : k.val < constants.val.length := by simp [hc, k0]
    step as ⟨c1, hc1⟩
    have : c1 = c0 := by simp [hc1, hc]
    subst this
    (try dsimp only); refine spec_bind (rows_is hH fr k me at'.slice z.slice c1.val.slice seed hs0 (by omega) m256 (fun j hj => by
      have := hm j (x4 j hj); have := h4 j (x4 j hj); simp only [slice_val]; omega) (by omega) hc0 (fun _ => hcl) ho
      (by simp; omega) (by simp; omega)) ?_; rintro rows ⟨r1, r2⟩
    rw [k0, slice_val, slice_val, x1, hys] at r1 r2
    have ly : ys.length = s0.degree.val + 1 := by
      rw [← hys, rowsL, hz, ← x1]; simp; omega
    (try dsimp only); refine spec_bind (hand_out_is hH fr k me at'.slice rows.slice z.slice p.slice hs0 (by omega) m256 x2 (by simp; omega) r1
      (by simp [skip, hz]; omega) r2 hnd (fun j hj => by
        have := hm j hj; have := h4 j hj; simp only [slice_val]; omega) (by omega) fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have := List.getElem_of_eq e1 (i := i) (by simpa using hi)
        simp only [List.getElem_map] at this
        have := gl _ |>.trans' (congrArg List.length this).le
        simp only [octets, Rust.nats_length, slice_val] at this ⊢
        unfold packedLen; omega) ?_; rintro ⟨own, p1⟩ ⟨o1, o2⟩
    simp only [k0, slice_val, x1, e1] at o1 o2
    step as ⟨ow1, e5⟩
    step as ⟨ar1, e6⟩
    refine ⟨_, rfl, ?_⟩
    rw [if_neg (by omega)]
    refine ⟨?_, ⟨rows, by rw [e6, a2]; rfl, r1⟩, r2, ly, by rw [e5, a3]; exact congrArg (fun x => [x]) o1⟩
    rw [← hps]
    refine o2.trans (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp [Nat.add_comm 1 i]
  · rintro it it' ⟨p, ar, ow⟩ e I
    rw [if_neg (by simp [hs])] at I
    unfold deal.Frame.deal_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, I⟩
  rintro ⟨p, ar, ow⟩ ⟨b1, ⟨w, b2, b3⟩, b4, b5, b6⟩
  dsimp only at b1 b2 b6
  (try dsimp only); refine spec_bind (digests_of_spec hH p.slice) ?_; rintro ds hds
  rw [slice_val, b1] at hds
  unfold deal.Frame.deal_loop1
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16)) × alloc.vec.Vec U16) =>
    if k = 0 then x.1 = ar ∧ x.2.val = [] else
      Is x.2.val (ys.flatMap (sumAt (H.weigh (dig fr.run) 0 me.val (ps.map H.part) (s.len.val + 35)) · s.len.val)))
    (fun x => Is x.val (ys.flatMap (sumAt (H.weigh (dig fr.run) 0 me.val (ps.map H.part) (s.len.val + 35)) · s.len.val))) _ _ _
    (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨ar', sm⟩ hk e I
    have k0 : k.val = 0 := by simp [hs] at hk; omega
    rw [if_pos k0] at I
    obtain ⟨a1, a2⟩ := I
    dsimp only at a1 a2
    subst a1
    unfold deal.Frame.deal_loop1.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (sharing_at (by simp [hs, k0] : fr.sharings.val[k.val]? = some s)) ?_; rintro s0 rfl
    (try dsimp only); refine spec_bind (weigh_is hH fr.run k me ds.slice s0.len (by omega) m256 (by omega)) ?_; rintro gw ⟨g1, g2⟩
    rw [k0, slice_val, hds] at g1 g2
    have : k.val < ar'.val.length := by simp [b2, k0]
    step as ⟨w1, hw1⟩
    have : w1 = w := by simp [hw1, b2]
    subst this
    (try dsimp only); refine spec_bind (sums_at_is gw.slice w1.slice s0.len sm g1 b3 (a2 ▸ Is.nil) g2.ge (fun y hy => (b4 y hy).ge) (by simp; omega)) ?_; rintro sm1 h5
    step as ⟨w2, back, e7, e8⟩
    (try dsimp only); refine spec_bind (wipe_ok _) ?_; rintro s5 -
    exact ret ⟨_, rfl, by rw [if_neg (by omega)]; exact h5⟩
  · rintro it it' ⟨ar', sm⟩ e I
    rw [if_neg (by simp [hs])] at I
    unfold deal.Frame.deal_loop1.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, I⟩
  rintro sm hsm
  (try dsimp only); refine spec_bind (packed_is sm.slice hsm (by
    rw [List.length_flatMap]; simp only [sumAt_length, List.map_const', List.sum_replicate, smul_eq_mul, b5]
    unfold packedLen; omega)) ?_; rintro body hb
  exact ret ⟨_, rfl, b4, b1, hb, b6⟩

end Refine.Seed.Session.Proof
