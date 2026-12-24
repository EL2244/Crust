import Refine.Seed.Proof.Session.CountCode
import Refine.Seed.Proof.Session.Sharing

/-! # deal.rs on a frame of two sharings -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)

/-- A frame with two sharings among at most 128 members. -/
structure Double (fr : deal.Frame) (s0 s1 : deal.Sharing) : Prop where
  two : fr.sharings.val = [s0, s1]
  deg0 : s0.degree.val ≤ 128
  deg1 : s1.degree.val ≤ 128
  len0 : s0.len.val ≤ 2 ^ 31
  len1 : s1.len.val ≤ 2 ^ 31
  few : fr.members.val.length ≤ 128
  small : ∀ j ∈ fr.members.val, j.val < 256
  big : 2 ^ 63 ≤ Usize.max

theorem pointL_le {H : Calls} {run kind dealer j s xs digests sums κ rest a}
    (h : pointL H run kind dealer j s xs digests sums κ rest = some a) : a.2 ≤ rest.length := by
  unfold pointL at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h hz
  all_goals obtain rfl := Option.some.inj h
  · obtain rfl := Option.some.inj hz; simp
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hz; dsimp only; omega

/-- The points of member j in both sharings, if they pass and use all of rest. -/
def points2 (H : Calls) (run : Dig) (dealer j : ℕ) (s0 s1 : deal.Sharing) (x0 x1 : List ℕ) (digests : List Dig)
    (y0 y1 : List (List F)) (κ : Key) (rest : List ℕ) : Option (List (List F)) :=
  (pointL H run 0 dealer j s0 x0 digests y0 κ rest).bind fun a =>
    (pointL H run 1 dealer j s1 x1 digests y1 κ (rest.drop a.2)).bind fun b =>
      if a.2 + b.2 = rest.length then some [a.1, b.1] else none

variable [varve.Ext] {H : Calls} (hH : CallsAre H)
include hH

theorem points_turn (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (κ : Std.Array U8 32#usize) (rest : Slice U8) (a k : Usize) (it it') (sh) (used row : Usize)
    {s : deal.Sharing} {ys y : List (List F)} (e : nextOf it = ok (some k, it')) (hs : fr.sharings.val[k.val]? = some s)
    (hk : k.val < 256) (big : 2 ^ 63 ≤ Usize.max) (h1 : s.degree.val ≤ 128) (h2 : s.len.val ≤ 2 ^ 31)
    (h3 : fr.members.val.length ≤ 128) (h4 : ∀ j ∈ fr.members.val, j.val < 256) (la : a.val < fr.members.val.length)
    (hd : dealer.val < 256) (hj : j.val < 256) (hr : Are sums.val ys) (hy : (ys.drop row.val).take y.length = y)
    (hy' : row.val + y.length ≤ ys.length) (hrl : y.length + skip s = s.degree.val + 1) (h36 : ∀ z ∈ y, 36 ≤ z.length)
    (hu : used.val ≤ rest.val.length) (hsh : sh.val.length < 2) :
    deal.Frame.points_loop.body fr.run fr.n fr.members fr.keys fr.sharings dealer j digests sums κ rest a it sh used row ⦃ r =>
      match pointL H (dig fr.run) k.val dealer.val j.val s (nodesL (nats fr.members.val) a.val s.degree.val)
        (digests.val.map dig) y (key κ) ((nats rest.val).drop used.val) with
      | none => r = done none
      | some z => ∃ sh' u' row', r = cont (it', sh', u', row') ∧ sharesV sh' = sharesV sh ++ [residues z.1] ∧
          u'.val = used.val + z.2 ∧ row'.val = row.val + y.length ⦄ := by
  have lr := hr.len
  have := rest.property
  unfold deal.Frame.points_loop.body
  simp only [e]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  (try dsimp only); refine spec_bind (nodes_is fr.members.slice a s0.degree la h3 h1 h4) ?_; rintro xs ⟨x1, x2, x3, -⟩
  (try dsimp only); refine spec_bind (node_rows_is fr k hs h1) ?_; rintro c hc
  have := sums.property
  step as ⟨nx, hnx⟩
  step as ⟨s3, e3, e3'⟩
  step as ⟨s4, e4, e4'⟩
  have r3 : Are s3.val y := by
    have := hr.slice row.val nx.val
    rwa [← e3, show nx.val - row.val = y.length by omega, hy] at this
  (try dsimp only); refine spec_bind (point_is hH fr k dealer j xs.slice digests s3 κ s4 hs hk hd hj x2 (by simp; omega) r3
    (by simp; omega) h36 (by unfold packedLen; omega) (by omega)) ?_; rintro o1 ho1
  rw [slice_val, x1, slice_val, e4, nats_drop] at ho1
  cases hP : pointL H (dig fr.run) k.val dealer.val j.val s0 (nodesL (nats fr.members.val) a.val s0.degree.val)
    (digests.val.map dig) y (key κ) ((nats rest.val).drop used.val) with
  | none => rw [hP] at ho1; subst ho1; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret rfl
  | some z =>
    rw [hP] at ho1
    obtain ⟨v, u, rfl, b1, b2⟩ := ho1
    have := pointL_le hP
    rw [List.length_drop, Rust.nats_length] at this
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨sh1, e7⟩
    step as ⟨u1, e8⟩
    exact ⟨_, _, _, rfl, by rw [sharesV, e7, List.map_append]; exact congrArg (fun x => _ ++ [x]) b1, by omega, by omega⟩

theorem points_two (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (κ : Std.Array U8 32#usize) (rest : Slice U8) {s0 s1 : deal.Sharing}
    {y0 y1 : List (List F)} (h : Double fr s0 s1) (hd : dealer.val ∈ nats fr.members.val) (hj : j.val < 256)
    (hr : Are sums.val (y0 ++ y1)) (l0 : y0.length + skip s0 = s0.degree.val + 1) (l1 : y1.length + skip s1 = s1.degree.val + 1)
    (hy : ∀ y ∈ y0 ++ y1, 36 ≤ y.length) :
    fr.points dealer j digests sums κ rest ⦃ r =>
      let a := (nats fr.members.val).idxOf dealer.val
      r.map sharesV = (points2 H (dig fr.run) dealer.val j.val s0 s1 (nodesL (nats fr.members.val) a s0.degree.val)
        (nodesL (nats fr.members.val) a s1.degree.val) (digests.val.map dig) y0 y1 (key κ) (nats rest.val)).map
        (·.map residues) ⦄ := by
  obtain ⟨hs, d0, d1, n0, n1, h3, h4, big⟩ := h
  have d256 : dealer.val < 256 := by obtain ⟨y, hy, e⟩ := List.mem_map.1 hd; exact e ▸ h4 y hy
  unfold deal.Frame.points deal.Frame.points_loop points2
  (try dsimp only); refine spec_bind (place_spec _ dealer) ?_; rintro o ho
  rw [deref_eq, slice_val] at ho
  cases o with
  | none => have := place_none ho; simp [hd] at this
  | some a =>
    obtain ⟨-, ea, la⟩ := place_some ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    rw [← ea]
    generalize hP : pointL H (dig fr.run) 0 dealer.val j.val s0 (nodesL (nats fr.members.val) a.val s0.degree.val)
      (digests.val.map dig) y0 (key κ) (nats rest.val) = P
    generalize hQ : (fun u => pointL H (dig fr.run) 1 dealer.val j.val s1 (nodesL (nats fr.members.val) a.val s1.degree.val)
      (digests.val.map dig) y1 (key κ) ((nats rest.val).drop u)) = Q
    have eQ : ∀ u, pointL H (dig fr.run) 1 dealer.val j.val s1 (nodesL (nats fr.members.val) a.val s1.degree.val)
      (digests.val.map dig) y1 (key κ) ((nats rest.val).drop u) = Q u := fun u => congrFun hQ u
    simp only [eQ]
    refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)) × Usize × Usize) =>
      if k = 0 then x.1.val = [] ∧ x.2.1.val = 0 ∧ x.2.2.val = 0 else ∃ p, P = some p ∧
        if k = 1 then sharesV x.1 = [residues p.1] ∧ x.2.1.val = p.2 ∧ x.2.2.val = y0.length else
        ∃ q, Q p.2 = some q ∧ sharesV x.1 = [residues p.1, residues q.1] ∧ x.2.1.val = p.2 + q.2) _ _ _ _ ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨sh, used, row⟩ - hk e I
      have k2 : k.val < 2 := by simpa [hs] using hk
      rcases (by omega : k.val = 0 ∨ k.val = 1) with k0 | k1
      · rw [if_pos k0] at I
        obtain ⟨a1, a2, a3⟩ := I
        dsimp only at a1 a2 a3
        refine spec_mono (points_turn hH fr dealer j digests sums κ rest a k it it' sh used row (s := s0) (y := y0) e
          (by simp [hs, k0]) (by omega) big d0 n0 h3 h4 la d256 hj hr (by simp [a3]) (by simp [a3]) l0
          (fun z hz => hy z (List.mem_append_left _ hz)) (by omega) (by simp [a1])) fun r hr' => ?_
        rw [k0, a2, List.drop_zero, hP] at hr'
        cases P with
        | none => exact .inr ⟨_, hr', rfl⟩
        | some p =>
          obtain ⟨sh', u', row', rfl, b1, b2, b3⟩ := hr'
          refine .inl ⟨_, rfl, ?_⟩
          rw [if_neg (by omega)]
          refine ⟨p, rfl, ?_⟩
          rw [if_pos (by omega)]
          exact ⟨by rw [b1, sharesV, a1]; rfl, by dsimp only; omega, by dsimp only; omega⟩
      · rw [if_neg (by omega)] at I
        obtain ⟨p, rfl, I⟩ := I
        rw [if_pos k1] at I
        obtain ⟨a1, a2, a3⟩ := I
        dsimp only at a1 a2 a3
        have := pointL_le hP
        rw [Rust.nats_length] at this
        refine spec_mono (points_turn hH fr dealer j digests sums κ rest a k it it' sh used row (s := s1) (y := y1) e
          (by simp [hs, k1]) (by omega) big d1 n1 h3 h4 la d256 hj hr (by simp [a3]) (by simp [a3]) l1
          (fun z hz => hy z (List.mem_append_right _ hz)) (by omega)
          (by have := congrArg List.length a1; simp [sharesV] at this; omega)) fun r hr' => ?_
        rw [k1, a2, eQ] at hr'
        cases hq : Q p.2 with
        | none => rw [hq] at hr'; exact .inr ⟨_, hr', by simp [hq]⟩
        | some q =>
          rw [hq] at hr'
          obtain ⟨sh', u', row', rfl, b1, b2, b3⟩ := hr'
          refine .inl ⟨_, rfl, ?_⟩
          rw [if_neg (by omega)]
          refine ⟨p, rfl, ?_⟩
          rw [if_neg (by omega)]
          exact ⟨q, hq, by rw [b1, a1]; rfl, by dsimp only; omega⟩
    · rintro it it' ⟨sh, used, row⟩ e I
      rw [if_neg (by simp [hs])] at I
      obtain ⟨p, rfl, I⟩ := I
      rw [if_neg (by simp [hs])] at I
      obtain ⟨q, hq, a1, a2⟩ := I
      dsimp only at a1 a2
      unfold deal.Frame.points_loop.body
      simp only [e, bind_tc_ok, Option.bind_some, hq]
      split
      · rename_i c
        exact ⟨_, rfl, by rw [if_pos (by simp [← a2, c])]; exact congrArg some a1⟩
      · rename_i c
        exact ⟨_, rfl, by rw [if_neg (by simp only [Rust.nats_length]; scalar_tac)]; rfl⟩

theorem receive_two (fr : deal.Frame) (dealer j : U16) (digests : Slice (Std.Array U8 48#usize))
    (sums : Slice (alloc.vec.Vec U16)) (dk part : Slice U8) {s0 s1 : deal.Sharing} {y0 y1 : List (List F)} {w : Wide}
    (h : Double fr s0 s1) (hd : dealer.val ∈ nats fr.members.val) (hj : j.val < 256)
    (hr : Are sums.val (y0 ++ y1)) (l0 : y0.length + skip s0 = s0.degree.val + 1) (l1 : y1.length + skip s1 = s1.degree.val + 1)
    (hy : ∀ y ∈ y0 ++ y1, 36 ≤ y.length) (hk : nats dk.val = H.kemExpanded w) :
    fr.receive dealer j digests sums dk part ⦃ r =>
      let a := (nats fr.members.val).idxOf dealer.val
      r.map sharesV = if part.val.length < 1568 then none else
        (points2 H (dig fr.run) dealer.val j.val s0 s1 (nodesL (nats fr.members.val) a s0.degree.val)
          (nodesL (nats fr.members.val) a s1.degree.val) (digests.val.map dig) y0 y1
          (H.decaps (H.kemExpanded w) ((nats part.val).take 1568)) ((nats part.val).drop 1568)).map (·.map residues) ⦄ := by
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
    have := points_two hH fr dealer j digests sums κ.val rest h hd hj hr l0 l1 hy
    rwa [eκ, hk, e1, e3, nats_slice, nats_drop, ‹wire.CAPSULE.val = 1568›] at this

theorem deal_turn (fr : deal.Frame) (me : U16) (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec U16)))
    (seed : source.Source) (a k : Usize) (z : alloc.vec.Vec (zeroize.Zeroizing (Std.Array U8 32#usize))) (it it') (p ar ow)
    {s : deal.Sharing} {c : zeroize.Zeroizing (alloc.vec.Vec U16)} {lc : List F} (e : nextOf it = ok (some k, it'))
    (hs : fr.sharings.val[k.val]? = some s) (hk : k.val < 256) (big : 2 ^ 63 ≤ Usize.max) (h1 : s.degree.val ≤ 128)
    (h2 : s.len.val ≤ 2 ^ 31) (h3 : fr.members.val.length ≤ 128) (h4 : ∀ j ∈ fr.members.val, j.val < 256)
    (la : a.val < fr.members.val.length) (m256 : me.val < 256) (hnd : (nats fr.members.val).Nodup)
    (hm : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ fr.n.val) (lz : z.val.length = fr.n.val) (lp : p.val.length = fr.n.val)
    (ho : seed.owner.val < 256) (hc : constants.val[k.val]? = some c) (hc0 : Is c.val.val lc)
    (hcl : s.zero = false → lc.length = s.len.val) (hp : ∀ q ∈ p.val, q.val.length ≤ 2 ^ 45) (h5 : ar.val.length < 2)
    (h6 : ow.val.length < 2) :
    deal.Frame.deal_loop0.body fr.run fr.n fr.members fr.keys fr.sharings me constants seed a z it p ar ow ⦃ r =>
      let xs := nodesL (nats fr.members.val) a.val s.degree.val
      let keys := z.val.map fun y => key y.val
      let ys := rowsL H (dig fr.run) k.val me.val xs keys s lc (sourceOf seed)
      ∃ p' ar' ow' rows own, r = cont (it', p', ar', ow') ∧ ar'.val = ar.val ++ [rows] ∧ ow'.val = ow.val ++ [own] ∧
        Are rows.val ys ∧ (∀ y ∈ ys, y.length = s.len.val + 36) ∧ ys.length + skip s = s.degree.val + 1 ∧
        Is own.val.val ((carried s (xs.map Nat.cast) ys (s.len.val + 36) (fv me)).take s.len.val) ∧
        p'.val.map octets = (p.val.map octets).mapIdx fun i q => q ++ if i + 1 ∈ nats fr.members.val then
          extra H (dig fr.run) k.val me.val xs keys s ys (i + 1) else [] ⦄ := by
  unfold deal.Frame.deal_loop0.body
  simp only [e]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (sharing_at hs) ?_; rintro s0 rfl
  (try dsimp only); refine spec_bind (nodes_is fr.members.slice a s0.degree la h3 h1 h4) ?_; rintro at' ⟨x1, x2, x3, x4⟩
  rw [slice_val] at x1
  obtain ⟨kc, ec⟩ := List.getElem?_eq_some_iff.1 hc
  step as ⟨c1, hc1⟩
  obtain rfl : c1 = c := hc1.trans ec
  (try dsimp only); refine spec_bind (rows_is hH fr k me at'.slice z.slice c1.val.slice seed hs hk m256 (fun j hj => by
    have := hm j (x4 j hj); have := h4 j (x4 j hj); simp only [slice_val]; omega) (by omega) hc0 hcl ho
    (by simp; omega) (by simp; omega)) ?_; rintro rows ⟨r1, r2⟩
  rw [slice_val, slice_val, x1] at r1 r2
  have ly : (rowsL H (dig fr.run) k.val me.val (nodesL (nats fr.members.val) a.val s0.degree.val)
      (z.val.map fun y => key y.val) s0 lc (sourceOf seed)).length + skip s0 = s0.degree.val + 1 := by
    rw [rowsL, skip, ← x1]; split <;> simp <;> omega
  (try dsimp only); refine spec_bind (hand_out_is hH fr k me at'.slice rows.slice z.slice p.slice hs hk m256 x2 (by simp; omega) r1
    (by simp; omega) r2 hnd (fun j hj => by
      have := hm j hj; have := h4 j hj; simp only [slice_val]; omega) (by omega) fun q hq => by
      have := hp q hq
      unfold packedLen; omega) ?_; rintro ⟨own, p1⟩ ⟨o1, o2⟩
  simp only [slice_val, x1] at o1 o2
  step as ⟨ow1, e5⟩
  step as ⟨ar1, e6⟩
  exact ⟨_, _, _, rows, _, rfl, e6, e5, r1, r2, ly, o1, o2⟩

theorem sums_turn (run : Std.Array U8 48#usize) (v : alloc.vec.Vec deal.Sharing) (me : U16)
    (ds : alloc.vec.Vec (Std.Array U8 48#usize)) (k : Usize) (it it') (ar sm) {s : deal.Sharing} {w} {ys : List (List F)} {lo : List F}
    (e : nextOf it = ok (some k, it')) (hs : v.val[k.val]? = some s) (hk : k.val < 256) (big : 2 ^ 63 ≤ Usize.max)
    (h2 : s.len.val ≤ 2 ^ 31) (m256 : me.val < 256) (hw : ar.val[k.val]? = some w) (b3 : Are w.val ys)
    (b4 : ∀ y ∈ ys, y.length = s.len.val + 36) (b5 : ys.length ≤ 129) (ho : Is sm.val lo) (hl : lo.length ≤ 2 ^ 20) :
    deal.Frame.deal_loop1.body run v me ds it ar sm ⦃ r => ∃ ar' sm', r = cont (it', ar', sm') ∧
      (∀ i, i ≠ k.val → ar'.val[i]? = ar.val[i]?) ∧
      Is sm'.val (lo ++ ys.flatMap (sumAt (H.weigh (dig run) k.val me.val (ds.val.map dig) (s.len.val + 35)) · s.len.val)) ⦄ := by
  obtain ⟨ks, es⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨kw, ew⟩ := List.getElem?_eq_some_iff.1 hw
  unfold deal.Frame.deal_loop1.body
  simp only [e]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨s0, e0⟩
  obtain rfl : s0 = s := e0.trans es
  (try dsimp only); refine spec_bind (weigh_is hH run k me ds.slice s0.len hk m256 (by omega)) ?_; rintro gw ⟨g1, g2⟩
  step as ⟨w1, hw1⟩
  obtain rfl : w1 = w := hw1.trans ew
  (try dsimp only); refine spec_bind (sums_at_is gw.slice w1.slice s0.len sm g1 b3 ho g2.ge (fun y hy => (b4 y hy).ge) (by omega)) ?_; rintro sm1 h5
  step as ⟨w2, back, e7, e8⟩
  (try dsimp only); refine spec_bind (wipe_ok _) ?_; rintro s5 -
  exact ret ⟨_, _, rfl, fun i hi => by rw [e8]; simp [List.getElem?_set_ne hi.symm], h5⟩

theorem deal_two (fr : deal.Frame) (me : U16) (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec U16)))
    (seed : source.Source) {s0 s1 : deal.Sharing} {c0 c1 : zeroize.Zeroizing (alloc.vec.Vec U16)} {lc : List F}
    (h : Double fr s0 s1) (z1 : s1.zero = true) (hme : me.val ∈ nats fr.members.val) (hn : fr.n.val ≤ 128)
    (hnd : (nats fr.members.val).Nodup) (hm : ∀ j ∈ fr.members.val, 1 ≤ j.val ∧ j.val ≤ fr.n.val) (hL : Laws H)
    (hl : fr.keys.val.length = fr.members.val.length) (hv : ∀ k ∈ fr.keys.val, H.kemValid (octets k))
    (ho : seed.owner.val < 256) (hc : constants.val = [c0, c1]) (hc0 : Is c0.val.val lc) (hcl : lc.length = s0.len.val)
    (hc1 : c1.val.val = []) :
    fr.deal me constants seed ⦃ r => ∃ d, r = some d ∧
      let g := capsuleL H (nats fr.members.val) (fr.keys.val.map octets) me.val (sourceOf seed)
      let keys := (List.range' 1 fr.n.val).map fun j => (g j).2
      let x0 := nodesL (nats fr.members.val) ((nats fr.members.val).idxOf me.val) s0.degree.val
      let x1 := nodesL (nats fr.members.val) ((nats fr.members.val).idxOf me.val) s1.degree.val
      let y0 := rowsL H (dig fr.run) 0 me.val x0 keys s0 lc (sourceOf seed)
      let y1 := rowsL H (dig fr.run) 1 me.val x1 keys s1 [] (sourceOf seed)
      let parts := (List.range' 1 fr.n.val).map fun j => (g j).1 ++ if j ∈ nats fr.members.val then
        extra H (dig fr.run) 0 me.val x0 keys s0 y0 j ++ extra H (dig fr.run) 1 me.val x1 keys s1 y1 j else []
      (∀ y ∈ y0, y.length = s0.len.val + 36) ∧ d.parts.val.map octets = parts ∧
      octets d.body = packF (y0.flatMap (sumAt (H.weigh (dig fr.run) 0 me.val (parts.map H.part) (s0.len.val + 35)) · s0.len.val) ++
        y1.flatMap (sumAt (H.weigh (dig fr.run) 1 me.val (parts.map H.part) (s1.len.val + 35)) · s1.len.val)) ∧
      sharesV d.own = [residues ((carried s0 (x0.map Nat.cast) y0 (s0.len.val + 36) me.val).take s0.len.val),
        residues ((carried s1 (x1.map Nat.cast) y1 (s1.len.val + 36) me.val).take s1.len.val)] ∧
      d.body.val.length ≤ 2 ^ 50 ∧ ∀ p ∈ d.parts.val, p.val.length ≤ 2 ^ 50 ⦄ := by
  have ⟨hs, d0, d1, n0, n1, h3, h4, big⟩ := h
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
  generalize hx0 : nodesL (nats fr.members.val) a.val s0.degree.val = x0
  generalize hx1 : nodesL (nats fr.members.val) a.val s1.degree.val = x1
  generalize hy0 : rowsL H (dig fr.run) 0 me.val x0 (z.val.map fun y => key y.val) s0 lc (sourceOf seed) = y0
  generalize hy1 : rowsL H (dig fr.run) 1 me.val x1 (z.val.map fun y => key y.val) s1 [] (sourceOf seed) = y1
  have xl : ∀ k s x y j, s.len.val ≤ 2 ^ 31 →
      (extra H (dig fr.run) k me.val x (z.val.map fun y => key y.val) s y j).length ≤ 2 ^ 42 := fun k s x y j hs => by
    unfold extra
    split
    · rw [packF_length, List.length_zipWith, carried, mix_length]; unfold packedLen; omega
    · simp
  generalize hX0 : extra H (dig fr.run) 0 me.val x0 (z.val.map fun y => key y.val) s0 y0 = X0 at *
  generalize hX1 : extra H (dig fr.run) 1 me.val x1 (z.val.map fun y => key y.val) s1 y1 = X1 at *
  have xl0 : ∀ j, (X0 j).length ≤ 2 ^ 42 := fun j => hX0 ▸ xl 0 s0 x0 y0 j n0
  have xl1 : ∀ j, (X1 j).length ≤ 2 ^ 42 := fun j => hX1 ▸ xl 1 s1 x1 y1 j n1
  generalize hps : ((List.range' 1 fr.n.val).map fun j => (g j).1 ++ if j ∈ nats fr.members.val then X0 j ++ X1 j else []) = ps
  have bound : ∀ (p : alloc.vec.Vec (alloc.vec.Vec U8)) (G : ℕ → List ℕ), p.val.map octets = (List.range' 1 fr.n.val).map G →
      (∀ j, (G j).length ≤ 2 ^ 45) → p.val.length = fr.n.val ∧ ∀ q ∈ p.val, q.val.length ≤ 2 ^ 45 := fun p G e hG =>
    ⟨by simpa using congrArg List.length e, fun q hq => by
      obtain ⟨j, -, ej⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hq : octets q ∈ List.map G _)
      have := hG j
      rwa [ej, octets, Rust.nats_length] at this⟩
  unfold deal.Frame.deal_loop0
  let T := alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16)) ×
    alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))
  let o0 := residues ((carried s0 (x0.map Nat.cast) y0 (s0.len.val + 36) me.val).take s0.len.val)
  let o1 := residues ((carried s1 (x1.map Nat.cast) y1 (s1.len.val + 36) me.val).take s1.len.val)
  let P (x : T) : Prop := x.1.val.map octets = ps ∧ (∃ w0 w1, x.2.1.val = [w0, w1] ∧ Are w0.val y0 ∧ Are w1.val y1) ∧
    (∀ y ∈ y0, y.length = s0.len.val + 36) ∧ (∀ y ∈ y1, y.length = s1.len.val + 36) ∧ y0.length ≤ 129 ∧ y1.length ≤ 129 ∧
    sharesV x.2.2 = [o0, o1]
  refine spec_bind (index_loop _ (fun k (x : T) => if k = 0 then x.1 = c ∧ x.2.1.val = [] ∧ x.2.2.val = [] else
    if k = 1 then x.1.val.map octets = (List.range' 1 fr.n.val).map (fun j => (g j).1 ++
        if j ∈ nats fr.members.val then X0 j else []) ∧ (∃ w0, x.2.1.val = [w0] ∧ Are w0.val y0) ∧
      (∀ y ∈ y0, y.length = s0.len.val + 36) ∧ y0.length ≤ 129 ∧ sharesV x.2.2 = [o0] else P x) P _ _ _
    (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨p, ar, ow⟩ hk e I
    have k2 : k.val < 2 := by simpa [hs] using hk
    rcases (by omega : k.val = 0 ∨ k.val = 1) with k0 | k1
    · rw [if_pos k0] at I
      obtain ⟨a1, a2, a3⟩ := I
      dsimp only at a1 a2 a3
      subst a1
      refine spec_mono (deal_turn hH fr me constants seed a k z it it' p ar ow (s := s0) (c := c0) e (by simp [hs, k0])
        (by omega) big d0 n0 h3 h4 la m256 hnd hm lz lc' ho (by simp [hc, k0]) hc0 (fun _ => hcl)
        (bound p _ e1 fun j => by have := gl j; omega).2 (by simp [a2]) (by simp [a3])) ?_
      dsimp only
      rw [k0, hx0, hy0, hX0]
      rintro _ ⟨p', ar', ow', rows, own, rfl, b1, b2, b3, b4, b5, b6, b7⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_neg (by omega), if_pos rfl]
      refine ⟨?_, ⟨rows, by rw [b1, a2]; rfl, b3⟩, b4, by omega, by rw [sharesV, b2, a3]; exact congrArg (fun x => [x]) b6⟩
      rw [e1] at b7
      refine b7.trans (List.ext_getElem (by simp) fun i _ _ => ?_)
      simp [Nat.add_comm 1 i]
    · rw [if_neg (by omega), if_pos k1] at I
      obtain ⟨a1, ⟨w0, a2, a2'⟩, a4, a5, a3⟩ := I
      dsimp only at a1 a2 a3
      obtain ⟨lp, hp'⟩ := bound p _ a1 fun j => by
        have := gl j; have := xl0 j; rw [List.length_append]; split <;> simp <;> omega
      refine spec_mono (deal_turn hH fr me constants seed a k z it it' p ar ow (s := s1) (c := c1) (lc := []) e (by simp [hs, k1])
        (by omega) big d1 n1 h3 h4 la m256 hnd hm lz lp ho (by simp [hc, k1]) (hc1 ▸ Is.nil) (by simp [z1])
        hp' (by simp [a2]) (by have := congrArg List.length a3; simp [sharesV] at this; omega)) ?_
      dsimp only
      rw [k1, hx1, hy1, hX1]
      rintro _ ⟨p', ar', ow', rows, own, rfl, b1, b2, b3, b4, b5, b6, b7⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_neg (by omega), if_neg (by omega)]
      refine ⟨?_, ⟨w0, rows, by rw [b1, a2]; rfl, a2', b3⟩, a4, b4, a5, by omega, by
        rw [sharesV, b2, List.map_append, ← sharesV, a3]; exact congrArg (fun x => [o0, x]) b6⟩
      rw [a1] at b7
      rw [← hps]
      refine b7.trans (List.ext_getElem (by simp) fun i _ _ => ?_)
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm 1 i]
      split <;> simp
  · rintro it it' ⟨p, ar, ow⟩ e I
    rw [if_neg (by simp [hs]), if_neg (by simp [hs])] at I
    unfold deal.Frame.deal_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, I⟩
  rintro ⟨p, ar, ow⟩ ⟨b1, ⟨w0, w1, b2, b3, b3'⟩, b4, b4', b5, b5', b6⟩
  dsimp only at b1 b2 b6
  (try dsimp only); refine spec_bind (digests_of_spec hH p.slice) ?_; rintro ds hds
  rw [slice_val, b1] at hds
  have fl : ∀ (ys : List (List F)) G n, (ys.flatMap (sumAt G · n)).length = 36 * ys.length := fun ys G n => by
    rw [List.length_flatMap]; simp only [sumAt_length, List.map_const', List.sum_replicate, smul_eq_mul]; omega
  unfold deal.Frame.deal_loop1
  generalize hS0 : y0.flatMap (sumAt (H.weigh (dig fr.run) 0 me.val (ps.map H.part) (s0.len.val + 35)) · s0.len.val) = S0
  generalize hS1 : y1.flatMap (sumAt (H.weigh (dig fr.run) 1 me.val (ps.map H.part) (s1.len.val + 35)) · s1.len.val) = S1
  have l0 : S0.length = 36 * y0.length := hS0 ▸ fl ..
  have l1 : S1.length = 36 * y1.length := hS1 ▸ fl ..
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16)) × alloc.vec.Vec U16) =>
    if k = 0 then x.1 = ar ∧ x.2.val = [] else if k = 1 then x.1.val[1]? = some w1 ∧ Is x.2.val S0 else Is x.2.val (S0 ++ S1))
    (fun x => Is x.val (S0 ++ S1)) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨ar', sm⟩ hk e I
    have k2 : k.val < 2 := by simpa [hs] using hk
    rcases (by omega : k.val = 0 ∨ k.val = 1) with k0 | k1
    · rw [if_pos k0] at I
      obtain ⟨a1, a2⟩ := I
      dsimp only at a1 a2
      subst a1
      refine spec_mono (sums_turn hH fr.run fr.sharings me ds k it it' ar' sm (s := s0) (w := w0) e (by simp [hs, k0]) (by omega)
        big n0 m256 (by simp [b2, k0]) b3 b4 b5 (a2 ▸ Is.nil) (by simp)) ?_
      rintro _ ⟨ar1, sm1, rfl, c1, c2⟩
      rw [k0, hds, hS0, List.nil_append] at c2
      exact ⟨_, rfl, by rw [if_neg (by omega), if_pos (by omega)]; exact ⟨by rw [c1 1 (by omega), b2]; rfl, c2⟩⟩
    · rw [if_neg (by omega), if_pos k1] at I
      refine spec_mono (sums_turn hH fr.run fr.sharings me ds k it it' ar' sm (s := s1) (w := w1) e (by simp [hs, k1]) (by omega)
        big n1 m256 (k1 ▸ I.1) b3' b4' b5' I.2 (by omega)) ?_
      rintro _ ⟨ar1, sm1, rfl, c1, c2⟩
      rw [k1, hds, hS1] at c2
      exact ⟨_, rfl, by rw [if_neg (by omega), if_neg (by omega)]; exact c2⟩
  · rintro it it' ⟨ar', sm⟩ e I
    rw [if_neg (by simp [hs]), if_neg (by simp [hs])] at I
    unfold deal.Frame.deal_loop1.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, I⟩
  rintro sm hsm
  (try dsimp only); refine spec_bind (packed_is sm.slice hsm (by rw [List.length_append]; unfold packedLen; omega)) ?_; rintro body hb
  refine ret ⟨_, rfl, b4, b1, hb, b6, ?_, fun q hq => ?_⟩
  · have := congrArg List.length hb
    rw [Rust.nats_length, packF_length, List.length_append] at this
    dsimp only; unfold packedLen at this; omega
  · have := (bound p _ (b1.trans hps.symm) fun j => by
      have := gl j; have := xl0 j; have := xl1 j; rw [List.length_append]; split <;> simp <;> omega).2 q hq
    omega

end Refine.Seed.Session.Proof
