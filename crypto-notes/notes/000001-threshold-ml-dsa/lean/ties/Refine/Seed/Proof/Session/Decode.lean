import Refine.Seed.Proof.Session.Echo
import Refine.Seed.Proof.TableModel

/-! # Points from a delivery, columns, check values -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (tag Entries Shown)

/-! ## Points from a delivery, and the decoder -/

/-- The code's points are the vectors of len values that the posts hold. -/
def Decodes (p : open.Points) (len : ℕ) (posts : F → Option (List F)) : Prop :=
  p.len.val = len ∧ Sent p.xs.val p.rows.val p.len.val ∧ fvs p.xs.val = (present (rising univ) posts).map (·.1) ∧
    rowVals p.rows.val = (present (rising univ) posts).map (·.2)

theorem decodes_of {p : open.Points} {len : ℕ} {b : List U8} {l : List (U16 × log.Span)} {posts : F → Option (List F)}
    (h : PointsAre p len (gathered b len l)) (h1 : ∀ q ∈ l, q.1.val < 3329) (h2 : l.length ≤ 128)
    (e : present (rising univ) posts = l.filterMap fun q => (unpackF (spanOf b q.2) len).map (pt q.1, ·)) :
    Decodes p len posts := by
  obtain ⟨a1, a2, a3⟩ := h
  have big := usize_big
  have ar : Are p.rows.val ((present (rising univ) posts).map (·.2)) := by
    rw [Are, show p.rows.val.map words = _ from a3, e, gathered, List.map_map, List.map_filterMap, List.map_filterMap]
    exact List.filterMap_congr fun q _ => by rw [← unpackF_map]; cases unpackF (spanOf b q.2) len <;> rfl
  have l1 := congrArg List.length a2
  have l2 := congrArg List.length a3
  have l3 : (gathered b len l).length ≤ l.length := List.length_filterMap_le ..
  simp only [List.length_map] at l1 l2
  refine ⟨a1, ⟨fun y hy => ?_, by omega, by omega, fun y hy => ?_⟩, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (a2 ▸ hy)
    obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hz
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h1 q hq
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have i := ar.at k hk
    obtain ⟨z, hz, e'⟩ := List.mem_map.1 (List.getElem_mem (ar.len ▸ hk))
    obtain ⟨q, -, e''⟩ := List.mem_filterMap.1 (e ▸ hz)
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e''
    exact ⟨by rw [alloc.vec.Vec.length, i.len, ← e', (unpackF_some u).2.1, a1], i.red⟩
  · rw [a2, e, gathered, fvs, List.map_map, List.map_filterMap, List.map_filterMap]
    exact List.filterMap_congr fun q _ => by rw [← unpackF_map]; cases unpackF (spanOf b q.2) len <;> rfl
  · exact List.ext_getElem (by rw [rowVals, List.length_map, ar.len]) fun k h1 _ => by
      rw [← (ar.at k (by simpa [rowVals] using h1)).eq]; simp [rowVals]

section
variable {H : Calls} {st : setup.Setup} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post} {run step keys}
  (h : Reads H st run step keys b ps.val x) (hn : st.n.val ≤ 128)
include h hn

theorem of_bodies_is (len : Usize) (hl : packedLen len.val ≤ Usize.max) :
    open.Points.of_bodies ps b len ⦃ p => Decodes p len.val fun j => (x j).bind fun y => unpackF y.body len.val ⦄ :=
  spec_mono (gathering.2.1 ps b len hl fun p hp => (h.within p hp).1) fun p hp => decodes_of hp (fun q hq => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq; have := h.range z hz; dsimp only; omega)
    (by have := h.length hn; rw [List.length_map]; omega) (by
      rw [h.present hn (rising_rises _) fun _ y => unpackF y.body len.val, List.filterMap_map]
      exact List.filterMap_congr fun q _ => if_pos (mem_rising.2 (mem_univ _)))

theorem of_parts_is (len : Usize) (hl : packedLen len.val ≤ Usize.max) :
    open.Points.of_parts ps b len ⦃ p => Decodes p len.val fun j => (x j).bind fun y => y.part.bind (unpackF · len.val) ⦄ :=
  spec_mono (gathering.2.2 ps b len hl fun p hp => (h.within p hp).2.2) fun p hp => decodes_of hp (fun q hq => by
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hq
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    have := h.range z hz; dsimp only; omega)
    ((List.length_filterMap_le ..).trans ((h.length hn).trans hn)) (by
      rw [h.present hn (rising_rises _) fun _ y => y.part.bind (unpackF · len.val), List.filterMap_filterMap]
      exact List.filterMap_congr fun q _ => by
        rw [if_pos (mem_rising.2 (mem_univ _)), msgOf]; cases q.part <;> rfl)
end

theorem Decodes.decodable {p : open.Points} {len d need : ℕ} {posts : F → Option (List F)} (h : Decodes p len posts)
    (hd : d < need) (h387 : d < 387) : Decodable d need p.xs.val p.rows.val p.len.val :=
  ⟨hd, h387, h.2.1, by rw [h.2.2.1, present_fst]; exact (rising_rises _).nodup.filter _⟩

section
variable {st : setup.Setup} {p : open.Points} {len : ℕ} {posts : F → Option (List F)} (h : Decodes p len posts)
  (hf : st.f.val ≤ 42)
include h hf

theorem open_is (need : Usize) (hn : need.val = 2 * st.f.val + 1) :
    open.Points.open p st.f need ⦃ r => r.map words = (decode st len posts).map fun W => residues (W 0) ⦄ :=
  spec_mono (opening.1 p st.f need) fun r hr => by
    rw [if_pos (h.decodable (by omega) (by omega)), h.2.2.1, h.2.2.2, h.1, hn] at hr
    rw [decode, Option.map_map]; exact hr
theorem show_is (ys : Slice U16) : open.Points.show p st.f ys ⦃ r => r.map (·.val.map words) =
    (decode st len posts).map fun W => ys.val.map fun y => residues (W (fv y)) ⦄ :=
  spec_mono (opening.2.1 p st.f ys) fun r hr => by
    rw [if_pos (h.decodable (by omega) (by omega)), h.2.2.1, h.2.2.2, h.1] at hr
    rw [decode, Option.map_map]; exact hr
theorem list_is (n : Usize) (hl : (st.f.val + 1) * len ≤ Usize.max) : open.Points.list p st.f n ⦃ r => r.map words =
    (decode st len posts).map fun W => residues (((List.range (st.f.val + 1)).flatMap fun k => W (-((k : F) + 1))).take n.val) ⦄ :=
  spec_mono (opening.2.2 p st.f n fun _ => h.1 ▸ hl) fun r hr => by
    rw [if_pos (h.decodable (by omega) (by omega)), h.2.2.1, h.2.2.2, h.1, listed, Option.map_map] at hr
    rw [decode, Option.map_map]
    refine hr.trans (congrArg (Option.map · _) (funext fun act => ?_))
    simp only [Function.comp, List.bind_eq_flatMap, List.pure_def, List.flatMap_assoc, List.flatMap_singleton]
end

variable {st : setup.Setup}

theorem decode_length {len : ℕ} {posts : F → Option (List F)} {W} (h : decode st len posts = some W) (x : F) :
    (W x).length = len := by
  obtain ⟨act, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [valueAt]

theorem ofFn_whole {l : List F} {n : ℕ} (h : l.length = n) : (List.ofFn fun i : Fin n => l.getD i.val 0) = l := by
  have := ofFn_getD l 0 n (by omega)
  simp only [Nat.zero_add, List.drop_zero] at this
  rw [this, List.take_of_length_le h.le]

/-! ## Columns -/

theorem entriesLen_le (hp : PlanOk st.plan) {nd : ℕ} (h : nd ≤ 128) : entriesLen st nd ≤ 2 ^ 35 := by
  have := rows_le hp
  have := pairsLen_le hp
  have := pairsLen_eq st
  have : 21 * nd * rowsOf st.plan ≤ 21 * 128 * 2 ^ 21 := Nat.mul_le_mul (by omega) ‹_›
  have : padAt st.plan (rowsOf st.plan + 1) * (nd - st.t.val) ≤ 2 ^ 26 * 128 := Nat.mul_le_mul (by omega) (by omega)
  unfold entriesLen; omega

theorem columnsOf_spec (f len : ℕ) : columnsOf f len ≤ len + f ∧ len ≤ (f + 1) * columnsOf f len ∧
    (f + 1) * columnsOf f len ≤ len + f := by
  have := Nat.div_add_mod (len + f) (f + 1)
  have := Nat.mod_lt (len + f) (show f + 1 > 0 by omega)
  exact ⟨Nat.div_le_self .., by unfold columnsOf; omega, Nat.mul_div_le ..⟩

theorem width_le {nd : ℕ} (h : nd ≤ 3329) : width st nd ≤ width st 3329 :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_left _ (by omega))) _)

theorem take_columns {nd : ℕ} (h : nd ≤ 3329) {l : List F} (hl : l.length = width st nd) :
    (List.ofFn (columns st l)).take (width st nd) = l := by
  have := width_le (st := st) h
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega) fun c _ _ => ?_
  rw [List.getElem_take, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ _

/-- The columns of a post of width values count, and are these values. -/
theorem keep_columns {nd : ℕ} (h : nd ≤ 3329) (c : Option (List ℕ)) :
    ((((c.bind (unpackF · (width st nd))).map (columns st)).filter fun y => ∀ c : Columns st, width st nd ≤ c.val → y c = 0).map
      fun y => (List.ofFn y).take (width st nd)) = c.bind (unpackF · (width st nd)) := by
  cases e : c.bind (unpackF · (width st nd)) with
  | none => rfl
  | some l =>
    obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 e
    have := (unpackF_some u).2.1
    rw [Option.map_some, Option.filter_some, if_pos (by
      simp only [decide_eq_true_eq]; exact fun c hc => List.getD_eq_default _ _ (by omega)),
      Option.map_some, take_columns h this]

/-! ## Check values, and loops that append -/

theorem pad_slice (hp : PlanOk st.plan) {w : List U16} {y : Pairs (model st)} {Q : List F} (h : Is w (padsList y ++ Q))
    (v : Rows st) : Is (List.slice (padAt st.plan (v.val + 1)) (padAt st.plan (v.val + 1 + 1)) w) (padList (y v).1) ∧
      padAt st.plan (v.val + 1 + 1) ≤ w.length := by
  obtain ⟨R, e⟩ := pads_drop hp y v Q
  have := h.slice (padAt st.plan (v.val + 1)) (padAt st.plan (v.val + 1 + 1))
  have l := h.len
  have := padAt_mono hp (k := v.val + 1) (l := rowsOf st.plan) (row_lt hp v)
  rw [List.length_append, pads_length hp] at l
  rw [e, padAt_succ hp, Nat.add_sub_cancel_left, List.take_left' (pad_length ..), ← padAt_succ hp] at *
  exact ⟨‹_›, by omega⟩

theorem tag_at_is (hp : PlanOk st.plan) (coin pairs : Slice U16) (u : Usize) {g : (model st).Coin} {y : Pairs (model st)}
    {Q : List F} (v : Rows st) (hu : u.val = v.val + 1) (hc : Is coin.val (List.ofFn (n := 246) g))
    (h : Is pairs.val (pairsList y ++ Q)) : session.tag_at st coin pairs u ⦃ r => Is r.val (List.ofFn (n := 21) (tag g (y v))) ⦄ := by
  have big := usize_big
  have hW := width21
  have lt := row_lt hp v
  have L := pairsLen_le hp
  have E := pairsLen_eq st
  have s1 := padAt_succ hp v.val
  have s2 := pad_le st.plan (v.val + 1)
  have s3 : maskAt st.plan (v.val + 1) = padAt st.plan (rowsOf st.plan + 1) + 21 * v.val := by simp [maskAt]
  obtain ⟨p1, p2⟩ := pad_slice hp (y := y) (Q := masksList y ++ Q) (by rwa [← List.append_assoc, ← pairsList_eq]) v
  have s4 := padAt_mono hp (k := v.val + 1) (l := rowsOf st.plan) lt
  have l := h.len
  rw [List.length_append, pairs_length hp] at l
  obtain ⟨R, e⟩ := masks_drop hp y v Q
  unfold session.tag_at
  (try dsimp only); refine spec_bind (pad_at_call hp u (by omega) (by omega)) ?_; rintro pad h1
  (try dsimp only); refine spec_bind (mask_at_call hp u (by omega) (by omega)) ?_; rintro mask h2
  (try dsimp only); refine spec_bind (pad_len_call hp u) ?_; rintro i h3
  rw [hu] at h1 h2 h3
  step as ⟨i1, h4⟩
  step as ⟨s, e1, e2⟩
  step as ⟨i2, h5⟩
  step as ⟨t, e3, e4⟩
  have q1 : Is s.val (padList (y v).1) := by rw [e1, h4, h1, h3, ← s1]; exact p1
  have q2 : Is t.val (List.ofFn (n := 21) (y v).2) := by
    have := h.slice mask.val i2.val
    rwa [← e3, h5, hW, Nat.add_sub_cancel_left, h2, e, List.take_left' (tag_length _)] at this
  refine spec_mono (tag_spec coin s t (by have := hc.len; rw [coin_length] at this; scalar_tac) hc.red q1.red (by scalar_tac))
    fun r hr => is_iff.2 ⟨hr.1, ?_⟩
  rw [hr.2, hc.eq, q1.eq, q2.eq]
  exact Model.tagOf_eq _ g (coin_length g) (Model.getD_ofFn g) _ _

/-- A loop over the places of a list, from a on, that appends values at each turn. -/
theorem append_loop {α : Type} (l : List α) (G : α → List F)
    (body : Span × alloc.vec.Vec U16 → Result (ControlFlow (Span × alloc.vec.Vec U16) (alloc.vec.Vec U16))) (a b : Usize)
    (hb : b.val = a.val + l.length) (out : alloc.vec.Vec U16) {lo : List F} (ho : Is out.val lo)
    (hs : ∀ (i : Usize) it it' v lv (hk : i.val - a.val < l.length), a.val ≤ i.val → nextOf it = ok (some i, it') → Is v.val lv →
      lv.length + (G l[i.val - a.val]).length ≤ lo.length + (l.flatMap G).length →
      body (it, v) ⦃ r => ∃ v', r = cont (it', v') ∧ Is v'.val (lv ++ G l[i.val - a.val]) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨a, b⟩, out) ⦃ r => Is r.val (lo ++ l.flatMap G) ⦄ := by
  refine index_loop body (fun k v => a.val ≤ k ∧ Is v.val (lo ++ (l.take (k - a.val)).flatMap G)) _ a b out (by omega)
    ⟨le_rfl, by simpa using ho⟩ ?_ ?_
  · rintro i it it' v hi e ⟨a1, a2⟩
    have hk : i.val - a.val < l.length := by omega
    have e' : (l.take (i.val + 1 - a.val)).flatMap G = (l.take (i.val - a.val)).flatMap G ++ G l[i.val - a.val] := by
      rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, take_succ _ hk, List.flatMap_append, List.flatMap_singleton]
    refine spec_mono (hs i it it' v _ hk a1 e a2 ?_) fun r ⟨v', e1, e2⟩ => ⟨v', e1, by omega, by rwa [e', ← List.append_assoc]⟩
    have := ((List.take_sublist (i.val + 1 - a.val) l).flatMap G).length_le
    rw [e', List.length_append] at this
    rw [List.length_append]; omega
  · rintro it it' v e ⟨-, a2⟩
    exact spec_mono (hd it it' v e) fun r hr => ⟨v, hr, by rwa [List.take_of_length_le (by omega)] at a2⟩

theorem rows_at (hp : PlanOk st.plan) {u : ℕ} (h1 : 1 ≤ u) (hk : u - 1 < (rows st).length) : u = ((rows st)[u - 1]).val + 1 := by
  simp only [rows, List.getElem_finRange, Fin.val_cast]; omega

theorem tags_is (hp : PlanOk st.plan) (coin pairs : Slice U16) (out : alloc.vec.Vec U16) {g : (model st).Coin}
    {y : Pairs (model st)} {lo : List F} (hc : Is coin.val (List.ofFn (n := 246) g)) (h : Is pairs.val (pairsList y))
    (ho : Is out.val lo) (hl : lo.length + 21 * rowsOf st.plan ≤ Usize.max) :
    session.tags st coin pairs out ⦃ r => Is r.val (lo ++ (rows st).flatMap fun v => List.ofFn (n := 21) (tag g (y v))) ⦄ := by
  have big := usize_big
  have R := rows_le hp
  have lf : ((rows st).flatMap fun v => List.ofFn (n := 21) (tag g (y v))).length = 21 * rowsOf st.plan :=
    masks_length hp fun v => (0, tag g (y v))
  unfold session.tags session.tags_loop
  (try dsimp only); refine spec_bind (rows_call hp) ?_; rintro i hi
  step as ⟨i1, hi1⟩
  refine append_loop _ _ _ _ _ (by rw [rows_length hp]; scalar_tac) out ho ?_ ?_
  · intro u it it' v lv hk h1 e hv c
    unfold session.tags_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (tag_at_is hp coin pairs u _ (rows_at hp h1 hk) hc (Q := []) (by rwa [List.append_nil])) ?_; rintro a ha
    (try dsimp only); refine spec_bind (extend16 v _ (by rw [lf, tag_length] at c; rw [hv.len]; simp; omega)) ?_; rintro v1 e1
    exact ret ⟨_, rfl, e1 ▸ hv.append (by rw [to_slice_val]; exact ha)⟩
  · intro it it' v e
    unfold session.tags_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl

end Refine.Seed.Session.Proof
