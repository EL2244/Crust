import Refine.Freshet.Proof.Prepare.Label
import Refine.Freshet.Proof.Prepare.Values
/-! # Parts of the coordinator -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (sget vget vpush vto vfrom vrange less to_vec32 party_loop upto_succ owned_get fq_take fq_drop bytes_cut)

@[step] theorem note_spec (list : alloc.vec.Vec U8) (l : U8) (h : (nats list.val).Nodup) :
    coordinator.«name» list l ⦃ r => nats r.val = note (nats list.val) l.val ∧ (nats r.val).Nodup ⦄ := by
  have big := usize_big
  have len : (nats list.val).length ≤ (List.range 256).length := (List.subperm_of_subset h fun a ha => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact List.mem_range.2 (by scalar_tac)).length_le
  rw [nats_length, List.length_range] at len
  unfold coordinator.«name» note
  apply spec_bind (Refine.Nilas.place_of_spec _ l); rintro o ⟨h1, -⟩
  rw [deref_val] at h1
  rcases o with _ | j
  · have c := h1.1 rfl
    refine spec_mono (vpush list l (by omega)) fun r ⟨hr, _⟩ => ?_
    have e : nats r.val = nats list.val ++ [l.val] := by rw [hr, nats_append]; rfl
    rw [if_neg c, e]
    exact ⟨rfl, List.nodup_append.2 ⟨h, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun u => c (u ▸ ha)⟩⟩
  · exact (spec_ok _).2 ⟨(if_pos (not_not.1 (mt h1.2 nofun))).symm, h⟩
theorem AllRed.push {l : List (alloc.vec.Vec U32)} {v : alloc.vec.Vec U32} (h : AllRed l) (hv : Red v.val) : AllRed (l ++ [v]) :=
  fun w hw => (List.mem_append.1 hw).elim (h w) fun c => List.mem_singleton.1 c ▸ hv
@[step] theorem vectors_spec (h : GroupIs grp g) (rs : Strings) (count keep : Usize) (hk : keep.val ≤ count.val)
    (hc : 23 * count.val + 7 ≤ Usize.max) : coordinator.vectors grp rs count keep ⦃ S a b =>
      let v := vectors g (owned rs.val) count.val
      nats S.val = v.1 ∧ g.s.Rising v.1 ∧ AllRed a.val ∧ AllRed b.val ∧ rowsOf a.val = v.2.map (·.take keep.val) ∧
      rowsOf b.val = v.2.map (·.drop keep.val) ∧ Sized v.2 v.1.length count.val ⦄ := by
  have s2 := h.setting.ok.2
  have hn := h.setting.n
  have big := usize_big
  let F (l : ℕ) : Option (ℕ × Vals) :=
    if l ≤ (owned rs.val).length then (readVals (owned rs.val)[l - 1]! count.val).toOption.map (l, ·) else none
  unfold coordinator.vectors coordinator.vectors_loop
  step as ⟨e, he⟩
  refine party_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    ∃ L, L = (List.range' 1 k).filterMap F ∧ L.length ≤ k ∧ nats s.1.val = L.map (·.1) ∧ Refine.Nilas.Rising k (L.map (·.1)) ∧
      AllRed s.2.1.val ∧ AllRed s.2.2.val ∧ rowsOf s.2.1.val = L.map (·.2.take keep.val) ∧
      rowsOf s.2.2.val = L.map (·.2.drop keep.val) ∧ ∀ y ∈ L, y.2.length = count.val) _ g.s.n e _ (by omega)
    ⟨[], rfl, le_rfl, rfl, by simp [Refine.Nilas.Rising], by simp [AllRed], by simp [AllRed], rfl, rfl, by simp⟩ ?_ ?_
  · rintro l k it it' ⟨x, a, b⟩ hl hk' hn' ⟨L, eL, h0, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h3 h4 h5 h6
    have up : Refine.Nilas.Rising (k + 1) (L.map (·.1)) := ⟨h2.1, fun p hp => ⟨(h2.2 p hp).1, (h2.2 p hp).2.trans (by omega)⟩⟩
    have lo : (owned rs.val).length = rs.val.length := List.length_map _
    unfold coordinator.vectors_loop.body
    simp only [hn', bind_tc_ok, uncurry_apply_pair, lift]
    rw [upto_succ, List.filterMap_append, ← eL]
    split
    swap
    · have c : F (k + 1) = none := if_neg (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, L, by simp [c], by omega, h1, up, h3, h4, h5, h6, h7⟩
    have lt : k < rs.val.length := by scalar_tac
    have c : F (k + 1) = (readVals (bytes (rs.val[k]!).val) count.val).toOption.map (k + 1, ·) := by
      simp only [F, lo, if_pos (show k + 1 ≤ _ from lt), Nat.add_sub_cancel, owned_get]
    obtain ⟨j, ej, hj⟩ := less l hl
    simp only [ej, sget rs hj lt, bind_tc_ok]
    apply spec_bind (Refine.RangeKeys.get_values_spec _ count hc)
    rw [deref_val]
    rintro (row | z) hr
    swap
    · rw [readVals, show unpack _ _ = _ from hr] at c
      exact (spec_ok _).2 ⟨_, rfl, L, by simp [c, Except.toOption, Except.mapError], by omega, h1, up, h3, h4, h5, h6, h7⟩
    rw [readVals, hr.1] at c
    have cl : (UScalar.cast .U32 l).val = k + 1 := by scalar_tac
    have l1 : x.val.length = L.length := by simpa using congrArg List.length h1
    have l2 : a.val.length = L.length := by simpa [rowsOf] using congrArg List.length h5
    have l3 : b.val.length = L.length := by simpa [rowsOf] using congrArg List.length h6
    have l4 := hr.2.2
    dsimp only
    apply spec_bind (vpush x _ (by omega)); rintro x1 ⟨b1, -⟩
    apply spec_bind (vto row keep (by omega)); rintro s1 ⟨t1, -⟩
    apply spec_bind (to_vec32 s1); intro v1 u1
    apply spec_bind (vpush a v1 (by omega)); rintro a1 ⟨b2, -⟩
    apply spec_bind (vfrom row keep (by omega)); rintro s2 ⟨t2, -⟩
    apply spec_bind (to_vec32 s2); intro v2 u2
    apply spec_bind (vpush b v2 (by omega)); rintro c1 ⟨b3, -⟩
    refine (spec_ok _).2 ⟨_, rfl, L ++ [(k + 1, fq row.val)], by simp [c, Except.toOption, Except.mapError], by simp; omega, ?_, ?_,
      b2 ▸ AllRed.push h3 (by rw [u1, t1]; exact hr.2.1.take _), b3 ▸ AllRed.push h4 (by rw [u2, t2]; exact hr.2.1.drop _), ?_, ?_,
      fun y hy => (List.mem_append.1 hy).elim (h7 y) fun z => by rw [List.mem_singleton.1 z]; simpa using l4⟩
    · rw [b1, nats_append, h1, List.map_append]; simp [nats, cl]
    · rw [List.map_append]
      refine ⟨List.pairwise_append.2 ⟨h2.1, by simp, fun p hp y hy => ?_⟩, fun p hp => ?_⟩
      · have := (h2.2 p hp).2; simp at hy; omega
      · exact (List.mem_append.1 hp).elim (up.2 p) fun z => by simp at z; omega
    · rw [b2, List.map_append, ← h5]; simp [rowsOf, u1, t1, fq_take]
    · rw [b3, List.map_append, ← h6]; simp [rowsOf, u2, t2, fq_drop]
  · rintro it it' ⟨x, a, b⟩ hn' ⟨L, eL, -, h1, h2, h3, h4, h5, h6, h7⟩
    unfold coordinator.vectors_loop.body
    simp only [hn', bind_tc_ok, uncurry_apply_pair]
    have ev : vectors g (owned rs.val) count.val = (L.map (·.1), L.map (·.2)) := by rw [eL]; exact List.unzip_eq_map
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [ev, List.map_map, List.length_map]
    refine ⟨h1, h2, h3, h4, h5, h6, List.length_map _, fun r hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exact h7 y hy
variable {x : coordinator.Counted}
/-- A counted dealer has a front and a back of full length. -/
theorem counted_parts (hx : (countedOf x).Ok g) {i : U8} (hi : i.val ∈ (countedOf x).dealers) :
    (∃ j : Usize, (UScalar.cast .Usize i - 1#usize : Result Usize) = ok j ∧ j.val = i.val - 1) ∧
    i.val - 1 < x.dealt.fronts.val.length ∧ i.val - 1 < x.dealt.backs.val.length ∧
    (x.dealt.fronts.val[i.val - 1]!).val.length = (shapeOf x.dealt.shape).frontLen g ∧
    (x.dealt.backs.val[i.val - 1]!).val.length = (shapeOf x.dealt.shape).listedAt g ((shapeOf x.dealt.shape).lots g) := by
  obtain ⟨⟨-, -, -, -, f1, f2, -, f3⟩, r, -, f4, -⟩ := hx
  have := r.2 _ hi
  have := f3 _ (f4 _ hi)
  simp only [countedOf, checkingOf, owned_get, bytes_length] at this
  simp only [countedOf, checkingOf, owned, List.length_map] at f1 f2
  exact ⟨less _ (by simp; omega), by omega, by omega, this⟩
theorem Shape.body_next (sh : Shape) (g : Group) {a : ℕ} (ha : a < sh.lots g) :
    sh.bodyAt g (a + 1) = sh.bodyAt g a + (if a < sh.keyLots then 4416 else 192 * g.s.bits) ∧
      sh.bodyAt g (a + 1) ≤ sh.listedAt g (sh.lots g) := by
  have hl : sh.keyLots ≤ sh.lots g := by unfold Shape.lots; omega
  have := Nat.mul_le_mul_left (192 * g.s.bits) (show a + 1 - sh.keyLots ≤ sh.lots g - sh.keyLots by omega)
  refine ⟨?_, ?_⟩
  · unfold Shape.bodyAt
    split_ifs
    · omega
    · omega
    · rw [show a + 1 - sh.keyLots = 0 by omega]; omega
    · rw [show a + 1 - sh.keyLots = a - sh.keyLots + 1 by omega, Nat.mul_succ]; omega
  · unfold Shape.listedAt Shape.bodyAt
    split_ifs <;> omega
@[step] theorem body_spec (hw : Wide) (h : GroupIs grp g) (hx : (countedOf x).Ok g) (i : U8) (a : Usize) (hi : i.val ∈ (countedOf x).dealers)
    (ha : a.val < (countedOf x).dealt.shape.lots g) : x.body grp i a ⦃ r => bytes r.val = (countedOf x).body g i.val a.val ∧
      r.val.length = if a.val < (countedOf x).dealt.shape.keyLots then 4416 else 192 * g.s.bits ⦄ := by
  have w := max_eq hw
  have fit : (shapeOf x.dealt.shape).Fits g := hx.1.1
  have z := fit.sizes h.setting.ok
  obtain ⟨⟨j, ej, hj⟩, -, l1, -, l2⟩ := counted_parts hx hi
  change a.val < (shapeOf x.dealt.shape).lots g at ha
  obtain ⟨n1, n2⟩ := Shape.body_next _ g ha
  unfold coordinator.Counted.body
  simp only [lift, bind_tc_ok, ej, vget _ hj l1]
  step with body_at_spec hw h fit a ha.le as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with body_at_spec hw h fit c (by omega) as ⟨d, hd⟩
  rw [hc] at hd
  refine spec_mono (vrange _ b d _ (by rw [hd, hb]; exact n1) (by omega)) fun r ⟨r1, r2⟩ => ⟨?_, r2⟩
  rw [r1, bytes_cut, hb, Counted.body]
  simp only [countedOf, checkingOf, owned_get]
  rw [n1, Nat.add_sub_cancel_left]
  congr
@[step] theorem digests_spec (hw : Wide) (h : GroupIs grp g) (hx : (countedOf x).Ok g) (i : U8) (hi : i.val ∈ (countedOf x).dealers) :
    x.digests i ⦃ r => bytes r.val = (countedOf x).digests g i.val ∧ r.val.length = 64 * (countedOf x).dealt.shape.keyLots ⦄ := by
  have w := max_eq hw
  have fit : (shapeOf x.dealt.shape).Fits g := hx.1.1
  have z := fit.sizes h.setting.ok
  obtain ⟨⟨j, ej, hj⟩, l1, -, l2, -⟩ := counted_parts hx hi
  unfold coordinator.Counted.digests Counted.digests
  simp only [lift, bind_tc_ok, ej, vget _ hj l1, countedOf, checkingOf, owned_get]
  generalize x.dealt.fronts.val[i.val - 1]! = front at l2
  unfold Shape.frontLen at l2
  step with key_lots_spec hw h fit as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have ed : d.val = g.headerLen + 7219 := by scalar_tac
  refine spec_mono (vfrom front d (by omega)) fun r ⟨r1, r2⟩ => ⟨by rw [r1, bytes_drop, ed], by omega⟩
@[step] theorem opening_spec [X : Ext] (U : At X O grp g) (hx : (countedOf x).Ok g) (i : U8) (a : Usize) (master : Slice U8)
    (hi : i.val ∈ (countedOf x).dealers) (hk : (countedOf x).dealt.shape.keyLots ≤ a.val) (ha : a.val < (countedOf x).dealt.shape.lots g)
    (hm : Short master.val) : x.opening grp i a master ⦃ r => bytes r.val = (countedOf x).opening O g i.val a.val (bytes master.val) ⦄ := by
  have w := max_eq U.wide
  have fit : (shapeOf x.dealt.shape).Fits g := hx.1.1
  obtain ⟨⟨j, ej, hj⟩, -, l1, -, l2⟩ := counted_parts hx hi
  change a.val < (shapeOf x.dealt.shape).lots g at ha
  change (shapeOf x.dealt.shape).keyLots ≤ a.val at hk
  have b1 := (fit.back_lt U.group.setting.ok ha.le).2
  have b2 : (shapeOf x.dealt.shape).listedAt g a.val + 48 ≤ (shapeOf x.dealt.shape).listedAt g ((shapeOf x.dealt.shape).lots g) := by
    unfold Shape.listedAt; omega
  have := opening_len
  unfold coordinator.Counted.opening Counted.opening
  simp only [lift, bind_tc_ok, ej, vget _ hj l1, countedOf, checkingOf, owned_get]
  step with listed_at_spec U.wide U.group fit a ha.le hk as ⟨b, hb⟩
  step as ⟨c, hc⟩
  apply spec_bind (vrange _ b c 48 (by omega) (by omega)); rintro s ⟨s1, s2⟩
  refine spec_mono (label_listed_spec U.runs U.wide _ i a master s hm s2) fun r hr => ?_
  rw [hr, s1, bytes_cut, hb]

end Refine.Freshet.Prepare
