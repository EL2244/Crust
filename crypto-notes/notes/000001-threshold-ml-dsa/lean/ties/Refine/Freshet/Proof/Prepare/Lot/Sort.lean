import Refine.Freshet.Proof.Prepare.Label
import Refine.RangeKeys.Proof.Form
/-! # lot.rs: the sorting of lots -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (shuffled_perm get_set! filter_range_succ filter_range_le list_ext! nats_get fq_get val_cast vidx sidx vfrom vpush
  vmut upto_ext push_loop)
open Refine.RangeKeys.Spec (shuffled)

/-- Each block of e places holds one place that the test takes. -/
theorem count_kept (c : ℕ → ℕ) {e : ℕ} (he : 0 < e) (p : ℕ → Bool) (hp : ∀ a, p a = true ↔ a % e = c (a / e) % e) (k : ℕ) :
    ((List.range (k * e)).filter p).length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    congr 1
    rw [List.filter_congr (q := (· == c k % e)) fun a ha => ?_, ← List.countP_eq_length_filter, ← List.count_eq_countP,
      List.count_range, if_pos (Nat.mod_lt _ he)]
    have := List.mem_range.1 ha
    rw [Bool.eq_iff_iff, Function.comp, hp, beq_iff_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div he,
      Nat.div_eq_of_lt this, Nat.add_zero]

theorem sort_ok (_h : sh.Fits g) (_hs : g.s.Ok) (deal : Bytes) (i : ℕ) : (sort O g sh deal i).Ok g sh := by
  simp only [sort, Sorted.Ok]
  generalize valsG O "freshet/spares" (deal ++ le 1 i) 0 (sh.keys + (sh.kept g + sh.spareNonces)) = d
  have p := (shuffled_perm (List.range (sh.kept g + sh.spareNonces)) (fun j => d[sh.keys + j]!.val)
    (j := sh.kept g + sh.spareNonces) (by simp)).map (sh.keyLots + ·)
  generalize (shuffled (List.range (sh.kept g + sh.spareNonces)) (fun j => d[sh.keys + j]!.val)
    (sh.kept g + sh.spareNonces)).map (sh.keyLots + ·) = S at *
  have hl : S.length = sh.kept g + sh.spareNonces := by simpa using p.length_eq
  have hm : ∀ a ∈ S, sh.keyLots ≤ a ∧ a < sh.lots g := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (p.mem_iff.1 ha)
    have := List.mem_range.1 hc
    unfold Shape.lots; omega
  let P (a : ℕ) := decide (a % (1 + sh.spareKeys) = d[a / (1 + sh.spareKeys)]!.val % (1 + sh.spareKeys))
  have e1 := count_kept (fun k => d[k]!.val) (e := 1 + sh.spareKeys) (by omega) P (fun _ => decide_eq_true_iff) sh.keys
  have e2 := List.length_eq_length_filter_add (l := List.range sh.keyLots) P
  rw [List.length_range, show sh.keyLots = sh.keys * (1 + sh.spareKeys) from rfl, e1] at e2
  rw [← show sh.keyLots = sh.keys * (1 + sh.spareKeys) from rfl] at e1
  simp only [decide_not]
  generalize hF : List.filter (fun a => !P a) (List.range sh.keyLots) = F
  have e3 : F.length = sh.keys * sh.spareKeys := by
    rw [← hF]; rw [Nat.mul_add] at e2; unfold Shape.keyLots; rw [Nat.mul_add]; omega
  refine ⟨e1, ?_, by simp [hl], fun a ha => List.mem_range.1 (List.mem_filter.1 ha).1, fun a ha => ?_, fun a ha => ?_⟩
  · rw [List.length_append, e3, List.length_take, hl, Shape.spares]; omega
  · rw [List.take_left' e3, ← hF] at ha
    exact List.mem_range.1 (List.mem_filter.1 ha).1
  · rw [List.drop_left' e3, List.take_append_drop] at ha
    exact hm a ha

theorem lot_shuffle_spec (draws : Slice U32) (all : Usize) (d : ℕ → ℕ) (hl : all.val ≤ draws.val.length)
    (hd : ∀ j < all.val, (draws.val[j]!).val = d j) :
    lot.shuffle draws all ⦃ r => nats r.val = shuffled (List.range all.val) d all.val ⦄ := by
  unfold lot.shuffle lot.shuffle_loop
  step as ⟨order, ho⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = shuffled (List.range all.val) d k) _ 0#usize all order
    (by simp) ho ?_ ?_
  · intro j it it' o hj hn h1
    have l1 : o.val.length = all.val := by
      rw [← nats_length, h1, (shuffled_perm _ d (by simp; omega)).length_eq, List.length_range]
    unfold lot.shuffle_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step with sidx as ⟨u, hu⟩
    have eu : u.val = d j.val := by rw [← hd _ hj, hu]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have ew : w.val = d j.val % (all.val - j.val) := by rw [hw, he, ← eu]; simp
    have lw : w.val < all.val - j.val := ew ▸ Nat.mod_lt _ (by omega)
    step as ⟨r, hr⟩
    have sv : o.slice.val = o.val := rfl
    apply spec_bind (core.slice.Slice.swap_spec o.slice j r (by rw [Slice.length, sv]; omega) (by rw [Slice.length, sv]; omega))
    rintro s ⟨s1, s2, s3, s4⟩
    rw [sv] at s2 s3 s4
    have ls : s.val.length = all.val := s1.trans l1
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [shuffled, ← h1, List.length_range, ← ew, ← hr, vec_mk_val]
    refine list_ext! (by simp [ls, l1]) fun x _ => ?_
    rw [get_set! _ _ _ _ (by simp; omega), get_set! _ _ _ _ (by simp; omega), nats_get, nats_get, nats_get, nats_get]
    split_ifs with c1 c2
    · rw [c1, s2]
    · rw [c2, s3]
    · rw [s4 x c1 c2]
  · intro it it' o hn h
    unfold lot.shuffle_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem split_keys (n each : Usize) (draws : alloc.vec.Vec U32) (p : ℕ → Bool) (he : 0 < each.val)
    (hl : ∀ a < n.val, a / each.val < draws.val.length)
    (hp : ∀ a, p a = true ↔ a % each.val = (draws.val[a / each.val]!).val % each.val) :
    lot.sort_loop0 ⟨0#usize, n⟩ each draws (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new Usize) ⦃ u v =>
      nats u.val = (List.range n.val).filter p ∧ nats v.val = (List.range n.val).filter (!p ·) ⦄ := by
  unfold lot.sort_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize) =>
    nats s.1.val = (List.range k).filter p ∧ nats s.2.val = (List.range k).filter (!p ·)) _ 0#usize n _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro a it it' ⟨u, v⟩ ha hn ⟨hu, hv⟩
    dsimp only at hu hv
    have l1 : u.val.length ≤ a.val := by rw [← nats_length, hu]; exact filter_range_le _ _
    have l2 : v.val.length ≤ a.val := by rw [← nats_length, hv]; exact filter_range_le _ _
    unfold lot.sort_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have lj : j.val < draws.val.length := hj ▸ hl _ ha
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    have ez : z.val = (draws.val[a.val / each.val]!).val % each.val := by rw [hz, hy, hj]; simp
    split
    · have c : p a.val = true := (hp _).2 (by scalar_tac)
      step with vpush as ⟨s, hs, _⟩
      exact ⟨_, rfl, by rw [filter_range_succ, ← hu, hs]; simp [c, nats], by rw [filter_range_succ, ← hv]; simp [c]⟩
    · have c : ¬ p a.val = true := fun c => by have := (hp _).1 c; scalar_tac
      step with vpush as ⟨s, hs, _⟩
      exact ⟨_, rfl, by rw [filter_range_succ, ← hu]; simp [c], by rw [filter_range_succ, ← hv, hs]; simp [c, nats]⟩
  · rintro it it' ⟨u, v⟩ hn hs
    unfold lot.sort_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

theorem split_nonces (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (m : Usize)
    (order sp : alloc.vec.Vec Usize) (lo : order.val.length = m.val) (ho : ∀ a ∈ order.val, a.val < 2 ^ 20) (hm : m.val < 2 ^ 20)
    (hs : sp.val.length < 2 ^ 20) :
    lot.sort_loop1 ⟨0#usize, m⟩ x.note x.first x.views x.span x.spare_nonces x.spare_keys x.attempt order sp (alloc.vec.Vec.new Usize)
      ⦃ u v => let S := (nats order.val).map ((shapeOf x).keyLots + ·)
        nats u.val = nats sp.val ++ S.take x.spare_nonces.val ∧ nats v.val = S.drop x.spare_nonces.val ⦄ := by
  unfold lot.sort_loop1
  obtain ⟨-, -, -, -, -, -, -, k1, -⟩ := hx.sizes h.setting.ok
  have big := usize_big
  let S := (nats order.val).map ((shapeOf x).keyLots + ·)
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize) =>
    nats s.1.val = nats sp.val ++ (S.take k).take x.spare_nonces.val ∧ nats s.2.val = (S.take k).drop x.spare_nonces.val) _
    0#usize m _ (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro j it it' ⟨a, b⟩ hj hn ⟨ha, hb⟩
    dsimp only at ha hb
    have lt : (S.take j.val).length = j.val := by simp [S, lo]; omega
    have la : a.val.length ≤ sp.val.length + j.val := by
      rw [← nats_length, ha, List.length_append, nats_length, List.length_take, lt]; omega
    have lb : b.val.length ≤ j.val := by rw [← nats_length, hb, List.length_drop, lt]; omega
    have bj := ho _ (Refine.QuorumLock.get_mem (show j.val < order.val.length by omega))
    have et : S.take (j.val + 1) = S.take j.val ++ [(shapeOf x).keyLots + (order.val[j.val]!).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [S, lo]; omega), getElem!_pos order.val _ (by omega)]; simp [S, nats]
    unfold lot.sort_loop1.body
    dsimp only
    simp only [hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    all_goals
      rename_i c
      apply spec_bind (key_lots_spec hw h hx)
      intro k hk
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      simp only [et, hs', nats_append, ha, hb]
      rw [List.take_append, List.drop_append, lt]
    · have c' : j.val < x.spare_nonces.val := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, x.spare_nonces.val - j.val = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      simp [he, nats, hz, hk, hy]
    · have c' : x.spare_nonces.val - j.val = 0 := by scalar_tac
      simp [c', nats, hz, hk, hy]
  · rintro it it' ⟨a, b⟩ hn hs
    unfold lot.sort_loop1.body
    dsimp only
    simp only [hn, bind_tc_ok]
    rw [List.take_of_length_le (l := S) (by simp [S, lo])] at hs
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem place_spec (hw : Wide) (h : GroupIs grp g) (hf : sh.Fits g) (sorted : Slice lot.Sorted) (P : Slice U8) (v j : Usize)
    (hs : SortedFor g (sorted.val.map sortedOf) sh (nats P.val)) (hP : nats P.val ⊆ g.s.parties) (hv : v.val < sh.nonces g P.val.length)
    (hj : j.val ≤ g.s.f) : lot.place grp sorted P v j ⦃ i a => (i.val, a.val) = place g (sorted.val.map sortedOf) (nats P.val) v.val j.val ∧
      i.val ∈ nats P.val ∧ sh.keyLots ≤ a.val ∧ a.val < sh.lots g ⦄ := by
  obtain ⟨-, v1, -⟩ := hf.sizes h.setting.ok
  obtain ⟨-, f1, -⟩ := h.setting.ok.sizes
  have w := max_eq hw
  have ef := h.setting.f
  obtain ⟨v2, v3⟩ := lt_min_iff.1 hv
  have lt : v.val * (g.s.f + 1) + j.val < P.val.length * sh.kept g := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.succ_le_of_lt v3)
    rw [Nat.succ_mul] at this; omega
  have p : 0 < P.val.length := Nat.pos_of_ne_zero fun c => by simp [c] at lt
  have : v.val * (g.s.f + 1) ≤ 16384 * 43 := Nat.mul_le_mul (by omega) (by omega)
  unfold lot.place
  step as ⟨i, hi⟩
  rw [ef] at hi
  step as ⟨i1, h1⟩
  step as ⟨y, hy⟩
  rw [h1, hi] at hy
  step as ⟨i3, h3⟩
  have e3 : i3.val = y.val % P.val.length := by simpa using h3
  have l3 : i3.val < P.val.length := e3 ▸ Nat.mod_lt _ p
  step with sidx as ⟨d, hd⟩
  have md : d.val ∈ nats P.val := by rw [hd]; exact List.mem_map_of_mem (Refine.QuorumLock.get_mem l3)
  obtain ⟨d1, d2⟩ := mem_parties.1 (hP md)
  simp only [lift, bind_tc_ok]
  have ec : (UScalar.cast .Usize d).val = d.val := by simp
  step as ⟨i5, h5⟩
  have l5 : i5.val < sorted.val.length := by have := hs.1; rw [List.length_map] at this; omega
  step with Slice.index_usize_spec as ⟨s, e⟩
  have es : (sorted.val.map sortedOf)[d.val - 1]! = sortedOf s := by
    rw [← ec, ← h5, getElem!_pos (List.map _ _) _ (by simpa using l5), List.getElem_map, e]
  obtain ⟨-, -, k1, -, -, k2⟩ := es ▸ hs.2 _ md
  have k1 : s.kept.val.length = sh.kept g := by simpa [sortedOf] using k1
  step as ⟨i7, h7⟩
  have e7 : i7.val = y.val / P.val.length := by simpa using h7
  have l7 : i7.val < s.kept.val.length := by rw [e7, k1, hy]; exact Nat.div_lt_of_lt_mul lt
  step as ⟨a, ha⟩
  refine ⟨?_, md, k2 _ (List.mem_append_right _ ?_)⟩
  · simp only [place, nats_length, ← hy, ← e3, ← e7, nats_get, ← hd, es, sortedOf, ← ha]
  · rw [ha]; exact List.mem_map_of_mem (Refine.QuorumLock.get_mem l7)

variable [X : Ext]
@[step] theorem sort_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (deal : A64) (i : U8) :
    lot.sort grp x deal i ⦃ r => sortedOf r = sort O g (shapeOf x) (bytes deal.val) i.val ⦄ := by
  unfold lot.sort
  obtain ⟨-, -, -, -, -, k1, -, k3, -, k2, -⟩ := hx.sizes U.group.setting.ok
  have s1 : x.spare_nonces.val < 1024 := hx.2.2.2.1
  have s2 : x.spare_keys.val < 1024 := hx.2.2.2.2
  have big := usize_big
  step with kept_spec U.wide U.group hx as ⟨kp, hkp⟩
  step as ⟨m, hm⟩
  step as ⟨each, he⟩
  step with keys_spec U.wide U.group hx as ⟨k, hk⟩
  step as ⟨n, hn⟩
  step with label_spares_spec U.runs U.wide as ⟨draws, d1, d2, d3⟩
  step with keys_spec U.wide U.group hx as ⟨k', hk'⟩
  step with vfrom as ⟨s, e1, e2⟩
  have dv : ∀ j : ℕ, ((valsG O "freshet/spares" (bytes deal.val ++ le 1 i.val) 0 n.val)[j]!).val = (draws.val[j]!).val :=
    fun j => by rw [← d3, fq_get, val_cast (d1.get j)]
  step with lot_shuffle_spec s m (fun j => ((valsG O "freshet/spares" (bytes deal.val ++ le 1 i.val) 0 n.val)[k.val + j]!).val)
    (by omega) (fun j _ => by rw [dv, e1, Refine.RangeKeys.drop_get!, hk', hk]) as ⟨order, ho⟩
  have po := ho ▸ shuffled_perm (List.range m.val) _ (j := m.val) (by simp)
  have lo : order.val.length = m.val := by simpa using po.length_eq
  step with key_lots_spec U.wide U.group hx as ⟨ks, hks⟩
  have ek : ks.val = each.val * k.val := by rw [hks, hk, he, Nat.mul_comm]; rfl
  step with split_keys ks each draws (fun a => decide (a % each.val = (draws.val[a / each.val]!).val % each.val)) (by omega)
    (fun a ha => by have := Nat.div_lt_of_lt_mul (ek ▸ ha); omega) (fun _ => decide_eq_true_iff) as ⟨u, v, hu, hv⟩
  have lv : v.val.length ≤ ks.val := by rw [← nats_length, hv]; exact filter_range_le _ _
  step with split_nonces U.wide U.group hx m order v lo (fun a ha => by
    have := List.mem_range.1 (po.subset (List.mem_map_of_mem ha)); omega) (by omega) (by omega) as ⟨a, b, ha, hb⟩
  simp only [sortedOf, sort, ha, hb, hu, hv, ho, decide_not]
  rw [show (shapeOf x).spareNonces = x.spare_nonces.val from rfl, show (shapeOf x).spareKeys = x.spare_keys.val from rfl,
    ← hks, ← hkp, ← hm, ← hk, ← hn, ← he]
  simp only [dv]

@[step] theorem sort_all_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (d : A64) (S : Slice U8)
    (hS : nats S.val ⊆ g.s.parties) : lot.sort_all grp x d S ⦃ r =>
      r.val.map sortedOf = sortAll O g (shapeOf x) (bytes d.val) (nats S.val) ∧
      SortedFor g (r.val.map sortedOf) (shapeOf x) (nats S.val) ⦄ := by
  unfold lot.sort_all lot.sort_all_loop0 lot.sort_all_loop1
  have hn := U.group.setting.n
  have big := usize_big
  have n1 := U.group.setting.ok.2
  let I (k : ℕ) (o : alloc.vec.Vec lot.Sorted) : Prop := o.val.length = g.s.n ∧ ∀ l, 1 ≤ l → l ≤ g.s.n →
    (o.val.map sortedOf)[l - 1]! = if l ∈ (nats S.val).take k then sort O g (shapeOf x) (bytes d.val) l else default
  apply spec_bind (index_loop _ (fun k (o : alloc.vec.Vec lot.Sorted) => o.val.map sortedOf = .replicate k default) (I 0)
    0#usize grp.setting.n _ (by simp) rfl ?_ ?_)
  rotate_left
  · intro j it it' o hj hn' ho
    have : o.val.length = j.val := by simpa using congrArg List.length ho
    unfold lot.sort_all_loop0.body
    dsimp only
    simp only [hn', bind_tc_ok]
    step with vpush as ⟨o', h1, _⟩
    exact ⟨_, rfl, by rw [h1, List.map_append, ho, List.replicate_succ']; rfl⟩
  · intro it it' o hn' ho
    unfold lot.sort_all_loop0.body
    dsimp only
    simp only [hn', bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, by simpa [hn] using congrArg List.length ho, fun l _ _ => ?_⟩
    rw [ho, getElem!_pos (List.replicate _ _) _ (by simp; omega)]; simp
  intro o ho
  refine index_loop _ I _ 0#usize S.len o (by simp) ho ?_ ?_
  · rintro j it it' o hj hn' ⟨l1, l2⟩
    have hj' : j.val < S.val.length := by simpa using hj
    obtain ⟨d1, d2⟩ := mem_parties.1 (hS (List.mem_map_of_mem (Refine.QuorumLock.get_mem hj')))
    unfold lot.sort_all_loop1.body
    dsimp only
    simp only [hn', bind_tc_ok]
    step as ⟨i, hi⟩
    apply spec_bind (sort_spec U hx d i)
    intro s hs
    step as ⟨i', hi'⟩
    simp only [lift, bind_tc_ok]
    have ec : (UScalar.cast .Usize i').val = i.val := by simp [hi, hi']
    rw [← hi] at d1 d2
    step as ⟨k, hk⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, l1], fun l a b => ?_⟩
    have et : (nats S.val).take (j.val + 1) = (nats S.val).take j.val ++ [i.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj')]; simp [nats, hi, hj']
    rw [hb, alloc.vec.Vec.set_val_eq, List.map_set, get_set! _ _ _ _ (by simp; omega), l2 l a b, et, hs]
    by_cases c : l = i.val
    · rw [if_pos (by omega), if_pos (by simp [c]), c]
    · rw [if_neg (by omega)]; simp [c]
  · rintro it it' o hn' ⟨l1, l2⟩
    unfold lot.sort_all_loop1.body
    dsimp only
    simp only [hn', bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at l2
    refine (WP.spec_ok _).2 ⟨_, rfl, upto_ext (by simpa using l1) l2, by simpa using l1, fun i hi => ?_⟩
    obtain ⟨d1, d2⟩ := mem_parties.1 (hS hi)
    rw [l2 i d1 d2, if_pos hi]
    exact sort_ok hx U.group.setting.ok _ _

end Refine.Freshet.Prepare
