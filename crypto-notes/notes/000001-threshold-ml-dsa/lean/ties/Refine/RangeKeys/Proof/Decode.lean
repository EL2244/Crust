import Refine.RangeKeys.Proof.DecodeSolve
import Refine.RangeKeys.Proof.DecodeMath
/-! # decode.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow Refine.Mldsa

@[step] theorem at_zero_spec (x : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (count : Usize) (hx : Red x.val)
    (hr : AllRed rows.val) (h1 : 1 ≤ count.val) (h64 : count.val ≤ 64) (hc : count.val ≤ x.val.length)
    (hc' : count.val ≤ rows.val.length) (hn : ∀ j < count.val, (rows.val[j]!).val.length = (rows.val[0]!).val.length) :
    decode.at_zero x rows count ⦃ r => Red r.val ∧ r.val.length = (rows.val[0]!).val.length ∧
      fq r.val = atZero (fq x.val) (rowsOf rows.val) count.val ⦄ := by
  unfold decode.at_zero
  step as ⟨s, hs, _⟩
  have hs' : s.val = x.val.take count.val := by simpa [List.slice] using hs
  apply spec_bind (lagrange_spec s 0#u32 (hs' ▸ hx.take _) (by decide))
  rintro w ⟨w0, w1⟩
  have lw : w.val.length = count.val := by simpa [hs', hc] using congrArg List.length w1
  step as ⟨v, hv⟩
  have hv' : v = rows.val[0]! := by rw [hv, getElem!_pos rows.val 0 (by omega)]
  refine spec_mono (blend_spec rows _ 0#usize v.len hr (by simpa using w0) (by simp; omega) (by simp; omega)
    fun j hj => by simp only [deref_val, lw] at hj; rw [hn j hj, ← hv']; simp) ?_
  rintro r ⟨r0, r1⟩
  have e : fq r.val = atZero (fq x.val) (rowsOf rows.val) count.val := by
    rw [r1, atZero, deref_val, w1, hs', fq_take, rowsOf_get, ← hv']; simp
  exact ⟨r0, by simpa only [atZero, blend, rowsOf_get, fq_length, List.length_map, List.length_range]
    using congrArg List.length e, e⟩

@[step] theorem solve_spec (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (m : Usize) (hr : AllRed rows.val)
    (hl : ∀ r ∈ rows.val, r.val.length = m.val + 1) :
    decode.solve rows m ⦃ r => Red r.val ∧ fq r.val = solve (rowsOf rows.val) m.val ⦄ :=
  solve_core rows m fun v h => ⟨hr v h, hl v h⟩

theorem to_vec32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl) fun _ h => by rw [h]; rfl

theorem locator_spec (x y : Slice U32) (f e : Usize) (hx : Red x.val) (hy : Red y.val) (hl : y.val.length = x.val.length)
    (h : e.val + f.val ≤ 1000) :
    decode.locator x y f e ⦃ r => Red r.val ∧ fq r.val = locator (fq x.val) (fq y.val) f.val e.val ⦄ := by
  unfold decode.locator decode.locator_loop
  apply spec_bind (map_loop _ (fun v : alloc.vec.Vec U32 => fq v.val) (fun v => Red v.val ∧ v.val.length = 2 * e.val + f.val + 1 + 1)
    (fun j => equation (fq x.val)[j]! (fq y.val)[j]! f.val e.val) x.len _ (by simp) ?_ ?_)
  · rintro rows ⟨e1, p1⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    have em : m.val = 2 * e.val + f.val + 1 := by omega
    apply spec_bind (solve_core rows m (em ▸ p1))
    rintro v ⟨v0, v1⟩
    have lv : v.val.length = m.val := by simpa [solve] using congrArg List.length v1
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs, _⟩
    apply spec_bind (to_vec32 s)
    intro o ho
    have : o.val.length < Usize.max := by rw [ho, hs]; simp; scalar_tac
    step as ⟨r, hr⟩
    refine ⟨hr ▸ Red.append (ho ▸ hs ▸ v0.drop _) (by simp [Red]), ?_⟩
    have er : rowsOf rows.val = List.zipWith (equation · · f.val e.val) (fq x.val) (fq y.val) := by
      rw [zipWith_eq_range _ _ _ (by simp [hl])]; simpa [rowsOf] using e1
    rw [hr, fq_append, ho, hs, fq_drop, v1, er, em, locator, hd, hc]
    rfl
  · intro i it it' o hi en hl' _ _
    unfold decode.locator_loop.body
    simp only [en, bind_tc_ok]
    have hi' : i.val < x.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by simp at hl'; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' : a = x.val[i.val]! := by rw [ha, getElem!_pos x.val i.val hi']
    have hb' : b = y.val[i.val]! := by rw [hb, getElem!_pos y.val i.val (by omega)]
    apply spec_bind (equation_spec a b f e (ha' ▸ hx.get _) (hb' ▸ hy.get _) h)
    rintro v ⟨v0, v1⟩
    step as ⟨o', ho'⟩
    refine ⟨v, o', rfl, ho', by rw [fq_get, fq_get, ← ha', ← hb', v1], v0, ?_⟩
    have := congrArg List.length v1
    simp [equation] at this; omega
  · intro it it' o en
    unfold decode.locator_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem mem_nats {ty : UScalarTy} {l : List (UScalar ty)} {k : UScalar ty} (h : k ∈ l) : k.val ∈ nats l :=
  List.mem_map_of_mem h

@[step] theorem agreeing_spec (x y : Slice U32) (f : Usize) (hx : Red x.val) (hy : Red y.val) (hd : (fq x.val).Nodup)
    (hl : y.val.length = x.val.length) (hn : x.val.length ≤ 128) (hf : f.val ≤ 63) :
    decode.agreeing x y f ⦃ r => r.map (fun v => nats v.val) = agreeing (fq x.val) (fq y.val) f.val ⦄ := by
  unfold decode.agreeing
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 (by rw [agreeing, if_pos (.inl (by simp; scalar_tac))]; rfl)
  rename_i c
  have c' : 2 * f.val + 1 ≤ x.val.length := by scalar_tac
  apply spec_bind (every_spec x.len)
  intro v hv
  have lv : v.val.length = x.val.length := by simpa using congrArg List.length hv
  apply spec_bind (on_curve_spec x y f _ hx hy hl hf (by simp; omega) fun k hk => by
    simpa [hv] using mem_nats (by simpa using hk : k ∈ v.val))
  intro u hu
  simp only [deref_val, hv, Slice.len_val] at hu
  step as ⟨a', ha'⟩
  step as ⟨b', hb'⟩
  have lu : u.val.length = (onCurve (fq x.val) (fq y.val) f.val (List.range x.val.length)).length := by rw [← hu]; simp
  refine spec_bind (?_ : WP.spec _ fun w : alloc.vec.Vec Usize => nats w.val =
    if (onCurve (fq x.val) (fq y.val) f.val (List.range x.val.length)).length < 2 * f.val + 1 then
      onCurve (fq x.val) (fq y.val) f.val ((List.range x.val.length).filter fun j =>
        evaluate (locator (fq x.val) (fq y.val) f.val ((x.val.length - f.val - 1) / 2)) (fq x.val)[j]! ≠ 0)
    else onCurve (fq x.val) (fq y.val) f.val (List.range x.val.length)) ?_
  · split
    · rename_i d
      rw [if_pos (by scalar_tac)]
      step as ⟨n1, h1⟩
      step as ⟨n2, h2⟩
      step as ⟨e, he⟩
      have ee : e.val = (x.val.length - f.val - 1) / 2 := by scalar_tac
      apply spec_bind (locator_spec x y f e hx hy hl (by omega))
      rintro p ⟨p0, p1⟩
      apply spec_bind (off_roots_spec _ x (by simpa using p0) hx)
      intro t ht
      simp only [deref_val, p1, ee] at ht
      have := off_roots (fq x.val) (fq y.val) f.val ((x.val.length - f.val - 1) / 2) hd
      rw [fq_length, ← ht, nats_length] at this
      refine spec_mono (on_curve_spec x y f _ hx hy hl hf (by simp; omega) fun k hk => ?_) fun r hr => by
        rw [hr, deref_val, ht]
      have := mem_nats (by simpa using hk : k ∈ t.val)
      rw [ht] at this
      exact List.mem_range.1 (List.mem_of_mem_filter this)
    · rename_i d
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 hu
  intro w hw
  step as ⟨a'', ha''⟩
  have lw : w.len.val = (nats w.val).length := by simp
  simp only [agreeing, fq_length, ← hw]
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  · exact (spec_ok _).2 (by rw [if_pos (.inr (by scalar_tac))]; rfl)

theorem pick_range {α : Type} [Inhabited α] (l : List α) : pick l (List.range l.length) = l := by
  rw [pick, ← take_eq_range l le_rfl, List.take_length]
theorem sift_some {x : Vals} {rows f w listed K} (h : sift x rows f w listed = some K) :
    K.Sublist listed ∧ 2 * f + 1 ≤ K.length := by
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨?_, by simpa using (agreeing_some hS).2.2⟩
  have := (agreeing_sublist hS).map (listed[·]!)
  rwa [pick_length, ← pick, ← pick, pick_range] at this

theorem sift_spec (x : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (f : Usize) (w : Slice U32) (ls : Slice Usize)
    (hx : Red x.val) (hd : (pick (fq x.val) (nats ls.val)).Nodup) (hr : AllRed rows.val) (hw : Red w.val)
    (hlen : ∀ r ∈ rows.val, r.val.length ≤ w.val.length) (hl : rows.val.length = x.val.length)
    (hin : ∀ k ∈ ls.val, k.val < x.val.length) (hn : ls.val.length ≤ 128) (hf : f.val ≤ 63) :
    decode.sift x rows f w ls ⦃ r =>
      r.map (fun v => nats v.val) = sift (fq x.val) (rowsOf rows.val) f.val (fq w.val) (nats ls.val) ⦄ := by
  unfold decode.sift decode.sift_loop0 decode.sift_loop1
  apply spec_bind (map_loop _ (fun x : U32 => (x.val : Fq)) (fun x => x.val < q)
    (fun k => inner (rowsOf rows.val)[(nats ls.val)[k]!]! (fq w.val)) ls.len _ (by simp) ?_ ?_)
  · rintro sums ⟨e1, p1⟩
    have e1' : fq sums.val = (pick (rowsOf rows.val) (nats ls.val)).map (inner · (fq w.val)) := by
      rw [pick, List.map_map, map_eq_range (nats ls.val)]; simpa [fq_map] using e1
    apply spec_bind (picked_spec x ls ls.len (by simp) hin)
    intro v hv
    rw [List.take_of_length_le (by simp)] at hv
    have ls' : sums.val.length = ls.val.length := by simpa using congrArg List.length e1'
    apply spec_bind (agreeing_spec _ _ f (by simpa [hv] using hx.pick _) (by rw [deref_val]; exact p1)
      (by simpa [hv, fq_pick] using hd) (by simp [hv, ls']) (by simpa [hv] using hn) hf)
    intro o ho
    simp only [deref_val, hv, fq_pick, e1'] at ho
    rw [sift, ← ho]
    cases o with
    | none => simp
    | some S =>
      simp only [branch_some, bind_tc_ok]
      have hS : ∀ k ∈ S.val, k.val < ls.val.length := fun k hk => by
        simpa using (agreeing_some ho.symm).2.1 _ (mem_nats hk)
      apply spec_bind (map_loop _ (fun x : Usize => x.val) (fun _ => True) (fun k => (nats ls.val)[(nats S.val)[k]!]!) S.len _
        (by simp) ?_ ?_)
      · rintro kept ⟨e2, -⟩
        refine (spec_ok _).2 (congrArg some ?_)
        rw [pick, map_eq_range (nats S.val)]
        simpa [nats_map] using e2
      · intro i it it' o hi en hl' _ _
        unfold decode.sift_loop1.body
        simp only [en, bind_tc_ok]
        have hi' : i.val < S.val.length := by simpa using hi
        have ho : o.val.length < Usize.max := by simp at hl'; scalar_tac
        step as ⟨k, hk⟩
        have : k.val < ls.val.length := hS k (hk ▸ List.getElem_mem _)
        step as ⟨j, hj⟩
        step as ⟨o', ho'⟩
        refine ⟨j, o', rfl, ho', ?_⟩
        rw [nats_get S.val, getElem!_pos S.val i.val hi', ← hk, nats_get, getElem!_pos ls.val k.val this, hj]
      · intro it it' o en
        unfold decode.sift_loop1.body
        simp only [en, bind_tc_ok]
        exact (spec_ok _).2 rfl
  · intro i it it' o hi en hl' _ _
    unfold decode.sift_loop0.body
    simp only [en, bind_tc_ok]
    have hi' : i.val < ls.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by simp at hl'; scalar_tac
    step as ⟨k, hk⟩
    have : k.val < x.val.length := hin k (hk ▸ List.getElem_mem _)
    step as ⟨v, hv⟩
    have mv : v ∈ rows.val := hv ▸ List.getElem_mem _
    apply spec_bind (fold_spec _ w (by simpa using hr v mv) hw (by simpa using hlen v mv))
    rintro s ⟨s0, s1⟩
    step as ⟨o', ho'⟩
    refine ⟨s, o', rfl, ho', ?_, s0⟩
    rw [s1, nats_get, getElem!_pos ls.val i.val hi', ← hk, rowsOf_get, getElem!_pos rows.val k.val (by omega), ← hv, deref_val]
  · intro it it' o en
    unfold decode.sift_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem picked_rows_spec (rows : Slice (alloc.vec.Vec U32)) (kept : Slice Usize) (n : Usize)
    (hn : n.val ≤ kept.val.length) (hin : ∀ k ∈ kept.val, k.val < rows.val.length) :
    decode.picked_rows rows kept n ⦃ r => r.val = pick rows.val ((nats kept.val).take n.val) ⦄ := by
  unfold decode.picked_rows decode.picked_rows_loop
  refine spec_mono (map_loop _ id (fun _ => True) (fun k => rows.val[(nats kept.val)[k]!]!) n _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi en hl' _ _
    unfold decode.picked_rows_loop.body
    simp only [en, bind_tc_ok]
    have ho : o.val.length < Usize.max := by simp at hl'; scalar_tac
    step as ⟨k, hk⟩
    have : k.val < rows.val.length := hin k (hk ▸ List.getElem_mem _)
    step as ⟨v, hv⟩
    rw [clone32]
    simp only [bind_tc_ok]
    step as ⟨o', ho'⟩
    refine ⟨v, o', rfl, ho', ?_⟩
    rw [nats_get, getElem!_pos kept.val i.val (by omega), ← hk, getElem!_pos rows.val k.val this]
    exact hv
  · intro it it' o en
    unfold decode.picked_rows_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h, -⟩
    rw [take_eq_range _ (by simpa using hn)]
    simp only [pick, List.map_map, Function.comp_def]
    simpa only [List.map_id, show (alloc.vec.Vec.new (alloc.vec.Vec U32)).val = [] from rfl, List.nil_append] using h

theorem rowsOf_pick (l : List (alloc.vec.Vec U32)) (t : List ℕ) : rowsOf (pick l t) = pick (rowsOf l) t := by
  simp only [pick, rowsOf_get]; simp only [rowsOf, List.map_map]; rfl

@[step] theorem robust_spec (x : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (f : Usize) (w : Slice U32) (len : ℕ)
    (hx : Refine.Nilas.Rising 128 (nats x.val)) (hr : AllRed rows.val) (hw : Red w.val) (hf : f.val ≤ 63)
    (hl : rows.val.length = x.val.length) (hlen : ∀ r ∈ rows.val, r.val.length = len) (hw' : w.val.length = 2 * len) :
    decode.robust x rows f w ⦃ r =>
      r.map (fun y => (fq y.1.val, nats y.2.val)) = robust (nats x.val) (rowsOf rows.val) f.val (fq w.val) ∧
      ∀ y ∈ r, Red y.1.val ∧ y.1.val.length = len ∧ y.2.val.length ≤ 128 ⦄ := by
  have small : ∀ p ∈ x.val, p.val ≤ 128 := fun p hp => (hx.2 _ (mem_nats hp)).2
  have rx : Red x.val := fun p hp => (small p hp).trans_lt (by decide)
  have nd : (fq x.val).Nodup := by
    rw [fq_eq_points, points]
    refine List.Nodup.map_on (fun a ha b hb e => (cast_inj ?_ ?_).1 e) (hx.1.imp Nat.ne_of_lt)
    exacts [(hx.2 a ha).2.trans_lt (by decide), (hx.2 b hb).2.trans_lt (by decide)]
  have hn : x.val.length ≤ 128 := by
    have : (nats x.val).Subperm (List.range' 1 128) :=
      List.Nodup.subperm (hx.1.imp Nat.ne_of_lt) fun a ha => by have := hx.2 a ha; simp; omega
    simpa using this.length_le
  unfold decode.robust
  step as ⟨n, hn'⟩
  have en : n.val = len := by simp [hw'] at hn'; omega
  step as ⟨s, hs, _⟩
  have hs' : s.val = w.val.take len := by simpa [List.slice, en] using hs
  apply spec_bind (every_spec x.len)
  intro v hv
  simp only [Slice.len_val] at hv
  have lv : v.val.length = x.val.length := by simpa using congrArg List.length hv
  have all : pick (fq x.val) (List.range x.val.length) = fq x.val := by simpa using pick_range (fq x.val)
  apply spec_bind (sift_spec x rows f s _ rx (by simpa [hv, all] using nd) hr (hs' ▸ hw.take _)
    (fun r h => by simp [hs', hlen r h, hw']; omega) hl
    (fun k hk => by simpa [hv] using mem_nats (by simpa using hk : k ∈ v.val)) (by simpa [lv] using hn) hf)
  intro o ho
  have half : (fq w.val).length / 2 = len := by simp [hw']
  simp only [deref_val, hv, hs', fq_take] at ho
  simp only [robust, half, ← fq_eq_points, nats_length, ← ho]
  cases o with
  | none => simp
  | some K =>
    obtain ⟨k1, -⟩ := sift_some ho.symm
    simp only [branch_some, bind_tc_ok]
    step as ⟨s2, hs2, _⟩
    rw [en] at hs2
    have kin : ∀ {L : List Usize}, (nats L).Sublist (List.range x.val.length) → ∀ k ∈ L, k.val < x.val.length :=
      fun h k hk => List.mem_range.1 (h.subset (mem_nats hk))
    apply spec_bind (sift_spec x rows f s2 _ rx 
      (by rw [deref_val]; rw [← all] at nd; exact nd.sublist (k1.map _)) hr
      (hs2 ▸ hw.drop _) (fun r h => by simp [hs2, hlen r h, hw']; omega) hl (by simpa using kin k1)
      (by have := k1.length_le; simp at this ⊢; omega) hf)
    intro o' ho'
    simp only [deref_val, hs2, fq_drop] at ho'
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← ho']
    cases o' with
    | none => simp
    | some L =>
      obtain ⟨l1, l2⟩ := sift_some ho'.symm
      have lin := kin (l1.trans k1)
      simp only [nats_length] at l2
      simp only [branch_some, bind_tc_ok]
      step as ⟨c', hc'⟩
      apply spec_bind (picked_spec x _ c' (by simp; omega) (by simpa using lin))
      intro b hb
      step as ⟨c, hc⟩
      apply spec_bind (picked_rows_spec rows _ c (by rw [deref_val]; omega) (by rw [deref_val]; exact hl ▸ lin))
      intro tr htr
      rw [deref_val] at htr
      step as ⟨c'', hc''⟩
      have mem : ∀ u ∈ tr.val, u ∈ rows.val := fun u hu => by
        rw [htr] at hu
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hk)
        rw [getElem!_pos rows.val _ (hl ▸ lin k' hk')]
        exact List.getElem_mem _
      have ltr : tr.val.length = f.val + 1 := by rw [htr]; simp; omega
      have each : ∀ j < f.val + 1, (tr.val[j]!).val.length = len := fun j hj => by
        rw [getElem!_pos tr.val j (by omega)]; exact hlen _ (mem _ (List.getElem_mem _))
      apply spec_bind (at_zero_spec _ _ c'' (by simpa [hb] using rx.pick _) (fun u hu => hr u (mem u (by simpa using hu)))
        (by omega) (by omega) (by simp [hb]; omega) (by simp; omega)
        fun j hj => by rw [deref_val, each j (by omega), each 0 (by omega)])
      rintro z ⟨z0, z1, z2⟩
      apply spec_bind (left_out_spec x _ (fun p hp => (small p hp).trans_lt (by decide)) (by simpa using lin))
      intro y hy
      refine (spec_ok _).2 ⟨?_, ?_⟩
      · simp only [deref_val, hb, htr, fq_pick, rowsOf_pick, hc, hc', hc''] at z2 hy
        simp [z2, hy]
      · rintro _ ⟨⟩
        refine ⟨z0, by rw [z1, deref_val, each 0 (by omega)], ?_⟩
        have := congrArg List.length hy
        simp only [nats_length, pick_length] at this
        exact this ▸ (List.length_filter_le _ _).trans (by simpa using hn)

end Refine.RangeKeys
