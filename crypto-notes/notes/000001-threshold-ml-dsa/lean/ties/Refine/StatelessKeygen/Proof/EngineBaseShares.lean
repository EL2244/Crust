import Refine.StatelessKeygen.Proof.EngineBasePoints
/-! # Lines, products and shares -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

open Finset ControlFlow
open Refine.Nunatak (set_at slice_read vec_read)

theorem has_zeros {n : ℕ} {l : List U32} (e : l = List.replicate n 0#u32) : Has n l fun _ => 0 :=
  has_of_get (by simp [e]) fun i hi => by rw [e, getElem!_pos _ i (by simpa using hi)]; simp [q_pos]
theorem deref_back {T : Type} (v : alloc.vec.Vec T) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp [lift, alloc.vec.Vec.deref_mut]; rfl
/-- The first two vectors of an interpolation. -/
theorem two_scaled {β : Type} (W : Slice Usize) (x : U32) (a b : Usize) (u v : Slice U32) (n : Usize) (post : β → Prop)
    (f : (Slice U32 → alloc.vec.Vec U32) → Slice U32 → Result β)
    (hW : ∀ i ∈ W.val, i.val < 4) (ha : a.val < 4) (hb : b.val < 4) (hu : Low u.val) (hv : Low v.val) (hx : x.val < q)
    (nu : n.val ≤ u.val.length) (nv : n.val ≤ v.val.length)
    (hf : ∀ back s, (∀ t, (back t).val = t.val) → Has n.val s.val (fun i => weight (nats W.val) a.val x.val * ((u.val[i]!).val : Fq) +
      weight (nats W.val) b.val x.val * (v.val[i]!).val) → f back s ⦃ post ⦄) :
    (do
      let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let i7 ← engine.lagrange W a x
      let s5 ← engine.add_scaled s3 i7 u
      let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut (deref_mut_back s5))
      let i9 ← engine.lagrange W b x
      let s8 ← engine.add_scaled s6 i9 v
      f deref_mut_back1 s8) ⦃ post ⦄ := by
  step with Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) as ⟨o, eo⟩
  have z := has_zeros eo
  step with deref_back as ⟨s3, b3, e3, eb3⟩
  rw [← e3] at z
  step as ⟨w1, w11, w12⟩
  step with add_scaled_spec s3 w1 u z.1 w11 hu (by rw [z.length]; exact nu) as ⟨s5, h5⟩
  rw [z.length] at h5
  step with deref_back as ⟨s6, b6, e6, eb6⟩
  rw [eb3] at e6
  rw [← e6] at h5
  step as ⟨w2, w21, w22⟩
  step with add_scaled_spec s6 w2 v h5.1 w21 hv (by rw [h5.length]; exact nv) as ⟨s8, h8⟩
  rw [h5.length] at h8
  refine hf b6 s8 eb6 (h8.congr fun i hi => ?_)
  rw [(h5.get hi).2, (z.get hi).2, zero_add, w12, w22]
theorem index_at {T : Type} (s : Slice T) (i : Usize) (x : T) (h : s.val[i.val]? = some x) : s.index_usize i = ok x := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (Slice.index_usize_spec s i hi)
  rw [ey, hy, e]
/-- Two vectors give the line. -/
theorem interpolate_two (W : Slice Usize) (vs : Slice (Slice U32)) (x : U32) (a b : Usize) (u v : Slice U32)
    (hW : W.val = [a, b]) (hvs : vs.val = [u, v]) (ha : a.val < 4) (hb : b.val < 4) (hu : Low u.val) (hv : Low v.val)
    (hx : x.val < q) : engine.interpolate W vs x ⦃ r =>
      Low r.val ∧ vals r.val = line a.val (vals u.val) b.val (vals v.val) x.val ∧
      r.val.length = min u.val.length v.val.length ⦄ := by
  have lW : W.len.val = 2 := by simp [hW]
  have lv : vs.len.val = 2 := by simp [hvs]
  have v0 := index_at vs 0#usize u (by simp [hvs])
  have v1 := index_at vs 1#usize v (by simp [hvs])
  unfold engine.interpolate
  dsimp only
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [v0, v1, index_at W 0#usize a (by simp [hW]), index_at W 1#usize b (by simp [hW]), bind_tc_ok]
  step as ⟨m, em⟩
  step as ⟨k, ek⟩
  rw [index_at vs k v (by rw [show k.val = 1 by omega]; simp [hvs])]
  simp only [bind_tc_ok]
  step as ⟨n, en⟩
  have en' : n.val = min u.val.length v.val.length := by simp [en, em]
  refine two_scaled W x a b u v n _ _ (by simp [hW, ha, hb]) ha hb hu hv hx (by omega) (by omega) fun back s hb' hs => ?_
  rw [if_neg (by scalar_tac)]
  refine (spec_ok _).2 ?_
  rw [hb', hs.2, hs.length]
  refine ⟨hs.1, List.ext_getElem (by simp [line, en']) fun i h1 h2 => ?_, en'⟩
  have hi : i < min u.val.length v.val.length := by simpa [en'] using h1
  simp only [first, List.getElem_map, List.getElem_range, line, List.getElem_zipWith, vals, hW, nats, List.map_cons, List.map_nil]
  rw [getElem!_pos u.val i (by omega), getElem!_pos v.val i (by omega)]
/-- Three vectors give the values of the polynomials of degree 2. -/
theorem interpolate_three (W : Slice Usize) (vs : Slice (Slice U32)) (x : U32) (a b d : Usize) (u v w : Slice U32)
    (hW : W.val = [a, b, d]) (hvs : vs.val = [u, v, w]) (ha : a.val < 4) (hb : b.val < 4) (hd : d.val < 4)
    (hu : Low u.val) (hv : Low v.val) (hw : Low w.val) (hx : x.val < q) : engine.interpolate W vs x ⦃ r =>
      Has (min (min u.val.length v.val.length) w.val.length) r.val fun i =>
        weight [a.val, b.val, d.val] a.val x.val * ((u.val[i]!).val : Fq) + weight [a.val, b.val, d.val] b.val x.val * (v.val[i]!).val +
          weight [a.val, b.val, d.val] d.val x.val * (w.val[i]!).val ⦄ := by
  have lW : W.len.val = 3 := by simp [hW]
  have lv : vs.len.val = 3 := by simp [hvs]
  have v0 := index_at vs 0#usize u (by simp [hvs])
  have v1 := index_at vs 1#usize v (by simp [hvs])
  have v2 := index_at vs 2#usize w (by simp [hvs])
  have all : ∀ i ∈ W.val, i.val < 4 := by simp [hW, ha, hb, hd]
  have nW : nats W.val = [a.val, b.val, d.val] := by simp [hW, nats]
  unfold engine.interpolate
  dsimp only
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [v0, v1, v2, index_at W 0#usize a (by simp [hW]), index_at W 1#usize b (by simp [hW]),
    index_at W 2#usize d (by simp [hW]), bind_tc_ok]
  step as ⟨m, em⟩
  step as ⟨k, ek⟩
  rw [index_at vs k w (by rw [show k.val = 2 by omega]; simp [hvs])]
  simp only [bind_tc_ok]
  step as ⟨n, en⟩
  have en' : n.val = min (min u.val.length v.val.length) w.val.length := by simp [en, em]
  refine two_scaled W x a b u v n _ _ all ha hb hu hv hx (by omega) (by omega) fun back s hb' hs => ?_
  rw [if_pos (by scalar_tac)]
  step with deref_back as ⟨s9, b9, e9, eb9⟩
  rw [hb'] at e9
  rw [← e9] at hs
  step as ⟨w3, w31, w32⟩
  step with add_scaled_spec s9 w3 w hs.1 w31 hw (by rw [hs.length]; omega) as ⟨r, hr⟩
  rw [hs.length] at hr
  rw [eb9, ← en']
  exact hr.congr fun i hi => by rw [(hs.get hi).2, w32, nW]
theorem open_window_spec (w : engine.Window) (p : Std.Array (Slice U32) 3#usize) (u v z : Slice U32) (ep : p.val = [u, v, z])
    (hw : ∀ i ∈ w.parties.val, i.val < 4) (hu : Low u.val) (hv : Low v.val) (hz : Low z.val) :
    engine.open_window w p ⦃ r => Low r.val ∧ r.val.length = min (min u.val.length v.val.length) z.val.length ⦄ := by
  obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 (show w.parties.val.length = 3 from w.parties.property)
  unfold engine.open_window
  simp only [lift, bind_tc_ok]
  exact spec_mono (interpolate_three _ _ _ a b d u v z (by simpa using e) (by simpa using ep) (hw a (by simp [e]))
    (hw b (by simp [e])) (hw d (by simp [e])) hu hv hz (by simp [q])) fun r h => ⟨h.1, h.length⟩
@[step] theorem size_spec (p : engine.Product) : engine.Product.size p ⦃ r =>
    r.val = min (min p.x.val.length p.y.val.length) (min p.mask.val.length p.zero.val.length) ⦄ := by
  unfold engine.Product.size
  dsimp only
  split_ifs <;> simp only [bind_tc_ok] <;> split_ifs <;> refine (spec_ok _).2 ?_ <;> scalar_tac
theorem linear_spec (p : engine.Product) (R : Round) (hp : IsRound p R) (x : U32) (i : Usize) (h : ℕ) (hx : x.val < q)
    (eh : (x.val : Fq) = point h) (hi : i.val < 5635) :
    engine.Product.linear p x i ⦃ r => r.val < q ∧ (r.val : Fq) = R.linear h i.val ⦄ := by
  obtain ⟨-, -, hm, hz⟩ := hp
  unfold engine.Product.linear
  step with vec_read p.zero i (by rw [hz.length]; exact hi) as ⟨a, ea⟩
  step with Mldsa.mul_spec x a hx (ea ▸ hz.1.get _) as ⟨m, m1, m2⟩
  step with vec_read p.mask i (by rw [hm.length]; exact hi) as ⟨b, eb⟩
  exact spec_mono (Mldsa.sub_spec m b m1 (eb ▸ hm.1.get _)) fun r hr =>
    ⟨hr.1, by rw [hr.2, m2, ea, eb, eh, (hz.get hi).2, (hm.get hi).2, Round.linear]⟩
theorem points_spec (p : engine.Product) (R : Round) (hp : IsRound p R) (me lo hi : Usize) (hm : me.val < 4) (hh : hi.val ≤ 5635) :
    engine.points p me lo hi ⦃ r => Low r.val ∧ r.val.length = hi.val - lo.val ∧
      vals r.val = (List.range' lo.val (hi.val - lo.val)).map fun s => R.x s * R.y s + R.linear me.val s ⦄ := by
  have big := usize_big
  obtain ⟨hx, hy, hk, hz⟩ := id hp
  unfold engine.points
  step as ⟨n, en⟩
  rw [hx.length, hy.length, hk.length, hz.length] at en
  rw [if_pos (by scalar_tac)]
  unfold engine.points_loop
  let I (k : ℕ) (r : alloc.vec.Vec U32) : Prop := Low r.val ∧ r.val.length = k - lo.val ∧
      vals r.val = (List.range' lo.val (k - lo.val)).map fun s => R.x s * R.y s + R.linear me.val s
  refine spec_bind (span_loop stepsSize _ I (I hi.val) lo hi _ ⟨by simp [Low], by simp, by simp [vals]⟩ ?_ ?_) fun r h => ?_
  · rintro i it it' o h1 h2 e ⟨i1, i2, i3⟩
    have hi' : i.val < 5635 := by omega
    simp only [engine.points_loop.body, e, bind_tc_ok]
    step with vec_read p.x i (by rw [hx.length]; exact hi') as ⟨a, ea⟩
    step with vec_read p.y i (by rw [hy.length]; exact hi') as ⟨b, eb⟩
    step with Mldsa.mul_spec a b (ea ▸ hx.1.get _) (eb ▸ hy.1.get _) as ⟨m, m1, m2⟩
    step as ⟨t, t1, t2⟩
    step with linear_spec p R hp t i me.val t1 t2 hi' as ⟨l, l1, l2⟩
    step with Mldsa.add_spec m l m1 l1 as ⟨s, s1, s2⟩
    step as ⟨o', eo⟩
    refine .inl ⟨_, rfl, ?_, by rw [eo]; simp; omega, ?_⟩
    · rw [eo]; intro y hy'
      rcases List.mem_append.1 hy' with c | c
      exacts [i1 y c, by rw [List.mem_singleton.1 c]; exact s1]
    · rw [show i.val + 1 - lo.val = (i.val - lo.val) + 1 by omega, List.range'_concat, List.map_append, ← i3, eo]
      simp only [vals, List.map_append, List.map_cons, List.map_nil]
      rw [s2, m2, l2, ea, eb, (hx.get hi').2, (hy.get hi').2, show lo.val + 1 * (i.val - lo.val) = i.val by omega]
  · rintro it it' o e h
    simp only [engine.points_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I] at h ⊢
    rwa [show max lo.val hi.val - lo.val = hi.val - lo.val by omega] at h
  · step
    exact h
theorem sizes_of_spec (ps : Slice engine.Product) (Rs : List Round) (h : List.Forall₂ IsRound ps.val Rs) :
    engine.sizes_of ps ⦃ r => nats r.val = List.replicate Rs.length 5635 ⦄ := by
  have hl := h.length_eq
  have big := ps.property
  unfold engine.sizes_of engine.sizes_of_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = List.replicate k 5635) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro i it it' o hi e ho
    have hi' : i.val < ps.val.length := by simpa using hi
    have lo : o.val.length = i.val := by simpa using congrArg List.length ho
    simp only [engine.sizes_of_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    obtain ⟨hx, hy, hk, hz⟩ : IsRound p Rs[i.val] := by
      rw [ep]; exact (List.forall₂_iff_get.1 h).2 i.val hi' (by omega)
    step as ⟨n, en⟩
    rw [hx.length, hy.length, hk.length, hz.length] at en
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, nats_append, ho, List.replicate_succ']; simp [nats, en]
  · intro it it' o e ho
    simp only [engine.sizes_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, ← hl]; simp⟩

section
variable [Outside] {C : Calls} (law : Laws C)
include law
theorem stream_spec (seed : Std.Array U8 32#usize) (label : Slice U8) (out : Slice U32) (hl : label.val.length < 2 ^ 60)
    (ho : out.val.length ≤ 5635) :
    engine.stream seed label out ⦃ r => Has out.val.length r.val (C.stream (bytes seed.val) (bytes label.val)) ⦄ := by
  unfold engine.stream
  step as ⟨p, ep⟩
  step with prf_spec law seed p label (by simp [ep]) hl as ⟨s, es⟩
  have g := es "rand" (by rw [ep]; rfl)
  have hf := serves_mono (law.plenty.1 (bytes seed.val) (bytes label.val) (by simp)) ho
  step with law.uniform s _ 0 out g hf as ⟨s', w, ew, _⟩
  exact has_kept hf ew
theorem add_stream_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (l me : Usize) (label : Slice U8) (share : Slice U32)
    (hl : l.val < 4) (hm : me.val < 4) (hb : label.val.length < 2 ^ 60) (hs : share.val.length ≤ 5635) (hv : Low share.val) :
    engine.add_stream seeds l me label share ⦃ r => Has share.val.length r.val fun i =>
      (share.val[i]!).val + phi l.val me.val * C.stream (bytes (seeds.val[l.val]!).val) (bytes label.val) i ⦄ := by
  unfold engine.add_stream
  step with Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) as ⟨o, eo⟩
  step with Mldsa.read_spec as ⟨a, ea⟩
  step with deref_back as ⟨s, back, es, eb⟩
  have ls : s.val.length = share.val.length := by rw [es, eo]; simp
  step with stream_spec law a label s hb (by omega) as ⟨s1, h1⟩
  rw [ls, ← eb s1, ea] at h1
  step as ⟨w, w1, w2⟩
  unfold engine.add_stream_loop
  refine spec_bind (scaled_loop _ share (fun i => phi l.val me.val * C.stream (bytes (seeds.val[l.val]!).val) (bytes label.val) i)
    hv ?_ ?_) fun r hr => ?_
  · intro i it it' x hi hx e lo
    have hi' : i.val < share.val.length := by omega
    simp only [engine.add_stream_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨a, ea⟩
    step with vec_read (back s1) i (by rw [h1.length]; exact hi') as ⟨b, eb⟩
    step with Mldsa.mul_spec w b w1 (eb ▸ h1.1.get _) as ⟨m, m1, m2⟩
    step with Mldsa.add_spec a m (ea ▸ lo) m1 as ⟨s, s1, s2⟩
    step as ⟨y, ey⟩
    exact ⟨s, s1, by rw [s2, m2, ea, eb, w2, (h1.get hi').2], by rw [ey]⟩
  · intro it it' x e
    simp only [engine.add_stream_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [Stateless.vec_wipe]
    exact (spec_ok _).2 hr
theorem rand_share_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me : Usize) (label : Slice U8) (n : Usize)
    (k : ℕ → Bytes) (hk : IsSeeds me.val seeds k) (hm : me.val < 4) (hb : label.val.length < 2 ^ 60) (hn : n.val ≤ 5635) :
    engine.rand_share seeds me label n ⦃ r => Has n.val r.val (C.rand k me.val (bytes label.val)) ⦄ := by
  have h4 := parties
  unfold engine.rand_share
  step with Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) as ⟨o, eo⟩
  unfold engine.rand_share_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec U32) => Has n.val x.val fun s =>
    ∑ l ∈ (range j).erase me.val, phi l me.val * C.stream (k l) (bytes label.val) s) _ _ _ _ (by simp)
    ((has_zeros eo).congr fun _ _ => by simp) ?_ ?_
  · intro l it it' x hl e hx
    simp only [engine.rand_share_loop.body, e, bind_tc_ok]
    refine branch_spec (fun c => ?_) fun c => ?_
    · have ne : l.val ≠ me.val := by scalar_tac
      step with deref_back as ⟨s, back, es, eb⟩
      rw [← es] at hx
      step with add_stream_spec law seeds l me label s (by omega) hm hb (by rw [hx.length]; exact hn) hx.1 as ⟨s1, h1⟩
      refine ⟨_, rfl, ?_⟩
      rw [hx.length] at h1
      rw [eb]
      refine h1.congr fun i hi => ?_
      rw [(hx.get hi).2, hk l.val (by omega) ne, range_add_one, erase_insert_of_ne ne, sum_insert (by simp), add_comm]
    · have eq : l.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => ?_⟩
      rw [range_add_one, eq, erase_insert_eq_erase]
  · intro it it' x e hx
    simp only [engine.rand_share_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h4] at hx; exact hx⟩
theorem vanishing_share_spec (seeds : Std.Array (Std.Array U8 32#usize) 4#usize) (me h : Usize) (label : Slice U8) (n : Usize)
    (k : ℕ → Bytes) (hk : IsSeeds me.val seeds k) (hm : me.val < 4) (hh : h.val < 4) (hb : label.val.length < 2 ^ 60)
    (hn : n.val ≤ 5635) : engine.vanishing_share seeds me h label n ⦃ r => Has n.val r.val fun s =>
      if me.val = h.val then 0 else phi h.val me.val * C.stream (k h.val) (bytes label.val) s ⦄ := by
  have h4 := parties
  unfold engine.vanishing_share
  step with Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) as ⟨o, eo⟩
  have z := has_zeros eo
  refine branch_spec (fun c => ?_) fun c => ?_
  · have ne : h.val ≠ me.val := by scalar_tac
    rw [if_pos (by scalar_tac)]
    step with deref_back as ⟨s, back, es, eb⟩
    rw [← es] at z
    step with add_stream_spec law seeds h me label s hh hm hb (by rw [z.length]; exact hn) z.1 as ⟨s1, h1⟩
    rw [z.length] at h1
    rw [eb]
    exact h1.congr fun i hi => by rw [(z.get hi).2, hk h.val hh ne, if_neg ne.symm, zero_add]
  · have eq : me.val = h.val := by scalar_tac
    exact (spec_ok _).2 (z.congr fun _ _ => (if_pos eq).symm)
theorem coin_spec (a : Std.Array U8 64#usize) : engine.coin a ⦃ r => Low r.val ∧ elem r = C.challenge (bytes a.val) ⦄ := by
  unfold engine.coin
  step with law.coin a as ⟨s, hs⟩
  step with fq_draw_spec law s _ hs (law.plenty.2 _ (by simp)) as ⟨f, s', h1, h2⟩
  exact ⟨h1, h2⟩
end

end Refine.StatelessKeygen
