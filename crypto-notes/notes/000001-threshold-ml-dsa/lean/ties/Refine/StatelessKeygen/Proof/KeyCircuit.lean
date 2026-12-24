import Refine.StatelessKeygen.Proof.KeyFactors
import Refine.StatelessKeygen.Proof.EngineBaseShares
import Refine.StatelessKeygen.Proof.Copies
import Refine.Stateless.Proof.Tags
/-! # Rounds of products, factors and pieces -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem key_label_spec (v) (kind : Slice U8) (h : kind.val.length ≤ 2 ^ 20) : keygen.key.label v kind ⦃ r =>
    (∀ s, bytes kind.val = ascii s → bytes r.val = Calls.label s (bytes v.val) 0) ∧ r.val.length = kind.val.length + 76 ⦄ := by
  unfold keygen.key.label
  exact label_spec kind v 0#u32 h
/-- Adds the reply to each value of a vector. -/
theorem add_reply_loop (o : Slice U32) (l : alloc.vec.Vec U32) {m} (hl : Has 5635 l.val m) (lo : Low o.val)
    (h : o.val.length = 5635) : keygen.key.pieces_loop0_loop0 ⟨0#usize, keygen.key.VALUES⟩ o l ⦃ r =>
      Has 5635 r.val fun s => m s + (vals o.val)[s]! ⦄ := by
  have hv := key_values; have ll := hl.length
  unfold keygen.key.pieces_loop0_loop0
  refine spec_mono (Nunatak.vec_fill _ id id (fun i v => v.val < q ∧ (v.val : Fq) = m i + (vals o.val)[i]!) 0#usize _ l
    (by simp) (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e ly ey
    obtain ⟨a, a'⟩ := hl.get (i := i.val) (by omega)
    simp only [keygen.key.pieces_loop0_loop0.body, e, bind_tc_ok, id, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step with Nunatak.vec_read y i (by omega) as ⟨x, ex⟩
    step with Nunatak.slice_read o i (by omega) as ⟨z, ez⟩
    step with Mldsa.add_spec x z (by rw [ex, ey]; exact a) (ez ▸ lo.get _) as ⟨r, lr, er⟩
    step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, eb⟩
    exact ⟨r, _, lr, by rw [er, ex, ey, a', ez, vals_get], eb r, rfl⟩
  · intro it it' y e
    simp [keygen.key.pieces_loop0_loop0.body, e]
  · rintro _ ⟨y, rfl, ly, hy, -⟩
    exact has_of_get (ly.trans ll) fun i hi => hy i (by simp) (by omega)

variable [Outside] {C : Calls} (law : Laws C)
include law
theorem squares_spec (seeds) (me : Usize) (v0) {k} (hm : me.val < 4) (hk : IsSeeds me.val seeds k) :
    keygen.key.squares seeds me v0 ⦃ r => IsRound r (C.squares k me.val (bytes v0.val)) ⦄ := by
  have hv := key_values
  unfold keygen.key.squares
  step as ⟨s, es⟩
  step with key_label_spec v0 s (by simp [es]) as ⟨v, ev, lv⟩
  step with rand_share_spec law seeds me v.deref keygen.key.VALUES k hk hm (by simp [lv, es]) hv.le as ⟨a, ha⟩
  step as ⟨s2, es2⟩
  step with key_label_spec v0 s2 (by simp [es2]) as ⟨v1, ev1, lv1⟩
  step with rand_share_spec law seeds me v1.deref keygen.key.VALUES k hk hm (by simp [lv1, es2]) hv.le as ⟨m, hm'⟩
  step as ⟨s4, es4⟩
  step with key_label_spec v0 s4 (by simp [es4]) as ⟨v2, ev2, lv2⟩
  step with rand_share_spec law seeds me v2.deref keygen.key.VALUES k hk hm (by simp [lv2, es4]) hv.le as ⟨z, hz⟩
  step with vec_copy_spec core.clone.CloneU32 a as ⟨a', ea⟩
  rw [Stateless.deref_val, hv] at ha hm' hz
  rw [ev "trit" (by rw [es]; rfl)] at ha
  rw [ev1 "square-mask" (by rw [es2]; rfl)] at hm'
  rw [ev2 "square-zero" (by rw [es4]; rfl)] at hz
  exact ⟨ea ▸ ha, ha, hm', hz⟩
theorem cubes_spec (seeds) (me : Usize) (v1 x) (o : Slice U32) {k U} (hm : me.val < 4) (hk : IsSeeds me.val seeds k)
    (hx : IsRound x (C.squares k me.val U)) (hv : bytes v1.val = C.nextView U (vals o.val)) (lo : Low o.val)
    (h : o.val.length = 5635) : keygen.key.cubes seeds me v1 x o ⦃ r => IsRound r (C.cubes k me.val U (vals o.val)) ⦄ := by
  have hn := key_values; have lm := hx.2.2.1.length
  unfold keygen.key.cubes keygen.key.cubes_loop
  step as ⟨sq, eq⟩
  have ls : sq.val.length = 5635 := by rw [eq, List.length_replicate, hn]
  refine spec_bind (Nunatak.vec_fill _ id (x, ·) (fun i v => v.val < q ∧
    (v.val : Fq) = (C.squares k me.val U).m i + (vals o.val)[i]!) 0#usize _ sq (by simp) (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e ly ey
    obtain ⟨a, a'⟩ := hx.2.2.1.get (i := i.val) (by omega)
    simp only [keygen.key.cubes_loop.body, e, bind_tc_ok, id, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step with Nunatak.vec_read x.mask i (by omega) as ⟨u, eu⟩
    step with Nunatak.slice_read o i (by omega) as ⟨z, ez⟩
    step with Mldsa.add_spec u z (eu ▸ a) (ez ▸ lo.get _) as ⟨r, lr, er⟩
    step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, eb⟩
    exact ⟨r, _, lr, by rw [er, eu, a', ez, vals_get], eb r, rfl⟩
  · intro it it' y e
    simp [keygen.key.cubes_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, -⟩
    have hs : Has 5635 y.val fun s => (C.squares k me.val U).m s + (vals o.val)[s]! :=
      has_of_get (ly.trans ls) fun i hi => hy i (by simp) (by omega)
    step as ⟨s, es⟩
    step with key_label_spec v1 s (by simp [es]) as ⟨v, ev, lv⟩
    step with rand_share_spec law seeds me v.deref keygen.key.VALUES k hk hm (by simp [lv, es]) hn.le as ⟨m, hm'⟩
    step as ⟨s2, es2⟩
    step with key_label_spec v1 s2 (by simp [es2]) as ⟨v2, ev2, lv2⟩
    step with rand_share_spec law seeds me v2.deref keygen.key.VALUES k hk hm (by simp [lv2, es2]) hn.le as ⟨z, hz⟩
    step with vec_copy_spec core.clone.CloneU32 x.x as ⟨a', ea⟩
    rw [Stateless.deref_val, hn] at hm' hz
    rw [ev "cube-mask" (by rw [es]; rfl), hv] at hm'
    rw [ev2 "cube-zero" (by rw [es2]; rfl), hv] at hz
    exact ⟨hs, ea ▸ hx.1, hm', hz⟩
theorem cube_vector_spec (seeds) (me : Usize) (v0) (x : engine.Product) (o : Slice U32) {k m} (hm : me.val < 4)
    (hk : IsSeeds me.val seeds k) (hx : Has 5635 x.mask.val m) (lo : Low o.val) (h : o.val.length = 5635) :
    keygen.key.cube_vector seeds me v0 x o ⦃ r => Low r.val ∧ r.val.length = 5655 ∧ vals r.val =
      first 5635 (fun s => m s + (vals o.val)[s]!) ++ first 20 (C.rand k me.val (Calls.label "rho" (bytes v0.val) 0)) ⦄ := by
  have hn := key_values; have hr := key_rho_values; have lm := hx.length; have big := usize_big
  unfold keygen.key.cube_vector keygen.key.cube_vector_loop
  step as ⟨n, en⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec U32 => Has 5635 y.val fun s => m s + (vals o.val)[s]!)
    (index_loop _ (fun n (y : alloc.vec.Vec U32) => Has n y.val fun s => m s + (vals o.val)[s]!) _ _ _ _ (by simp) ?_ ?_ ?_) ?_
  · simp [Has, Low, vals, first, alloc.vec.Vec.with_capacity]
  · intro i it it' y hi e hy
    have ly := hy.length
    obtain ⟨a, a'⟩ := hx.get (i := i.val) (by omega)
    simp only [keygen.key.cube_vector_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with Nunatak.vec_read x.mask i (by omega) as ⟨u, eu⟩
    step with Nunatak.slice_read o i (by omega) as ⟨z, ez⟩
    step with Mldsa.add_spec u z (eu ▸ a) (ez ▸ lo.get _) as ⟨r, lr, er⟩
    step as ⟨y', ey⟩
    refine ⟨_, rfl, ey ▸ hy.1.push lr, ?_⟩
    have := hy.2
    simp only [vals, first] at this
    simp only [ey, vals, first, List.map_append, List.range_succ, List.map_singleton, this, er, eu, a', ez]
    rw [← vals_get]; rfl
  · intro it it' y e hy
    simp only [keygen.key.cube_vector_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hy⟩
  · intro y hy
    have ly := hy.length
    step as ⟨s, es⟩
    step with key_label_spec v0 s (by simp [es]) as ⟨v, ev, lv⟩
    step with rand_share_spec law seeds me v.deref keygen.key.RHO_VALUES k hk hm (by simp [lv, es]) (by omega) as ⟨z, hz⟩
    rw [Stateless.deref_val, hr, ev "rho" (by rw [es]; rfl)] at hz
    have lz := hz.length
    refine spec_mono (extend_spec' core.clone.CloneU32 (fun _ => rfl) y z.deref (by simp; omega)) fun r er => ?_
    rw [Stateless.deref_val] at er
    refine ⟨er ▸ fun a ha => (List.mem_append.1 ha).elim (hy.1 a) (hz.1 a), by simp [er, ly, lz], ?_⟩
    rw [er, ← hy.2, ← hz.2]; simp [vals]
theorem pieces_spec (seeds) (me : Usize) (v0) (o : Slice U32) {x f k} (hk : IsSeeds me.val seeds k) (lo : Low o.val)
    (h : o.val.length = 5635) (hf : IsFactors x f) : keygen.key.pieces seeds me v0 o x ⦃ r => ∀ l < 4, l ≠ me.val →
      Has 2816 (r.val[l]!).val (keyFrom f (C.stream (k l) (Calls.label "trit" (bytes v0.val) 0)) fun s =>
        C.stream (k l) (Calls.label "square-mask" (bytes v0.val) 0) s + if l = 0 then (vals o.val)[s]! else 0) ⦄ := by
  have hn := key_values
  unfold keygen.key.pieces keygen.key.pieces_loop0
  rw [parties_eq]
  refine index_loop _ (fun n (r : Std.Array (alloc.vec.Vec U32) 4#usize) => ∀ l < n, l ≠ me.val →
      Has 2816 (r.val[l]!).val (keyFrom f (C.stream (k l) (Calls.label "trit" (bytes v0.val) 0)) fun s =>
        C.stream (k l) (Calls.label "square-mask" (bytes v0.val) 0) s + if l = 0 then (vals o.val)[s]! else 0))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hI
    have hj' : j.val < 4 := by simpa using hj
    simp only [keygen.key.pieces_loop0.body, e, bind_tc_ok, Stateless.vec_wipe, alloc.vec.Vec.deref_mut, lift]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun l hl ne => hI l (by scalar_tac) ne⟩
    have ne : j.val ≠ me.val := by scalar_tac
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have la : a.slice.val.length = 5635 := by show a.val.length = _; rw [ea, List.length_replicate, hn]
    have lb : b.slice.val.length = 5635 := by show b.val.length = _; rw [eb, List.length_replicate, hn]
    step as ⟨sd, esd⟩
    have ek : bytes sd.val = k j.val := by rw [esd, ← hk j.val hj' ne, getElem!_pos]
    refine spec_bind (key_label_spec v0 _ (by simp)) ?_
    rintro v ⟨ev, lv⟩
    step with stream_spec law sd v.deref a.slice (by simp [lv]) la.le as ⟨A, hA⟩
    step as ⟨sd2, esd2⟩
    have ek2 : bytes sd2.val = k j.val := by rw [esd2, ← hk j.val hj' ne, getElem!_pos]
    refine spec_bind (key_label_spec v0 _ (by simp)) ?_
    rintro v1 ⟨ev1, lv1⟩
    step with stream_spec law sd2 v1.deref b.slice (by simp [lv1]) lb.le as ⟨B, hB⟩
    rw [Stateless.deref_val, ev "trit" rfl, ek, la] at hA
    rw [Stateless.deref_val, ev1 "square-mask" rfl, ek2, lb] at hB
    have put (y : alloc.vec.Vec U32) (hy : Has 2816 y.val (keyFrom f (C.stream (k j.val) (Calls.label "trit" (bytes v0.val) 0))
        fun s => C.stream (k j.val) (Calls.label "square-mask" (bytes v0.val) 0) s + if j.val = 0 then (vals o.val)[s]! else 0))
        (z : alloc.vec.Vec U32) : ∀ l < j.val + 1, l ≠ me.val → Has 2816 ((((r.set j z).set j y).val[l]!).val)
          (keyFrom f (C.stream (k l) (Calls.label "trit" (bytes v0.val) 0)) fun s =>
            C.stream (k l) (Calls.label "square-mask" (bytes v0.val) 0) s + if l = 0 then (vals o.val)[s]! else 0) := by
      intro l hl nl
      rw [Array.set_val_eq, Array.set_val_eq, List.set_set, Nunatak.set_at _ _ _ _ (by simpa using hj')]
      by_cases d : l = j.val
      · rw [if_pos d, d]; exact hy
      · rw [if_neg d]; exact hI l (by omega) nl
    refine key_ite (fun z => ?_) fun z => ?_
    · have z' : j.val = 0 := by scalar_tac
      step with add_reply_loop o ⟨B⟩ hB lo h as ⟨B', hB'⟩
      step with key_from_spec hf (alloc.vec.Vec.deref ⟨A⟩) B'.deref (by rw [Stateless.deref_val]; exact hA)
        (by rw [Stateless.deref_val]; exact hB') as ⟨y, hy⟩
      step
      step as ⟨u, back, eu, eback⟩
      step as ⟨r', er⟩
      exact ⟨_, rfl, by rw [er, eback]; exact put y (by simpa only [z', if_true] using hy) _⟩
    · have z' : j.val ≠ 0 := by scalar_tac
      step with key_from_spec hf (alloc.vec.Vec.deref ⟨A⟩) (alloc.vec.Vec.deref ⟨B⟩) (by rw [Stateless.deref_val]; exact hA)
        (by rw [Stateless.deref_val]; exact hB) as ⟨y, hy⟩
      step
      step as ⟨u, back, eu, eback⟩
      step as ⟨r', er⟩
      exact ⟨_, rfl, by rw [er, eback]; exact put y (by simpa only [z', if_false, add_zero] using hy) _⟩
  · intro it it' r e hI
    simp only [keygen.key.pieces_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

end Refine.StatelessKeygen
