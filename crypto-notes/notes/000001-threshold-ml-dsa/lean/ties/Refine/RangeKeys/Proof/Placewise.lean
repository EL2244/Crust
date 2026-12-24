import Refine.RangeKeys.Proof.Decode
import Refine.Nilas.Proof.Strings
/-! # decode.rs: the test place by place -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow Refine.Mldsa

theorem unnamed_spec (x : Slice U32) (named : Slice U8) (hx : ∀ p ∈ x.val, p.val < 256) : decode.unnamed x named ⦃ r =>
    nats r.val = (List.range x.val.length).filter ((nats x.val)[·]! ∉ nats named.val) ⦄ := by
  unfold decode.unnamed decode.unnamed_loop
  refine spec_mono (filter_loop _ (·.val) (fun j => (nats x.val)[j]! ∉ nats named.val) id x.len ?_ ?_) ?_
  · intro i it it' o hi e hl
    unfold decode.unnamed_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < x.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by scalar_tac
    step as ⟨a, ha⟩
    have ca : (UScalar.cast .U8 a).val = (nats x.val)[i.val]! := by
      rw [nats_get, getElem!_pos x.val i.val hi', ← ha, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (hx a (ha ▸ List.getElem_mem _))
    apply spec_bind (Refine.Nilas.place_of_spec named _)
    rintro p ⟨hp, -⟩
    rw [ca] at hp
    cases p with
    | none =>
      simp only [Option.isNone_none, if_true]
      step as ⟨o', ho'⟩
      exact ⟨o', rfl, .inl ⟨decide_eq_true (hp.1 rfl), i, ho', rfl⟩⟩
    | some y =>
      simp only [Option.isNone_some, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨o, rfl, .inr ⟨decide_eq_false fun z => absurd (hp.2 z) nofun, rfl⟩⟩
  · intro it it' o e
    unfold decode.unnamed_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r h
    simpa only [nats_map, List.map_id, Slice.len_val] using h

theorem on_base_spec (b : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (z : U32) (row : Slice U32) (hb : Red b.val)
    (hr : AllRed rows.val) (hz : z.val < q) (hrow : Red row.val) (h64 : b.val.length ≤ 64) (hl : b.val.length ≤ rows.val.length)
    (hn : ∀ j < b.val.length, row.val.length ≤ (rows.val[j]!).val.length) : decode.on_base b rows z row ⦃ r =>
      r = true ↔ blend (rowsOf rows.val) (lagrange (fq b.val) z.val) 0 (fq row.val).length = fq row.val ⦄ := by
  unfold decode.on_base
  apply spec_bind (lagrange_spec b z hb hz)
  rintro w ⟨w0, w1⟩
  have lw : w.val.length = b.val.length := by simpa using congrArg List.length w1
  apply spec_bind (blend_spec rows _ 0#usize row.len hr (by simpa using w0) (by simp; omega) (by simp; omega)
    fun j hj => by simp only [deref_val, lw] at hj; simpa using hn j hj)
  rintro v ⟨v0, v1⟩
  refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 _ row fun x y => by simp) fun r hr' => ?_
  rw [hr', Slice.eq_iff, deref_val, ← fq_inj v0 hrow, v1, deref_val, w1, fq_length]
  simp

theorem exact_spec (x : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (f : Usize) (named : Slice U8) (v : Slice U32)
    (hx : Refine.Nilas.Rising 128 (nats x.val)) (hr : AllRed rows.val) (hv : Red v.val) (hf : f.val ≤ 63)
    (hl : rows.val.length = x.val.length) (hlen : ∀ r ∈ rows.val, r.val.length = v.val.length) :
    decode.exact x rows f named v ⦃ r =>
      r = true ↔ Placewise (nats x.val) (rowsOf rows.val) f.val (nats named.val) (fq v.val) ⦄ := by
  have small : ∀ p ∈ x.val, p.val ≤ 128 := fun p hp => (hx.2 _ (mem_nats hp)).2
  have rx : Red x.val := fun p hp => (small p hp).trans_lt (by decide)
  unfold decode.exact decode.exact_loop
  apply spec_bind (unnamed_spec x named fun p hp => (small p hp).trans_lt (by decide))
  intro K hK
  simp only [Placewise, nats_length, ← hK]
  have kin : ∀ k ∈ K.val, k.val < x.val.length := fun k hk => List.mem_range.1 (List.mem_of_mem_filter (hK ▸ mem_nats hk))
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.1 (by scalar_tac)⟩
  have many : 2 * f.val + 1 ≤ K.val.length := by scalar_tac
  step as ⟨c, hc⟩
  apply spec_bind (picked_spec x _ c (by rw [deref_val]; omega) (by rwa [deref_val]))
  intro B hB
  step as ⟨c', hc'⟩
  apply spec_bind (picked_rows_spec rows _ c' (by rw [deref_val]; omega) (by rw [deref_val]; exact hl ▸ kin))
  intro T hT
  rw [deref_val, hc] at hB
  rw [deref_val, hc'] at hT
  have lB : B.val.length = f.val + 1 := by rw [hB]; simp; omega
  have lT : T.val.length = f.val + 1 := by rw [hT]; simp; omega
  have mem : ∀ u ∈ T.val, u ∈ rows.val := fun u hu => by
    rw [hT] at hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hk)
    rw [getElem!_pos rows.val _ (hl ▸ kin k' hk')]
    exact List.getElem_mem _
  have on (z : U32) (row : Slice U32) (hz : z.val < q) (h1 : Red row.val) (h2 : row.val.length = v.val.length) :=
    on_base_spec B.deref T.deref z row (by rw [deref_val, hB]; exact rx.pick _) (by rw [deref_val]; exact fun u hu => hr u (mem u hu))
      hz h1 (by rw [deref_val]; omega) (by rw [deref_val, deref_val]; omega) fun j hj => by
        rw [deref_val] at hj ⊢
        rw [h2, getElem!_pos T.val j (by omega), hlen _ (mem _ (List.getElem_mem _))]
  simp only [deref_val, hB, hT, fq_pick, rowsOf_pick, fq_eq_points x.val] at on
  apply spec_bind (on 0#u32 v (by decide) hv rfl)
  intro g0 hg
  step as ⟨s, hs⟩
  refine spec_mono (all_loop _ (fun k => let j := (nats K.val)[k]!
    blend (pick (rowsOf rows.val) ((nats K.val).take (f.val + 1)))
      (lagrange (pick (points (nats x.val)) ((nats K.val).take (f.val + 1))) ((nats x.val)[j]! : ℕ)) 0
      (rowsOf rows.val)[j]!.length = (rowsOf rows.val)[j]!) s K.len g0 (by scalar_tac) ?_ ?_) fun r hr' => ?_
  · intro k it it' y _ hk e
    have hk' : k.val < K.val.length := by simpa using hk
    unfold decode.exact_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    have jx : j.val < x.val.length := kin j (hj ▸ List.getElem_mem _)
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    have mu : u ∈ rows.val := hu ▸ List.getElem_mem _
    apply spec_bind (on z _ (rx z (hz ▸ List.getElem_mem _)) (by rw [deref_val]; exact hr u mu) (by rw [deref_val]; exact hlen u mu))
    intro t ht
    rw [deref_val, hz, hu, ← getElem!_pos x.val j.val jx, ← getElem!_pos rows.val j.val (by omega), ← nats_get, ← rowsOf_get] at ht
    rw [nats_get K.val, getElem!_pos K.val k.val hk', ← hj]
    split
    · exact (spec_ok _).2 ⟨_, rfl, (and_iff_left (ht.1 ‹_›)).symm⟩
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun c => absurd (ht.2 c.2) ‹_›⟩
  · intro it it' y e
    unfold decode.exact_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rw [hr', hg, and_iff_right many]
  refine and_congr (by simp) ⟨fun h j hj => ?_, fun h k h1 h2 => h _ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    rw [List.length_drop, nats_length] at hk
    rw [List.getElem_drop, ← getElem!_pos (nats K.val) _ (by rw [nats_length]; omega)]
    exact h _ (by omega) (by simp; omega)
  · have h2' : k < (nats K.val).length := by simpa using h2
    rw [getElem!_pos (nats K.val) k h2']
    exact List.mem_drop_iff_getElem.2 ⟨k - (f.val + 1), by omega, by congr 1; omega⟩

end Refine.RangeKeys
