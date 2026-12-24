import Refine.MoulinMajorityFull.Proof.FieldRootsCodeFrom
import Refine.MoulinMajorityFull.Proof.FieldRootsCodeHalf
open Moulin Moulin.Proof
noncomputable section
namespace Refine.MoulinMajorityFull.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

def rootGet (y : Fp) : Fp := (if y ≠ 0 ∧ IsSquare y then some (sqrtLow y)⁻¹ else none).getD 0

theorem roots_or_zero (r : Option U64) (y : Fp)
    (h : r.map fpOf = if y ≠ 0 ∧ IsSquare y then some (sqrtLow y)⁻¹ else none) (hu : ∀ u, r = some u → FpOk u) :
    field.or_zero r ⦃ z => FpOk z ∧ fpOf z = rootGet y ⦄ := by
  unfold field.or_zero rootGet
  cases r with
  | none =>
    simp only [spec_ok]
    rw [← h]; exact ⟨by unfold FpOk field.Fp.ZERO; simp, by simp [fpOf, field.Fp.ZERO]⟩
  | some u =>
    simp only [spec_ok]
    rw [← h]; exact ⟨hu u rfl, by simp⟩

theorem roots_many_inner_spec (xs w : Array U64 8#usize) (roots : alloc.vec.Vec U64) (l : Usize) (pre : List U64)
    (hxs : ∀ k < 8, FpOk (lane xs k))
    (hw : ∀ k < 8, FpOk (lane w k) ∧ fpOf (lane w k) = fpOf (lane xs k) ^ 62853127)
    (hl : l.val ≤ 8) (hcap : pre.length + 8 ≤ Usize.max)
    (hr : roots.val.length = pre.length + l.val ∧
      roots.val.map fpOf = pre.map fpOf ++ (List.range l.val).map (fun k => rootGet (fpOf (lane xs k))) ∧
      ∀ u ∈ roots.val, FpOk u) :
    field.Fp.inverse_roots_loop0_loop0 roots xs w l ⦃ r => r.val.length = pre.length + 8 ∧
      r.val.map fpOf = pre.map fpOf ++ (List.range 8).map (fun k => rootGet (fpOf (lane xs k))) ∧
      ∀ u ∈ r.val, FpOk u ⦄ := by
  unfold field.Fp.inverse_roots_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec U64 × Usize => 8 - p.2.val)
    (inv := fun p : alloc.vec.Vec U64 × Usize => p.2.val ≤ 8 ∧ p.1.val.length = pre.length + p.2.val ∧
      p.1.val.map fpOf = pre.map fpOf ++ (List.range p.2.val).map (fun k => rootGet (fpOf (lane xs k))) ∧
      ∀ u ∈ p.1.val, FpOk u)
  · rintro ⟨roots, l⟩ ⟨hl, hlen, hmap, hok⟩
    simp only at hl hlen hmap hok ⊢
    unfold field.Fp.inverse_roots_loop0_loop0.body
    split
    · have hl8 : l.val < 8 := by scalar_tac
      step*
      have hf : f = lane xs l.val := by rw [f_post, roots_lane_eq]
      have hf1 : f1 = lane w l.val := by rw [f1_post, roots_lane_eq]
      step with roots_inverse_root_from_spec f f1 (hf ▸ hxs _ hl8) (hf1 ▸ (hw _ hl8).1)
        (by rw [hf, hf1]; exact (hw _ hl8).2) as ⟨o, ho, hou⟩
      step with roots_or_zero o (fpOf f) ho hou as ⟨f2, hf2, hf2v⟩
      step*
      refine ⟨by omega, by rw [roots1_post, List.length_append, hlen, l1_post]; simp; omega, ?_, ?_, by omega⟩
      · rw [roots1_post, l1_post, List.map_append, hmap, List.range_succ, List.map_append, List.append_assoc]
        simp [hf2v, hf]
      · intro u hu
        rw [roots1_post] at hu
        rcases List.mem_append.1 hu with h | h
        · exact hok u h
        · simp at h; rw [h]; exact hf2
    · step*
  · exact ⟨hl, hr⟩

theorem roots_make_lane (a : Array U64 8#usize) (l : List U64) (ha : a.val = l) (k : ℕ) :
    lane a k = l.getD k 0#u64 := by simp [lane, ha]

theorem roots_take_block (vs : List U64) (i : ℕ) (hi : i + 8 ≤ vs.length) (g : U64 → Fp) (lanes : ℕ → U64)
    (hl : ∀ k (h : k < 8), lanes k = vs[i + k]'(by omega)) :
    (vs.take (i + 8)).map g = (vs.take i).map g ++ (List.range 8).map (fun k => g (lanes k)) := by
  rw [List.take_add, List.map_append]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [hl n (by simpa using h2)]

theorem roots_many_outer_spec (values : Slice field.Fp) (roots : alloc.vec.Vec U64) (whole i : Usize)
    (hv : ∀ x ∈ values.val, FpOk x) (hwhole : whole.val = values.val.length / 8 * 8)
    (hi : i.val ≤ whole.val) (hi8 : i.val % 8 = 0) (hlen : roots.val.length = i.val)
    (hmap : roots.val.map fpOf = (values.val.take i.val).map (fun x => rootGet (fpOf x)))
    (hok : ∀ u ∈ roots.val, FpOk u) :
    field.Fp.inverse_roots_loop0 values roots whole i ⦃ r => r.2.val = whole.val ∧ r.1.val.length = whole.val ∧
      r.1.val.map fpOf = (values.val.take whole.val).map (fun x => rootGet (fpOf x)) ∧ ∀ u ∈ r.1.val, FpOk u ⦄ := by
  unfold field.Fp.inverse_roots_loop0
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec U64 × Usize => whole.val - p.2.val)
    (inv := fun p : alloc.vec.Vec U64 × Usize => p.2.val ≤ whole.val ∧ p.2.val % 8 = 0 ∧ p.1.val.length = p.2.val ∧
      p.1.val.map fpOf = (values.val.take p.2.val).map (fun x => rootGet (fpOf x)) ∧ ∀ u ∈ p.1.val, FpOk u)
  · rintro ⟨roots, i⟩ ⟨hi, hi8, hlen, hmap, hok⟩
    simp only at hi hi8 hlen hmap hok ⊢
    unfold field.Fp.inverse_roots_loop0.body
    split
    · have hlv : values.val.length ≤ Usize.max := by scalar_tac
      have hwi : i.val + 8 ≤ whole.val := by
        have := ‹i < whole›; have : whole.val % 8 = 0 := by rw [hwhole]; omega
        scalar_tac
      have hi8v : i.val + 8 ≤ values.val.length := by rw [hwhole] at hwi; omega
      step*
      · intro k hk
        rw [roots_make_lane _ [f, f1, f2, f3, f4, f5, f6, f7] (by simp [Array.make])]
        interval_cases k <;> simp <;> subst_vars <;> exact hv _ (List.getElem_mem _)
      have hlanes : ∀ k (h : k < 8), lane (Array.make 8#usize [f, f1, f2, f3, f4, f5, f6, f7] (by simp)) k =
          values.val[i.val + k]'(by omega) := by
        intro k hk
        rw [roots_make_lane _ [f, f1, f2, f3, f4, f5, f6, f7] (by simp [Array.make])]
        interval_cases k <;> simp <;> subst_vars <;> congr 1
      have hxs8 : ∀ k < 8, FpOk (lane (Array.make 8#usize [f, f1, f2, f3, f4, f5, f6, f7] (by simp)) k) := by
        intro k hk; rw [hlanes k hk]; exact hv _ (List.getElem_mem _)
      step with roots_many_inner_spec _ w roots 0#usize roots.val hxs8 w_post (by simp) (by rw [hlen]; omega)
        ⟨by simp, by simp, hok⟩ as ⟨roots1, hr1, hr2, hr3⟩
      step*
      refine ⟨by omega, by omega, by rw [hr1, hlen]; omega, ?_, hr3, by omega⟩
      rw [hr2, hmap, i8_post, roots_take_block values.val i.val hi8v (fun x => rootGet (fpOf x)) _ hlanes]
    · step*
  · exact ⟨hi, hi8, hlen, hmap, hok⟩

theorem roots_many_rest_spec (values : Slice field.Fp) (roots : alloc.vec.Vec U64) (i : Usize)
    (hv : ∀ x ∈ values.val, FpOk x) (hi : i.val ≤ values.val.length) (hlen : roots.val.length = i.val)
    (hmap : roots.val.map fpOf = (values.val.take i.val).map (fun x => rootGet (fpOf x)))
    (hok : ∀ u ∈ roots.val, FpOk u) :
    field.Fp.inverse_roots_loop1 values roots i ⦃ r =>
      r.val.map fpOf = values.val.map (fun x => rootGet (fpOf x)) ∧ ∀ u ∈ r.val, FpOk u ⦄ := by
  unfold field.Fp.inverse_roots_loop1
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec U64 × Usize => values.val.length - p.2.val)
    (inv := fun p : alloc.vec.Vec U64 × Usize => p.2.val ≤ values.val.length ∧ p.1.val.length = p.2.val ∧
      p.1.val.map fpOf = (values.val.take p.2.val).map (fun x => rootGet (fpOf x)) ∧ ∀ u ∈ p.1.val, FpOk u)
  · rintro ⟨roots, i⟩ ⟨hi, hlen, hmap, hok⟩
    simp only at hi hlen hmap hok ⊢
    unfold field.Fp.inverse_roots_loop1.body
    dsimp only
    split
    · have hil : i.val < values.val.length := by scalar_tac
      step*
      step with roots_inverse_root_spec' f (by rw [f_post]; exact hv _ (List.getElem_mem _)) as ⟨o, ho, hou⟩
      step with roots_or_zero o (fpOf f) ho hou as ⟨f1, hf1, hf1v⟩
      step*
      refine ⟨by omega, by rw [roots1_post, List.length_append, hlen, i2_post]; simp, ?_, ?_, by omega⟩
      · rw [roots1_post, i2_post, List.map_append, hmap, List.take_succ_eq_append_getElem hil, List.map_append]
        simp [hf1v, f_post]
      · intro u hu
        rw [roots1_post] at hu
        rcases List.mem_append.1 hu with h | h
        · exact hok u h
        · simp at h; rw [h]; exact hf1
    · have hie : i.val = values.val.length := by have := ‹¬i < Slice.len values›; scalar_tac
      step*
      rw [hie, List.take_length] at hmap
      exact ⟨hmap, hok⟩
  · exact ⟨hi, hlen, hmap, hok⟩

theorem roots_inverse_roots_spec' (v : Slice field.Fp) (hv : ∀ x ∈ v.val, FpOk x) :
    field.Fp.inverse_roots v ⦃ r =>
      r.val.map fpOf = v.val.map (fun x => rootGet (fpOf x)) ∧ ∀ u ∈ r.val, FpOk u ⦄ := by
  unfold field.Fp.inverse_roots
  step*
  have hw : whole.val = v.val.length / 8 * 8 := by rw [whole_post, i2_post]; simp
  step with roots_many_outer_spec v (alloc.vec.Vec.with_capacity U64 v.len) whole 0#usize hv hw (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨roots1, i3, hi3, hlen1, hmap1, hok1⟩
  exact roots_many_rest_spec v roots1 i3 hv (by rw [hi3, hw]; omega) (by rw [hlen1, hi3]) (by rw [hmap1, hi3]) hok1
end Refine.MoulinMajorityFull.Roots
