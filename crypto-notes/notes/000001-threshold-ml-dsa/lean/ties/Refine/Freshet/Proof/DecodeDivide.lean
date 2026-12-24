import Refine.Freshet.Proof.DecodeParts
/-! # decode.rs: long division -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Polynomial ControlFlow
open Refine.RangeKeys (fq Red)
open Refine.RangeKeys (sidx vmut' vpush vfill mul_q inverse_spec)

theorem copy_spec (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  rw [e]; exact (WP.spec_ok _).2 rfl

theorem sat_sub (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val :=
  (usize_mk_val _ (by have := a.hBounds; scalar_tac)).trans (by simp)

theorem divide_spec (a : alloc.vec.Vec U32) (b : Slice U32) (ha : Tight a.val) (hb : Tight b.val) (h0 : 0 < b.val.length)
    (hl : a.val.length < Usize.max) : decode.divide a b ⦃ r => Tight r.1.val ∧ Tight r.2.val ∧
      polyOf r.1.val = polyOf a.val / polyOf b.val ∧ polyOf r.2.val = polyOf a.val % polyOf b.val ⦄ := by
  have b0 := hb.ne_zero h0
  unfold decode.divide
  step as ⟨i, hi⟩
  have ei : i.val = b.val.length - 1 := by simpa using hi
  step with sidx as ⟨u, hu⟩
  step with inverse_spec u (hu ▸ hb.1.get _) as ⟨lead, l1, l2⟩
  rw [hu, ei, hb.last h0] at l2
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok]
  have em := sat_sub j b.len
  generalize core.num.Usize.saturating_sub j b.len = m at em ⊢
  replace em : m.val = a.val.length + 1 - b.val.length := by simpa [hj] using em
  step with vfill core.clone.CloneU32 0#u32 m rfl as ⟨z, hz⟩
  unfold decode.divide_loop
  refine loop.spec_decr_nat (fun s => s.1.val.length) (fun s => Tight s.1.val ∧ s.1.val.length ≤ a.val.length ∧ Red s.2.val ∧
    s.2.val.length = m.val ∧ polyOf a.val = polyOf s.2.val * polyOf b.val + polyOf s.1.val ∧
    ∀ j, j + b.val.length ≤ s.1.val.length → (s.2.val[j]!.val : Fq) = 0) _ _ _ ?_
    ⟨ha, le_rfl, by simp [hz, Red], by simp [hz], by simp [hz, polyOf_zeros], fun j _ => by rw [← polyOf_coeff, hz, polyOf_zeros, coeff_zero]⟩
  rintro ⟨s, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  unfold decode.divide_loop.body
  dsimp only
  split
  · have c : b.val.length ≤ s.val.length := by scalar_tac
    have s0 := h1.ne_zero (by omega)
    step as ⟨k, hk⟩
    have ek : k.val = s.val.length - b.val.length := by simpa using hk
    step as ⟨i, hi⟩
    have ei : i.val = s.val.length - 1 := by simpa using hi
    step with vat as ⟨v, hv⟩
    step with mul_q v lead (hv ▸ h1.1.get _) l1 as ⟨w, w1, w2⟩
    rw [hv, ei, h1.last (by omega), l2] at w2
    step with vmut' as ⟨z, back, _, hz⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with vat (back w) k (by simp [hz]; omega) as ⟨w', hw⟩
    rw [hz, get_set (by omega), if_pos rfl] at hw
    subst hw
    step with take_spec s.slice b w' k h1.1 hb.1 w1 (by show _ ≤ s.val.length; omega) as ⟨r, r1, r2, r3⟩
    step with trim_spec ⟨r⟩ r1 as ⟨y, y1, y2⟩
    replace y2 : polyOf y.val = polyOf s.val - monomial k.val (w'.val : Fq) * polyOf b.val := y2.trans r3
    have lt : y.val.length < s.val.length := by
      have := h1.2; have := hb.2
      rw [size_of_ne s0, size_of_ne b0] at *
      rw [y1.2, h1.2, size_lt, y2, w2]
      exact lead_falls s0 b0 (by omega)
    refine ⟨y1, by omega, hz w' ▸ h3.set _ w1, by simp [hz, h4], ?_, fun j hj => ?_, lt⟩
    · rw [hz, polyOf_set (by omega), h6 _ (by omega), y2, h5]; ring_nf
    · rw [hz, get_set (by omega), if_neg (by omega), h6 _ (by omega)]
  · have c : s.val.length < b.val.length := by scalar_tac
    obtain ⟨e1, e2⟩ := div_mod_unique h5 (size_lt.1 (by rw [← h1.2, ← hb.2]; exact c))
    exact (WP.spec_ok _).2 ⟨⟨h3, by rw [← e1, size_div b0, ← ha.2, ← hb.2, h4, em]⟩, h1, e1.symm, e2.symm⟩

theorem less_product_spec (a c b : Slice U32) (ha : Red a.val) (hc : Red c.val) (hb : Red b.val)
    (hl : c.val.length + b.val.length ≤ Usize.max) : decode.less_product a c b ⦃ r => Tight r.val ∧
      polyOf r.val = polyOf a.val - polyOf c.val * polyOf b.val ⦄ := by
  unfold decode.less_product
  step with copy_spec as ⟨o, ho⟩
  apply spec_bind (Pₘ := fun r => Red r.val ∧ polyOf r.val = polyOf a.val ∧ c.val.length + b.val.length ≤ r.val.length)
  · unfold decode.less_product_loop0
    refine loop.spec_decr_nat (fun s => c.val.length + b.val.length - s.val.length) (fun s => Red s.val ∧ polyOf s.val = polyOf a.val)
      _ _ _ ?_ ⟨ho ▸ ha, by rw [ho]⟩
    rintro s ⟨h1, h2⟩
    unfold decode.less_product_loop0.body
    step as ⟨i, hi⟩
    split
    · have : s.val.length < c.val.length + b.val.length := by scalar_tac
      step with vpush as ⟨t, t1, t2⟩
      exact ⟨t1 ▸ h1.append (by simp [Red]), by rw [t1, polyOf_zero, h2], by omega⟩
    · exact (WP.spec_ok _).2 ⟨h1, h2, by scalar_tac⟩
  rintro o1 ⟨h1, h2, h3⟩
  apply spec_bind (Pₘ := fun r => Red r.val ∧ polyOf r.val = polyOf a.val - polyOf c.val * polyOf b.val)
  · unfold decode.less_product_loop1
    refine index_loop _ (fun i (s : alloc.vec.Vec U32) => Red s.val ∧ s.val.length = o1.val.length ∧ polyOf s.val = polyOf a.val -
      (∑ j ∈ Finset.range i, monomial j (c.val[j]!.val : Fq)) * polyOf b.val) _ _ _ _ (by simp) ⟨h1, rfl, by simp [h2]⟩ ?_ ?_
    · rintro i it it' s hi hn ⟨g1, g2, g3⟩
      have hi : i.val < c.val.length := by simpa using hi
      unfold decode.less_product_loop1.body
      simp only [hn, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
      step with sidx as ⟨u, hu⟩
      step with take_spec s.slice b u i g1 hb (hu ▸ hc.get _) (by show _ ≤ s.val.length; omega) as ⟨r, r1, r2, r3⟩
      refine ⟨_, rfl, r1, r2.trans g2, r3.trans ?_⟩
      show polyOf s.val - _ = _
      rw [g3, Finset.sum_range_succ, hu]; ring
    · rintro it it' s hn ⟨g1, _, g3⟩
      unfold decode.less_product_loop1.body
      simp only [hn, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, g1, g3⟩
  rintro o2 ⟨g1, g2⟩
  exact spec_mono (trim_spec o2 g1) fun r hr => ⟨hr.1, hr.2.trans g2⟩

end Refine.Freshet
