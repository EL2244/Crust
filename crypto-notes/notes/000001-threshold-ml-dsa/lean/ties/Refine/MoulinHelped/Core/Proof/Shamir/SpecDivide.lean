import Refine.MoulinHelped.Core.Proof.Shamir.SpecCoef
/-! # Fit::coefficients -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
theorem pts_below_spec (L : Laws I m) (base : alloc.vec.Vec F) (hb : Goods L base.val) (a : F) (ha : L.good a) (below : F)
    (hw : L.good below) :
    shamir.Fit.coefficients_loop1_loop0 I ⟨0#usize, base.len⟩ base a below ⦃ r => L.good r ∧
      L.val r = L.val below * belowL (base.val.map L.val) (L.val a) ⦄ := by
  unfold shamir.Fit.coefficients_loop1_loop0
  let J : ℕ → F → Prop := fun k b => L.good b ∧ L.val b = L.val below *
    ((((base.val.map L.val).take k).filter (· ≠ L.val a)).map (L.val a - ·)).prod
  refine spec_mono (PointsFit.range_loop _ base.val.length J (J base.val.length) ⟨0#usize, base.len⟩ below (by simp)
    (by simp) ⟨hw, by simp⟩ ?_ ?_) ?_
  · rintro k it it' b hk e ⟨j1, j2⟩
    simp only [shamir.Fit.coefficients_loop1_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    step as ⟨t, ht⟩
    have gt : L.good t := hb t (by rw [ht]; exact List.getElem_mem _)
    have hv : (base.val.map L.val).take (k.val + 1) = (base.val.map L.val).take k.val ++ [L.val t] := by
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hk, ht]; rfl
    refine spec_bind (L.ne t a) ?_
    intro d hd
    by_cases hdt : d = true
    · rw [if_pos hdt]
      have hne : t ≠ a := hd.1 hdt
      have hne' : L.val t ≠ L.val a := fun h => hne (L.inj gt ha h)
      step as ⟨t1, ht1⟩
      have e1 : t1 = t := by rw [ht1, ht]
      subst e1
      refine spec_bind (L.sub a t1 ha gt) ?_
      rintro t2 ⟨g2, v2⟩
      refine spec_bind (L.mul b t2 j1 g2) ?_
      rintro b' ⟨g3, v3⟩
      refine (spec_ok _).2 ⟨_, rfl, g3, ?_⟩
      rw [v3, j2, v2, hv, List.filter_append, List.map_append, List.prod_append]
      simp [hne', mul_assoc]
    · rw [if_neg hdt]
      have heq : t = a := by
        by_contra h; exact hdt (hd.2 h)
      refine (spec_ok _).2 ⟨_, rfl, j1, ?_⟩
      rw [j2, hv, List.filter_append, List.map_append, List.prod_append, heq]
      simp
  · rintro it b e hJ
    simp only [shamir.Fit.coefficients_loop1_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  · rintro b ⟨j1, j2⟩
    refine ⟨j1, ?_⟩
    rw [j2, List.take_of_length_le (by simp), belowL]

omit X in
theorem pts_quot_spec (L : Laws I m) (all : alloc.vec.Vec F) (hag : Goods L all.val) (weights : alloc.vec.Vec (alloc.vec.Vec F))
    (hwg : ∀ w ∈ weights.val, Goods L w.val) (a ov q : F) (ga : L.good a) (go : L.good ov) (gq : L.good q) (f : ℕ)
    (hal : all.val.length = f + 2) (hwl : weights.val.length = f + 1)
    (hwf : ∀ w ∈ weights.val, w.val.length + 1 ≤ Usize.max) (c : Usize) (hc : c.val = f + 1) (hq : L.val q = 0) :
    shamir.Fit.coefficients_loop1_loop1 I all weights a q ov c ⦃ w' => (∀ v ∈ w'.val, Goods L v.val) ∧
      w'.val.map (fun v => v.val.map L.val) = (List.range (f + 1)).map (fun j =>
        (weights.val.map (fun v => v.val.map L.val)).getD j [] ++
          [quotV (all.val.map L.val) (L.val a) (f + 1 - j) j * L.val ov]) ⦄ := by
  unfold shamir.Fit.coefficients_loop1_loop1
  set W := weights.val.map (fun v => v.val.map L.val) with hW
  set qv := fun j => quotV (all.val.map L.val) (L.val a) (f + 1 - j) j with hqv
  refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => (∀ v ∈ x.1.val, Goods L v.val) ∧ L.good x.2.1 ∧
    x.2.2.val ≤ f + 1 ∧ L.val x.2.1 = quotV (all.val.map L.val) (L.val a) (f + 1 - x.2.2.val) x.2.2.val ∧
    x.1.val.map (fun v => v.val.map L.val) = (List.range (f + 1)).map (fun j =>
      W.getD j [] ++ (if x.2.2.val ≤ j then [qv j * L.val ov] else []))) _ _ _ ?_ ?_
  · rintro ⟨w, q', c'⟩ ⟨h1, h2, h3, h4, h6⟩
    dsimp only at h1 h2 h3 h4 h6
    simp only [shamir.Fit.coefficients_loop1_loop1.body]
    split
    · rename_i hc0
      have hc0' : 0 < c'.val := by scalar_tac
      step as ⟨c1, hc1⟩
      step as ⟨i, hi⟩
      have hiv : i.val = c'.val := by omega
      step as ⟨t, ht⟩
      have gt : L.good t := hag t (by rw [ht]; exact List.getElem_mem _)
      refine spec_bind (L.mul a q' ga h2) ?_
      rintro t1 ⟨g1, vt1⟩
      refine spec_bind (L.add t t1 gt g1) ?_
      rintro q1 ⟨gq1, vq1⟩
      have hwlen : w.val.length = f + 1 := by simpa using congr_arg List.length h6
      have hc1v : c1.val = c'.val - 1 := by simpa using hc1
      have hc1l : c1.val < w.val.length := by omega
      step as ⟨v, back, hv, hback⟩
      refine spec_bind (L.mul q1 ov gq1 go) ?_
      rintro t2 ⟨g2, v2⟩
      have hvw : v.val.map L.val = W.getD c1.val [] := by
        have := congr_arg (fun l => l.getD c1.val []) h6
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show c1.val < f + 1 by omega),
          List.getElem?_eq_getElem hc1l, Option.map_some, Option.getD_some, if_neg (show ¬ c'.val ≤ c1.val by omega),
          List.append_nil] at this
        rw [hv]; exact this
      have hvl : v.val.length + 1 ≤ Usize.max := by
        have := congr_arg List.length hvw
        rw [List.length_map] at this
        rw [this, hW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
        simpa using hwf _ (List.getElem_mem _)
      step as ⟨v1, hv1⟩
      subst hback
      have hsv : (w.set c1 v1).val = w.val.set c1.val v1 := by simp [alloc.vec.Vec.set_val_eq]
      have hvm : v ∈ w.val := by rw [hv]; exact List.getElem_mem _
      have htv : L.val t = (all.val.map L.val).getD (c1.val + 1) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), ht]; simp [hi]
      refine ⟨?_, gq1, by omega, ?_, ?_, by omega⟩
      · intro y hy
        rw [hsv] at hy
        rcases List.mem_or_eq_of_mem_set hy with hy | hy
        · exact h1 y hy
        · subst hy; rw [hv1]; intro z hz; simp at hz; rcases hz with hz | hz
          · exact h1 v hvm z hz
          · exact hz ▸ g2
      · rw [vq1, vt1, h4, htv, show f + 1 - c1.val = (f + 1 - c'.val) + 1 by omega, quotV,
          show c1.val + 1 = c'.val by omega]
      · rw [hsv, List.map_set, h6]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        rw [List.getElem_set]
        simp only [List.getElem_map, List.getElem_range]
        split
        · rename_i hjc
          subst hjc
          rw [hv1, List.map_append, hvw, if_pos le_rfl, List.map_singleton, v2, vq1, vt1, h4, htv]
          simp only [hqv]
          rw [show f + 1 - c1.val = (f + 1 - c'.val) + 1 by omega, quotV, show c1.val + 1 = c'.val by omega]
        · rename_i hjc
          have : (c'.val ≤ j) ↔ (c1.val ≤ j) := by omega
          simp [this]
    · rename_i hc0
      have hc0' : c'.val = 0 := by scalar_tac
      refine (spec_ok _).2 ⟨h1, ?_⟩
      rw [h6, hc0']; simp [hqv]
  · refine ⟨hwg, gq, by simp [hc], by simp [hc, hq, quotV], ?_⟩
    dsimp only
    apply List.ext_getElem (by simp [hwl])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hj : j < f + 1 := by simpa using h2
    rw [if_neg (by omega), List.append_nil, hW, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using h1)]
    simp

omit X [Fact m.Prime] in
theorem pts_empties_spec (base : alloc.vec.Vec F) (n : Usize) (w : alloc.vec.Vec (alloc.vec.Vec F)) (hw : w.val = []) :
    shamir.Fit.coefficients_loop0 ⟨0#usize, n⟩ base w ⦃ r => r.val.length = n.val ∧ ∀ v ∈ r.val, v.val = [] ⦄ := by
  unfold shamir.Fit.coefficients_loop0
  refine spec_mono (PointsFit.range_loop _ n.val (fun k (r : alloc.vec.Vec (alloc.vec.Vec F)) => r.val.length = k ∧
    ∀ v ∈ r.val, v.val = []) _ ⟨0#usize, n⟩ w rfl (by simp) ⟨by simp [hw], by simp [hw]⟩ ?_ ?_) (fun r h => h)
  · rintro k it it' r hk e ⟨j1, j2⟩
    simp only [shamir.Fit.coefficients_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    have hwc : (alloc.vec.Vec.with_capacity F base.len).val = [] := rfl
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', j1], fun v hv => ?_⟩
    rw [hr'] at hv; simp at hv; rcases hv with hv | hv
    · exact j2 v hv
    · rw [hv, hwc]
  · rintro it r e hJ
    simp only [shamir.Fit.coefficients_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩

omit X in
theorem pts_weights_spec (L : Laws I m) (degree : Usize) (base all : alloc.vec.Vec F) (hbg : Goods L base.val)
    (hag : Goods L all.val) (hal : all.val.length = degree.val + 2) (hd : degree.val + 1 ≤ Usize.max)
    (w : alloc.vec.Vec (alloc.vec.Vec F)) (hwl : w.val.length = degree.val + 1) (hw : ∀ v ∈ w.val, v.val = []) :
    shamir.Fit.coefficients_loop1 I ⟨0#usize, base.len⟩ degree base all w ⦃ r => (∀ v ∈ r.val, Goods L v.val) ∧
      r.val.map (fun v => v.val.map L.val) = (List.range (degree.val + 1)).map (fun c => (base.val.map L.val).map
        (fun a => quotV (all.val.map L.val) a (degree.val + 1 - c) c * (belowL (base.val.map L.val) a)⁻¹)) ⦄ := by
  unfold shamir.Fit.coefficients_loop1
  set B := base.val.map L.val with hB
  let J : ℕ → alloc.vec.Vec (alloc.vec.Vec F) → Prop := fun k r => (∀ v ∈ r.val, Goods L v.val) ∧
    r.val.map (fun v => v.val.map L.val) = (List.range (degree.val + 1)).map (fun c => (B.take k).map
      (fun a => quotV (all.val.map L.val) a (degree.val + 1 - c) c * (belowL B a)⁻¹))
  refine spec_mono (PointsFit.range_loop _ base.val.length J (J base.val.length) ⟨0#usize, base.len⟩ w (by simp) (by simp)
    ⟨fun v hv => by rw [hw v hv]; simp [Goods], ?_⟩ ?_ ?_) ?_
  · apply List.ext_getElem (by simp [hwl])
    intro j h1 h2
    simp [hw _ (List.getElem_mem _)]
    cases j <;> simp
  · rintro k it it' r hk e ⟨j1, j2⟩
    simp only [shamir.Fit.coefficients_loop1.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    have hkl : k.val < base.val.length := hk
    step as ⟨a, ha⟩
    have ga : L.good a := hbg a (by rw [ha]; exact List.getElem_mem _)
    refine spec_bind L.one ?_
    rintro one ⟨g1, v1⟩
    refine spec_bind L.zero ?_
    rintro z ⟨gz, vz⟩
    refine spec_bind (pts_below_spec L base hbg a ga one g1) ?_
    rintro b1 ⟨gb, Rust.bytes⟩
    refine spec_bind (L.inv b1 gb) ?_
    rintro ov ⟨gov, vov⟩
    step as ⟨c, hc⟩
    have hrl : r.val.length = degree.val + 1 := by simpa using congr_arg List.length j2
    have hlen : ∀ v ∈ r.val, v.val.length = k.val := by
      intro v hv
      have hm : v.val.map L.val ∈ r.val.map (fun v => v.val.map L.val) := List.mem_map_of_mem hv
      rw [j2] at hm
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨c', _, hc'⟩ := hm
      have := congr_arg List.length hc'
      simp [hB] at this; omega
    have hbl := base.property
    refine spec_bind (pts_quot_spec L all hag r j1 a ov z ga gov gz degree.val hal hrl
      (fun v hv => by rw [hlen v hv]; omega) c (by simpa using hc) vz) ?_
    rintro r' ⟨q1, q2⟩
    refine (spec_ok _).2 ⟨_, rfl, q1, ?_⟩
    have hBk : B.take (k.val + 1) = B.take k.val ++ [L.val a] := by
      rw [List.take_add_one, hB, List.getElem?_map, List.getElem?_eq_getElem hkl, ha]; rfl
    rw [q2, j2, hBk]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < degree.val + 1 := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, List.map_append, List.map_singleton]
    rw [vov, Rust.bytes, v1, one_mul]
  · rintro it r e hJ
    simp only [shamir.Fit.coefficients_loop1.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  · rintro r ⟨j1, j2⟩
    exact ⟨j1, by rw [j2, List.take_of_length_le (by simp [hB])]⟩

/-- coefficients opens all coefficients. -/
@[step] theorem points_Fit_coefficients_spec (L : Laws I m) (parties : Slice U8) (degree : Usize)
    (h : degree.val + 1 ≤ parties.val.length) (h2 : degree.val + 2 ≤ Usize.max) :
    shamir.Fit.coefficients I parties degree ⦃ F' => FitIs L F' (FitL.coefficients (parties.val.map (·.val)) degree.val) ⦄ := by
  unfold shamir.Fit.coefficients
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  step with points_numbers_spec L s as ⟨base, hbg, hbv⟩
  have hbl : base.val.length = degree.val + 1 := by
    have := congr_arg List.length hbv; simp [numL, hs, List.slice, hi] at this; omega
  have hdb : (alloc.vec.Vec.deref base).val = base.val := by simp [alloc.vec.Vec.deref]
  have hsl := parties.property
  step with pts_product_spec L (alloc.vec.Vec.deref base) (by rw [hdb]; exact hbg) (by rw [hdb]; omega) as ⟨all, hag, hav⟩
  rw [hdb] at hav
  have hal : all.val.length = degree.val + 2 := by
    have := congr_arg List.length hav; rw [List.length_map, productL_length, List.length_map] at this; omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (pts_empties_spec base i2 (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i1) rfl) ?_
  rintro w1 ⟨hw1l, hw1⟩
  refine spec_bind (pts_weights_spec L degree base all hbg hag hal (by omega) w1 (by simp [hw1l, hi2]) hw1) ?_
  rintro w2 ⟨g2, hw2⟩
  have hw2l : w2.val.length = degree.val + 1 := by simpa using congr_arg List.length hw2
  refine spec_mono (points_Fit_new_spec L parties degree w2 h g2 (by rw [hw2l]; omega)) ?_
  intro F' hF'
  convert hF' using 2
  unfold FitL.coefficients
  congr 1
  rw [hw2, hav, hbv, coefL]
  simp [hs, List.slice, hi, numL, List.map_take]

end Refine.Helped
