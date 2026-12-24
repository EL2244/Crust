import Refine.MoulinHelped.Core.Proof.Shamir.SpecFit
import Refine.MoulinHelped.Core.Proof.Shamir.SpecMixAll
open Refine.Moulin
/-! # Fit::read -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [Fact m.Prime] X in
theorem pts_find_lt {P : ℕ → Bool} {n j : ℕ} (h : (List.range n).find? P = some j) : j < n :=
  List.mem_range.1 (List.mem_of_find?_eq_some h)

omit [Fact m.Prime] X in
/-- The count of the columns before the first one that differs, one column further. -/
theorem pts_count (P : ℕ → Bool) (g : ℕ) :
    ((List.range g).find? P).getD g ≤ g ∧
    ((List.range (g + 1)).find? P).isSome = (((List.range g).find? P).isSome || P g) ∧
    ((List.range (g + 1)).find? P).getD (g + 1) =
      ((List.range g).find? P).getD g + (!((List.range (g + 1)).find? P).isSome).toNat := by
  rw [List.range_succ, List.find?_append]
  rcases h : (List.range g).find? P with _ | j
  · cases c : P g <;> simp [c]
  · simpa using (pts_find_lt h).le

def pts_readTest (opens all length base g : ℕ) (mv rv : List (ZMod m)) (r : ℕ) : Bool :=
  decide (opens ≤ r ∧ mv.getD (all * g + r) 0 ≠ rv.getD (length * (base + r - opens) + g) 0)

omit X in
theorem pts_read_inner (L : Laws I m) (opens all length base g : Usize) (rows : Slice F) (mixed opened : alloc.vec.Vec F)
    (misfit : Bool) (hmg : Goods L mixed.val) (hrg : Goods L rows.val) (hog : Goods L opened.val)
    (hoa : opens.val ≤ all.val) (hml : all.val * g.val + all.val ≤ mixed.val.length)
    (hrl : ∀ r < all.val, opens.val ≤ r → length.val * (base.val + r - opens.val) + g.val < rows.val.length)
    (hba : base.val + all.val ≤ Usize.max) (hopl : opened.val.length + opens.val ≤ Usize.max) :
    shamir.Fit.read_loop0_loop0 I ⟨0#usize, all⟩ opens rows length base all mixed opened misfit g ⦃ p =>
      Goods L p.1.val ∧ p.1.val.map L.val = opened.val.map L.val ++
        (List.range opens.val).map (fun r => (mixed.val.map L.val).getD (all.val * g.val + r) 0) ∧
      p.2 = (misfit || (List.range all.val).any
        (pts_readTest opens.val all.val length.val base.val g.val (mixed.val.map L.val) (rows.val.map L.val))) ⦄ := by
  unfold shamir.Fit.read_loop0_loop0
  have hmr : ∀ r, r < all.val → all.val * g.val + r < mixed.val.length := fun r hr => by omega
  let J : ℕ → alloc.vec.Vec F × Bool → Prop := fun r p => Goods L p.1.val ∧
    p.1.val.map L.val = opened.val.map L.val ++
      (List.range (min r opens.val)).map (fun r => (mixed.val.map L.val).getD (all.val * g.val + r) 0) ∧
    p.2 = (misfit || (List.range r).any
      (pts_readTest opens.val all.val length.val base.val g.val (mixed.val.map L.val) (rows.val.map L.val)))
  refine spec_mono (PointsFit.range_loop _ all.val J (J all.val) ⟨0#usize, all⟩ (opened, misfit) rfl (by simp)
    ⟨hog, by simp, by simp⟩ ?_ ?_) ?_
  · rintro r it it' ⟨op, mf⟩ hr e ⟨j1, j2, j3⟩
    simp only [shamir.Fit.read_loop0_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x, hx⟩
    have hxg : L.good x := hmg x (by rw [hx]; exact List.getElem_mem _)
    have hxv : (mixed.val.map L.val).getD (all.val * g.val + r.val) 0 = L.val x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hmr _ hr), hx]; simp [hi2, hi1]
    have hopl' : op.val.length = opened.val.length + min r.val opens.val := by
      have := congr_arg List.length j2; simpa using this
    split
    · rename_i hro
      have hro' : r.val < opens.val := by scalar_tac
      step as ⟨op', hop'⟩
      have hmin : min (r.val + 1) opens.val = min r.val opens.val + 1 := by omega
      have hT : pts_readTest opens.val all.val length.val base.val g.val (mixed.val.map L.val) (rows.val.map L.val) r.val = false := by
        simp [pts_readTest]; omega
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro y hy; rw [hop'] at hy; simp at hy; rcases hy with hy | hy
        · exact j1 y hy
        · exact hy ▸ hxg
      · rw [hop', List.map_append, j2, hmin, List.range_succ, List.map_append, List.append_assoc]
        simp [min_eq_left (by omega : r.val ≤ opens.val)]
        rw [← hxv]; simp [List.getD_eq_getElem?_getD]
      · rw [List.range_succ, List.any_append, ← Bool.or_assoc, ← j3]; simp [hT]
    · rename_i hro
      have hro' : opens.val ≤ r.val := by scalar_tac
      have hrow := hrl r.val hr hro'
      have hrm : length.val * (base.val + r.val - opens.val) + g.val ≤ Usize.max := by
        have := rows.property; omega
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨t, ht⟩
      have htg : L.good t := hrg t (by rw [ht]; exact List.getElem_mem _)
      have htv : (rows.val.map L.val).getD (length.val * (base.val + r.val - opens.val) + g.val) 0 = L.val t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrow, ht]; simp [hi6, hi5, hi4, hi3]
      have hmin : min (r.val + 1) opens.val = min r.val opens.val := by omega
      refine spec_bind (L.ne x t) ?_
      intro d hd
      have hne : (L.val x ≠ L.val t) ↔ x ≠ t := ⟨fun h e => h (e ▸ rfl), fun h e => h (L.inj hxg htg e)⟩
      have hT1 : pts_readTest opens.val all.val length.val base.val g.val (mixed.val.map L.val) (rows.val.map L.val) r.val =
          decide (L.val x ≠ L.val t) := by
        simp only [pts_readTest]; rw [hxv, htv]; simp [hro']
      have hT : pts_readTest opens.val all.val length.val base.val g.val (mixed.val.map L.val) (rows.val.map L.val) r.val = d := by
        rw [hT1]; cases d
        · have : ¬ (x ≠ t) := fun h => by simpa using hd.2 h
          have e : x = t := by simpa using this
          simp [e]
        · have : x ≠ t := hd.1 rfl
          simpa [hne] using this
      refine (spec_ok _).2 ⟨_, rfl, j1, by rw [j2, hmin], ?_⟩
      rw [List.range_succ, List.any_append, ← Bool.or_assoc, ← j3]; simp [hT]
  · rintro it ⟨op, mf⟩ e hJ
    simp only [shamir.Fit.read_loop0_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  · rintro ⟨op, mf⟩ ⟨j1, j2, j3⟩
    exact ⟨j1, by rw [j2, min_eq_right hoa], j3⟩

/-- read computes FitL.read. -/
@[step] theorem points_Fit_read_spec (L : Laws I m) (F' : shamir.Fit F) (FL : FitL (ZMod m)) (hF : FitIs L F' FL)
    (rows : Slice F) (hg : Goods L rows.val) (hs : 0 < F'.parties.val) (hso : F'.parties.val + F'.opens.val ≤ Usize.max)
    (h64 : 64 * F'.parties.val ≤ Usize.max)
    (hr : rows.val.length = rows.val.length / F'.parties.val * F'.parties.val) (hc : rows.val.length < 2 ^ 32)
    (hm : rows.val.length * F'.weights.val.length ≤ Usize.max) :
    shamir.Fit.read I F' rows ⦃ p => Goods L p.1.val ∧ p.1.val.map L.val = (FL.read (rows.val.map L.val)).1 ∧
      p.2.map (·.val) = (FL.read (rows.val.map L.val)).2 ⦄ := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hF
  have hwl : F'.weights.val.length = FL.weights.length := by rw [← e3, List.length_map]
  unfold shamir.Fit.read
  step as ⟨length, hlen⟩
  step as ⟨i1, hi1⟩
  step as ⟨base, hbase⟩
  step as ⟨rv, hrv⟩
  have hlen' : length.val = rows.val.length / F'.parties.val := by simpa using hlen
  have hlv : length.val * F'.parties.val = rows.val.length := by rw [hlen']; exact hr.symm
  have hle : length.val ≤ rows.val.length := by rw [hlen']; exact Nat.div_le_self _ _
  have hbv : base.val = F'.parties.val + F'.opens.val - F'.weights.val.length := by simpa [hi1] using hbase
  have hbs : base.val ≤ F'.parties.val := by rw [hbv, e2, hwl]; omega
  have h3 : length.val * F'.weights.val.length ≤ Usize.max :=
    le_trans (Nat.mul_le_mul_right _ hle) hm
  have h4 : length.val * base.val ≤ rows.val.length := hlv ▸ Nat.mul_le_mul_left _ hbs
  have h5 : length.val * F'.opens.val ≤ length.val * F'.weights.val.length :=
    Nat.mul_le_mul_left _ (by rw [e2, hwl]; exact e5)
  have hEq : rows.len = rv := by
    apply UScalar.eq_of_val_eq; rw [hrv]; simpa using hlv.symm
  rw [if_pos hEq]
  step as ⟨i3, hi3⟩
  refine spec_bind L.zero ?_
  rintro z ⟨hzg, hzv⟩
  step as ⟨mixed, hmixed⟩
  · exact L.clone z
  simp only [secret_new, bind_tc_ok]
  step as ⟨i4, hi4⟩
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp [hi4]; exact h4)) ?_
  rintro s ⟨hs1, hs2⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, secret_deref_mut, bind_tc_ok]
  have hsl : s.val.length = length.val * base.val := by rw [hs1]; simp [List.slice, hi4]; omega
  have hsg : Goods L s.val := fun x hx => hg x (by rw [hs1] at hx; simp [List.slice] at hx; exact List.mem_of_mem_take hx)
  have hdw : (alloc.vec.Vec.deref F'.weights).val = F'.weights.val := by simp [alloc.vec.Vec.deref]
  have hdiv : s.val.length / length.val ≤ base.val := Nat.div_le_of_le_mul (by rw [hsl])
  refine spec_bind (points_mix_spec L s length _ _ _ hsg ?_ ?_ ?_ ?_ ?_) ?_
  · rw [hdw]; exact e4
  · intro x hx
    have hx' : x ∈ mixed.val := hx
    rw [hmixed] at hx'
    rw [(List.mem_replicate.1 hx').2]; exact hzg
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (by rw [hsl]; exact h4) hc)
  · exact le_trans (Nat.mul_le_mul_left 64 (le_trans hdiv hbs)) h64
  · intro g hg r hr
    have hr' : r < F'.weights.val.length := by simpa [alloc.vec.Vec.deref] using hr
    have h1 : F'.weights.val.length * g + r < F'.weights.val.length * length.val := by
      calc _ < F'.weights.val.length * g + F'.weights.val.length := by omega
        _ = F'.weights.val.length * (g + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hg
    have h2 : F'.weights.val.length * length.val ≤ Usize.max := by rw [mul_comm]; exact h3
    simp [Array.make]
    omega
  · rintro x ⟨hxl, hxg, hxv⟩
    step as ⟨i5, hi5⟩
    have hxl' : x.val.length = length.val * F'.weights.val.length := by
      rw [hxl]; show mixed.val.length = _; rw [hmixed]; simp [hi3]
    have hMV : x.val.map L.val = mixL ((rows.val.map L.val).take (length.val * base.val)) length.val FL.weights
        (List.replicate (length.val * FL.weights.length) 0) FL.weights.length 1 := by
      rw [hxv]
      have a1 : s.val.map L.val = (rows.val.map L.val).take (length.val * base.val) := by
        rw [hs1]; simp [List.slice, hi4, List.map_take]
      have a2 : (mixed.slice.val).map L.val = List.replicate (length.val * FL.weights.length) 0 := by
        show mixed.val.map L.val = _; rw [hmixed]; simp [hi3, hzv, hwl]
      have a3 : (F'.weights.deref.val).map (fun w => w.val.map L.val) = FL.weights := by
        simpa [alloc.vec.Vec.deref] using e3
      simp only [a1, a2, a3, Array.make]
      simp [hwl]
    have hxg : Goods L x.val := hxg
    have hoa : F'.opens.val ≤ F'.weights.len.val := by simp; rw [e2, hwl]; exact e5
    have hba : base.val + F'.weights.len.val ≤ Usize.max := by simp; rw [hbv]; omega
    have hrl : ∀ g < length.val, ∀ r < F'.weights.len.val, F'.opens.val ≤ r →
        length.val * (base.val + r - F'.opens.val) + g < rows.val.length := by
      intro g hg r hr hor
      simp at hr
      have hb' : base.val + r - F'.opens.val + 1 ≤ F'.parties.val := by rw [hbv]; omega
      calc _ < length.val * (base.val + r - F'.opens.val) + length.val := by omega
        _ = length.val * (base.val + r - F'.opens.val + 1) := by ring
        _ ≤ length.val * F'.parties.val := Nat.mul_le_mul_left _ hb'
        _ = _ := hlv
    unfold shamir.Fit.read_loop0
    let P : ℕ → Bool := fun g => (List.range F'.weights.val.length).any
      (pts_readTest F'.opens.val F'.weights.val.length length.val base.val g (x.val.map L.val) (rows.val.map L.val))
    let K : ℕ → alloc.vec.Vec F × Usize → Prop := fun g p => Goods L p.1.val ∧
      p.1.val.length = g * F'.opens.val ∧
      p.1.val.map L.val = (List.range g).flatMap (fun g => (List.range F'.opens.val).map
        (fun r => (x.val.map L.val).getD (F'.weights.val.length * g + r) 0)) ∧
      p.2.val = ((List.range g).find? P).getD g
    have hwc : (alloc.vec.Vec.with_capacity F i5).val = [] := rfl
    refine spec_bind (PointsFit.range_loop _ length.val (fun g p => K g (p.1, p.2.1) ∧ p.2.2 = ((List.range g).find? P).isSome)
      (K length.val) ⟨0#usize, length⟩ (alloc.vec.Vec.with_capacity F i5, 0#usize, false) rfl (by simp)
      ⟨⟨by simp [Goods, hwc], by simp [hwc], by simp [hwc], by simp⟩, by simp⟩ ?_ ?_) ?_
    · rintro g it it' ⟨op, first, mf⟩ hgg e ⟨⟨k1, k2, k3, k4⟩, k5⟩
      simp only [shamir.Fit.read_loop0.body, PointsFit.next] at e ⊢
      simp only [e, bind_tc_ok]
      have hgl : g.val < length.val := hgg
      have hml : F'.weights.len.val * g.val + F'.weights.len.val ≤ ({ slice := x } : alloc.vec.Vec F).val.length := by
        show _ ≤ x.val.length
        rw [hxl']; simp
        calc _ = F'.weights.val.length * (g.val + 1) := by ring
          _ ≤ F'.weights.val.length * length.val := Nat.mul_le_mul_left _ hgl
          _ = _ := mul_comm _ _
      have hopl : op.val.length + F'.opens.val ≤ Usize.max := by
        rw [k2]
        calc g.val * F'.opens.val + F'.opens.val = (g.val + 1) * F'.opens.val := by ring
          _ ≤ length.val * F'.opens.val := Nat.mul_le_mul_right _ hgl
          _ ≤ _ := le_trans h5 h3
      refine spec_bind (pts_read_inner L F'.opens F'.weights.len length base g rows ({ slice := x } : alloc.vec.Vec F) op mf hxg hg k1 hoa hml
        (fun r hr hor => hrl g.val hgl r hr hor) hba hopl) ?_
      rintro ⟨op', mf'⟩ ⟨q1, q2, q3⟩
      have hsx : ({ slice := x } : alloc.vec.Vec F).val = x.val := rfl
      rw [hsx] at q2 q3
      obtain ⟨c1, c2, c3⟩ := pts_count P g.val
      have hmf : mf' = ((List.range (g.val + 1)).find? P).isSome := by
        rw [c2, ← k5]; exact q3
      have hone : (UScalar.cast_fromBool .Usize (¬ mf')).val = (!mf').toNat := by
        rw [UScalar.cast_fromBool_val_eq]; cases mf' <;> rfl
      have hfirst : first.val = ((List.range g.val).find? P).getD g.val := k4
      simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
      have hy : (core.num.Usize.wrapping_add first (UScalar.cast_fromBool .Usize (¬ mf'))).val = first.val + (!mf').toNat := by
        have := Bool.toNat_le (!mf'); have := rows.property
        have : Usize.max < UScalar.size .Usize := by simp [Usize.max, Usize.size]
        rw [core.num.Usize.wrapping_add_val_eq, hone, Nat.mod_eq_of_lt (by omega)]
      refine (spec_ok _).2 ⟨_, rfl, ⟨q1, ?_, ?_, ?_⟩, hmf⟩
      · have := congr_arg List.length q2; simp at this; rw [this, k2]; ring
      · rw [q2, k3, List.range_succ, List.flatMap_append]; simp
      · rw [c3, ← hmf, ← hfirst]; exact hy
    · rintro it ⟨op, first, mf⟩ e ⟨hK, -⟩
      simp only [shamir.Fit.read_loop0.body, PointsFit.next] at e ⊢
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hK⟩
    · rintro ⟨op, mf⟩ ⟨k1, k2, k3, k4⟩
      have hL : (rows.val.map L.val).length / FL.parties = length.val := by rw [List.length_map, ← e1, hlen']
      have hB : FL.parties + FL.opens - FL.weights.length = base.val := by rw [hbv, e1, e2, hwl]
      have hRead : FL.read (rows.val.map L.val) = ((List.range length.val).flatMap (fun g => (List.range FL.opens).map
          (fun r => (x.val.map L.val).getD (FL.weights.length * g + r) 0)),
          (List.range length.val).find? (fun g => (List.range FL.weights.length).any
            (pts_readTest FL.opens FL.weights.length length.val base.val g (x.val.map L.val) (rows.val.map L.val)))) := by
        simp only [FitL.read, hL, hB]
        rw [hMV]
        rfl
      rw [hRead]
      have hP : (fun g => (List.range FL.weights.length).any
          (pts_readTest FL.opens FL.weights.length length.val base.val g (x.val.map L.val) (rows.val.map L.val))) = P := by
        simp only [P, e2, hwl]
      rw [e2, hwl] at k3
      rw [hP, ← k3]
      simp only [Std.uncurry_apply_pair]
      have k4 : mf.val = ((List.range length.val).find? P).getD length.val := k4
      rcases h : (List.range length.val).find? P with _ | j <;> rw [h] at k4
      · rw [if_neg (show ¬ mf < length from fun c => absurd (show mf.val < length.val from c) (by simp [k4])), spec_ok]
        exact ⟨k1, rfl, rfl⟩
      · rw [if_pos (show mf < length from show mf.val < length.val from k4 ▸ pts_find_lt h), spec_ok]
        exact ⟨k1, rfl, congrArg some k4⟩
end Refine.Helped
