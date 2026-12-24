import Refine.Pingo.Proof.Fold.Base
/-! # whole, spin, within and put -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Scalar

theorem intsAre_get {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) (i : ℕ) (hi : i < n) (hl : i < l.length) :
    l[i].val = x ⟨i, hi⟩ := by
  have := congrArg (·[i]?) h
  simpa [ints, hl, hi] using this
theorem intsAre_of {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (hl : l.length = n) (h : ∀ i : Fin n, (l[i.val]!).val = x i) :
    IntsAre l x := by
  refine List.ext_getElem (by simpa) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  simpa [ints, getElem!_pos l i (hl ▸ hi)] using h ⟨i, hi⟩

theorem zeros64 (N : Usize) (j : ℕ) : ((Array.repeat N 0#i64).val[j]!).val = 0 := by
  by_cases h : j < N.val <;> simp [h]
  rfl
theorem whole_spec (k : Std.Array I64 128#usize) {κ} (hk : IntsAre k.val κ) (hb : ∀ t, |κ t| < 2 ^ 63) :
    relation.whole k ⦃ r => IntsAre r.val (Relation.whole κ) ⦄ := by
  unfold relation.whole relation.whole_loop
  have n : params.KAPPA.val = 128 := by simp [params.KAPPA]
  have z0 := zeros64 256#usize
  generalize Array.repeat 256#usize 0#i64 = z at z0 ⊢
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  refine index_loop _ (fun j (x : Std.Array I64 256#usize) => 1 ≤ j ∧ ∀ i : Fin 256, (x.val[i.val]!).val =
    if i.val < j ∨ 256 - j < i.val then Relation.whole κ i else 0) _ _ _ _ (by simp [n]) ?_ ?_ ?_
  · refine ⟨le_rfl, fun i => ?_⟩
    rw [ho, getElem!_pos _ _ (by simp)]
    simp only [Array.set_val_eq, List.getElem_set]
    by_cases c : i.val = 0
    · rw [if_pos (by simp [c]), if_pos (by simp [c]), ha, intsAre_get hk 0 (by omega)]
      simp [Relation.whole, c]
    · rw [if_neg (by simp; omega), if_neg (by simp; omega), ← getElem!_pos, z0]
  · intro t it it' x ht e ⟨h1, hx⟩
    rw [n] at ht
    simp only [relation.whole_loop.body, e, bind_tc_ok]
    step as ⟨b, hb1⟩
    step as ⟨x1, hx1⟩
    step as ⟨c, hc⟩
    step as ⟨j, hj⟩
    have vc : c.val = κ ⟨t.val, ht⟩ := hc ▸ intsAre_get hk _ ht _
    have := abs_lt.1 (hb ⟨t.val, ht⟩)
    step as ⟨d, hd⟩
    step as ⟨x2, hx2⟩
    refine ⟨_, rfl, by omega, fun i => ?_⟩
    have := hx i
    rw [getElem!_pos _ _ (by simp)] at this
    rw [hx2, hx1, getElem!_pos _ _ (by simp)]
    simp only [Array.set_val_eq, List.getElem_set]
    split_ifs with c1 c2 c3 c4 c5 <;> try omega
    · rw [hd, vc, Relation.whole, dif_neg (by omega), dif_pos (by omega)]; congr 2; exact Fin.ext (by simp; omega)
    · rw [hb1, intsAre_get hk _ ht, Relation.whole, dif_pos (by omega)]; congr 1; exact Fin.ext c3
  · intro it it' x e ⟨_, hx⟩
    simp only [relation.whole_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, intsAre_of (by simp) fun i => ?_⟩
    rw [hx, n]
    split_ifs with c
    · rfl
    · rw [Relation.whole, dif_neg (by omega), dif_neg (by omega)]

/-- The term that coefficient e of the challenge adds at place i. -/
def spinTerm (y : Fin 256 → ℤ) (a : ℕ → F) (i : ℕ) (e : ℕ) : F :=
  if h : e < 256 then (if e ≤ i then (y ⟨e, h⟩ : F) else -y ⟨e, h⟩) * a ((i + 256 - e) % 256) else 0
theorem spin_sum (y : Fin 256 → ℤ) (a : Fin 256 → F) (i : Fin 256) :
    ∑ e ∈ Finset.range 256, spinTerm y (fun j => (List.ofFn a)[j]!) i e = Relation.spin y a i := by
  rw [Relation.spin, ← Fin.sum_univ_eq_sum_range (spinTerm y _ i) 256, ← Equiv.sum_comp (Equiv.subLeft i)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have v : (i - e).val = (256 - e.val + i.val) % 256 := Fin.val_sub i e
  have w : (i.val + 256 - (i - e).val) % 256 = e.val := by omega
  simp only [spinTerm, Equiv.subLeft_apply, dif_pos (i - e).isLt, w, Fin.eta]
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact e.isLt), List.getElem_ofFn]
  by_cases c : e ≤ i
  · rw [if_pos c, if_pos (by rw [Fin.le_def] at c; omega)]
  · rw [if_neg c, if_neg (by rw [Fin.le_def] at c; omega)]; simp

theorem spin_spec (x : Slice Fe) (c : Std.Array I64 256#usize) (n : Usize) {a y} (hx : Holds x.val (List.ofFn a)) (hc : IntsAre c.val y)
    (hy : ∀ k, |y k| ≤ 1) (hn : n.val ≤ 256) : relation.spin x c n ⦃ r => Holds r.val ((List.ofFn (Relation.spin y a)).take n.val) ⦄ := by
  unfold relation.spin relation.spin_loop0
  have ux := hx.upto
  rw [List.length_ofFn] at ux
  obtain ⟨A, hA⟩ : ∃ A : ℕ → F, A = fun j => (List.ofFn a)[j]! := ⟨_, rfl⟩
  rw [← hA] at ux
  have := @usize_big
  step as ⟨i, hi⟩
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone _ n Fe.ZERO rfl as ⟨o, ho⟩
  have h0 := upto_resize (l := []) (x := []) ⟨by simp, rfl⟩ n.val (by simp)
  rw [with_capacity_val] at ho
  rw [← ho] at h0
  refine index_loop _ (fun k (v : alloc.vec.Vec Fe) => v.val.length = n.val ∧
    Upto v.val n.val fun j => ∑ e ∈ Finset.range k, spinTerm y A j e) _ _ _ _ (by simp) ⟨h0.1, by simpa using h0.2⟩ ?_ ?_
  · intro e it it' v he ee ⟨lv, hv⟩
    have he : e.val < 256 := he
    simp only [relation.spin_loop0.body, ee, bind_tc_ok]
    step as ⟨z, hz⟩
    have vz : z.val = y ⟨e.val, he⟩ := hz ▸ intsAre_get hc _ he _
    have by1 := abs_le.1 (hy ⟨e.val, he⟩)
    split
    · rename_i nz
      have nz : z.val ≠ 0 := by simpa using nz
      unfold relation.spin_loop0_loop0
      let G (k j : ℕ) := ∑ e' ∈ Finset.range (if j < k then e.val + 1 else e.val), spinTerm y A j e'
      refine spec_bind (Pₘ := fun w => w.val.length = n.val ∧ Upto w.val n.val (G n.val)) ?_ ?_
      · refine index_loop _ (fun k (w : alloc.vec.Vec Fe) => w.val.length = n.val ∧ Upto w.val n.val (G k)) _ _ _ _ (by simp)
          ⟨lv, hv.congr le_rfl fun _ _ => rfl⟩ ?_ ?_
        · intro j jt jt' w hj ej ⟨lw, hw⟩
          simp only [relation.spin_loop0_loop0.body, ej, bind_tc_ok]
          step as ⟨j1, e1⟩
          step as ⟨j2, e2⟩
          step as ⟨j3, e3⟩
          step with ux.slice j3 (by omega) as ⟨f, hf⟩
          step as ⟨z', hz'⟩
          have vz' : z'.val = y ⟨e.val, he⟩ := hz' ▸ intsAre_get hc _ he _
          have old : G j.val j.val = ∑ e' ∈ Finset.range e.val, spinTerm y A j e' := by simp [G]
          refine spec_bind (Pₘ := fun g => Is g (∑ e' ∈ Finset.range (e.val + 1), spinTerm y A j e')) ?_ ?_
          · rw [Finset.sum_range_succ, spinTerm, dif_pos he, ← e1, ← e2, ← e3]
            split
            · rename_i s
              step with hw.read j hj as ⟨g, hg⟩
              refine spec_mono (add_is (hg.congr old) hf) fun r hr => hr.congr ?_
              simp only [gt_iff_lt, IScalar.lt_equiv, ge_iff_le, UScalar.le_equiv, eq_iff_iff, vz'] at s
              split_ifs with le
              · rw [show y ⟨e.val, he⟩ = 1 by have := s.2 le; simp at this; omega]; simp
              · rw [show y ⟨e.val, he⟩ = -1 by have := mt s.1 le; simp at this; omega]; simp
            · rename_i s
              step with hw.read j hj as ⟨g, hg⟩
              refine spec_mono (sub_is (hg.congr old) hf) fun r hr => hr.congr ?_
              simp only [gt_iff_lt, IScalar.lt_equiv, ge_iff_le, UScalar.le_equiv, eq_iff_iff, vz'] at s
              split_ifs with le
              · rw [show y ⟨e.val, he⟩ = -1 by simp [le] at s; omega]; simp; ring
              · rw [show y ⟨e.val, he⟩ = 1 by simp [le] at s; omega]; simp; ring
          · intro g hg
            step with hw.write j hj as ⟨_, back, hb⟩
            refine ⟨_, rfl, (hb _ _ hg).1.trans lw, (hb _ _ hg).2.congr le_rfl fun t _ => ?_⟩
            by_cases c : t = j.val
            · subst c; simp [G]
            · rw [Function.update_of_ne c]; simp only [G]; congr 2; exact if_congr (by omega) rfl rfl
        · intro jt jt' w ej h
          simp only [relation.spin_loop0_loop0.body, ej, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, h⟩
      · intro w ⟨lw, hw⟩
        exact (spec_ok _).2 ⟨_, rfl, lw, hw.congr le_rfl fun t ht => by simp only [G, if_pos ht]⟩
    · rename_i nz
      have nz : y ⟨e.val, he⟩ = 0 := by rw [← vz]; simpa using nz
      exact (spec_ok _).2 ⟨_, rfl, lv, hv.congr le_rfl fun t _ => by
        rw [Finset.sum_range_succ, spinTerm, dif_pos he, nz]; simp⟩
  · intro it it' v ee ⟨lv, hv⟩
    simp only [relation.spin_loop0.body, ee, bind_tc_ok]
    have ll : ((List.ofFn (Relation.spin y a)).take n.val).length = n.val := by rw [List.length_take, List.length_ofFn]; omega
    refine (spec_ok _).2 ⟨_, rfl, Upto.holds (ll ▸ hv) (lv.trans ll.symm) fun j hj => ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
    exact hA ▸ spin_sum y a ⟨j, by omega⟩

/-- within keeps a value of its range and gives zero for any other, which it marks. -/
theorem within_spec (x : I128) (bits : U32) (bad : U128) (hb : bits.val < 128) : relation.within x bits bad ⦃ r bad' =>
    ((r.val : ℤ) = if 0 ≤ x.val ∧ x.val < 2 ^ bits.val then x.val else 0) ∧
    (bad'.val = 0 ↔ bad.val = 0 ∧ 0 ≤ x.val ∧ x.val < 2 ^ bits.val) ⦄ := by
  unfold relation.within
  have bx := x.hBounds
  have p : (2 : ℤ) ^ bits.val ≤ 2 ^ 127 := pow_le_pow_right₀ (by norm_num) (by omega)
  step as ⟨u, hu⟩
  have vu : (u.val : ℤ) = x.val % 2 ^ 128 := by
    rw [hu, IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  step as ⟨past, hp, _⟩
  have zero : past.val = 0 ↔ 0 ≤ x.val ∧ x.val < 2 ^ bits.val := by
    rw [hp, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), ← Nat.cast_lt (α := ℤ), vu]
    push_cast
    simp only [IScalarTy.numBits] at bx
    omega
  step as ⟨b1, hb1, _⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  step as ⟨i3, h3⟩
  step as ⟨s, hs, _⟩
  have s0 : s.val = 0 ↔ past.val = 0 := by
    have : past.val < 2 ^ 128 := past.hBounds
    rw [hs, UScalar.val_or, Nat.or_eq_zero_iff, h1, h3, Fd.c64, Fd.c64, h2, Nat.shiftRight_eq_div_pow]
    omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5, _⟩
  step as ⟨i6, h6, _⟩
  have v6 : i6.val = if s.val ≠ 0 then 1 else 0 := by
    have ls : s.val < 2 ^ 64 := s.hBounds
    have l5 : i5.val < 2 ^ 64 := i5.hBounds
    have a1 : s.val ≤ i5.val := by rw [h5, UScalar.val_or]; exact Nat.left_le_or
    have a2 : i4.val ≤ i5.val := by rw [h5, UScalar.val_or]; exact Nat.right_le_or
    rw [h6, Nat.shiftRight_eq_div_pow]
    split_ifs with c
    · omega
    · rw [h5, UScalar.val_or, h4, not_not.1 c]; rfl
  step as ⟨i7, h7⟩
  have m7 : Mask i7 (¬ s.val ≠ 0) := h7 ▸ mask_of_pred v6 rfl
  step as ⟨keep, hk⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  have v9 : i9.val = if s.val = 0 then -1 else 0 := by
    rw [h9, IScalar.cast_val_eq, h8, UScalar.hcast_val_eq, hk, m7.val]
    by_cases c : s.val = 0 <;> simp [c]
  step as ⟨i10, h10, _⟩
  step as ⟨r, hr⟩
  refine ⟨?_, by rw [hb1, UScalar.val_or, Nat.or_eq_zero_iff, zero]⟩
  rw [hr, IScalar.hcast_val_eq, h10, (sign_and v9 x).2, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  simp only [s0, zero]
  split_ifs with c
  · exact Int.emod_eq_of_lt c.1 (by simp only [UScalarTy.numBits]; omega)
  · rfl

/-- put writes the roots and marks a sum of squares that misses n. -/
theorem put_spec (out : Slice I128) (p : Usize) (y : Slice I128) (n bad : U128) (hp : p.val + y.length ≤ out.length)
    (hy : ∀ v ∈ y.val, |v.val| < 2 ^ 60) (hl : y.length ≤ 64) : relation.put out p y n bad ⦃ r bad' =>
      r.val = out.val.take p.val ++ y.val ++ out.val.drop (p.val + y.length) ∧
      (bad'.val = 0 ↔ bad.val = 0 ∧ ((ints y.val).map fun v : ℤ => v ^ 2).sum = (n.val : ℤ)) ⦄ := by
  unfold relation.put relation.put_loop
  have := out.property
  refine spec_bind (Pₘ := fun s => s.1.val = out.val.take p.val ++ y.val ++ out.val.drop (p.val + y.length) ∧
    s.2.val = ((ints y.val).map fun v : ℤ => v ^ 2).sum ∧ 0 ≤ s.2.val) ?_ ?_
  · refine index_loop _ (fun k (s : Slice I128 × I128) => s.1.val = out.val.take p.val ++ y.val.take k ++ out.val.drop (p.val + k) ∧
      s.2.val = (((ints y.val).take k).map fun v : ℤ => v ^ 2).sum ∧ 0 ≤ s.2.val ∧ s.2.val ≤ (k : ℤ) * 2 ^ 120) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o, s⟩ hi e ⟨ho, hs, s0, s1⟩
      dsimp only at ho hs s0 s1
      have hi : i.val < y.val.length := by simpa using hi
      have lo : o.val.length = out.val.length := by rw [ho]; simp; scalar_tac
      simp only [relation.put_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      step as ⟨o1, ho1⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      have ba := hy _ (List.getElem_mem hi)
      have sq1 : y.val[i.val].val ^ 2 < 2 ^ 120 := by rw [← sq_abs]; nlinarith [abs_nonneg y.val[i.val].val]
      have sq0 := sq_nonneg y.val[i.val].val
      step as ⟨d, hd⟩
      have vd : d.val = y.val[i.val].val ^ 2 := by
        rw [hd, core.num.I128.wrapping_mul_val_eq, hb, hc, ← pow_two]; exact Int.bmod_eq_of_le (by omega) (by omega)
      have : (i.val : ℤ) < 64 := by scalar_tac
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; push_cast; omega⟩
      · dsimp only
        rw [ho1, Slice.set_val_eq, ho, hj, ha, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons (by scalar_tac),
          List.set_append_right _ _ (by simp; omega)]
        simp [Nat.min_eq_left (show p.val ≤ out.val.length by scalar_tac), Nat.min_eq_left hi.le, Nat.add_assoc, -List.take_append_getElem]
      · dsimp only
        rw [hs', hs, vd, List.take_succ_eq_append_getElem (by simpa using hi)]
        simp [ints]
    · rintro it it' ⟨o, s⟩ e ⟨ho, hs, s0, _⟩
      simp only [relation.put_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ho, by simpa [List.take_of_length_le] using hs, s0⟩
  · rintro ⟨o, s⟩ ⟨ho, hs, s0⟩
    dsimp only at ho hs s0 ⊢
    have bs := s.hBounds
    step as ⟨u, hu⟩
    have vu : (u.val : ℤ) = s.val := by
      rw [hu, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      exact Int.emod_eq_of_lt s0 (by simp only [IScalarTy.numBits, UScalarTy.numBits] at *; omega)
    step as ⟨w, hw, _⟩
    step as ⟨b1, hb1, _⟩
    refine ⟨ho, ?_⟩
    rw [hb1, UScalar.val_or, Nat.or_eq_zero_iff, hw, UScalar.val_xor, Nat.xor_eq_zero_iff, ← hs, ← vu, Nat.cast_inj]

end Refine.Pingo
