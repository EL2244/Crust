import Refine.Pingo.Proof.Shape.Tests
/-! # The sums of squares, Gamma and the goal -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (spin adjoint)
open Finset Sq Dr Wd
set_option linter.unusedSimpArgs false
namespace Sh

abbrev Poly := Std.Array I32 256#usize
/-- Coefficient t of x x*, as the code sums it. -/
theorem gram_sum (x : Fin 256 → ℤ) (t : ℕ) (ht : t < 128) :
    spin x (adjoint x) ⟨t, by omega⟩ = ∑ i ∈ range 256, atN x i * ext x (t + i) := by
  rw [spin, ← Fin.sum_univ_eq_sum_range (fun i => atN x i * ext x (t + i)) 256, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  have := e.2
  have v : ((⟨t, by omega⟩ : Fin 256) - -e).val = (t + e.val) % 256 := by rw [sub_neg_eq_add]; exact Fin.val_add _ _
  rw [Equiv.neg_apply, adjoint, at_fin _ _ e.2, neg_neg, Int.cast_id]
  by_cases c : e = 0
  · subst c
    rw [neg_zero, if_pos (Fin.zero_le _), if_pos rfl, ext_pos x ⟨t, by omega⟩ _ (by simp), sub_zero, mul_comm]
  · have n : (-e).val = 256 - e.val := by rw [Fin.val_neg, if_neg c]
    have : e.val ≠ 0 := fun h => c (Fin.ext h)
    rw [if_neg (neg_ne_zero.2 c)]
    split_ifs with c'
    · rw [ext_neg x (⟨t, by omega⟩ - -e) _ (by rw [Fin.le_def, n] at c'; simp at c'; omega)]; ring
    · rw [ext_pos x (⟨t, by omega⟩ - -e) _ (by rw [Fin.le_def, n] at c'; simp at c'; omega)]; ring

theorem add_square_spec {a : Poly} {x : Fin 256 → ℤ} (ha : Has a x) (bx : ∀ i, |x i| ≤ 330301440) {out : Half} {o : Fin 128 → ℤ} (ho : Has out o)
    (bo : ∀ t, |o t| ≤ 2 ^ 100) : shape.add_square a out ⦃ r => Has r fun t => o t + spin x (adjoint x) (t.castLE (by omega)) ⦄ := by
  have ax (i) (hi : i < 256) : (a.val[i]!).val = atN x i := by rw [at_fin _ _ hi]; exact ha ⟨i, hi⟩
  have la : a.val.length = 256 := a.property
  unfold shape.add_square
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, Std.lift, kappa_val]
  step as ⟨s, back, s1, s2, s3⟩
  step as ⟨s', hs'⟩
  have l0 (i : ℕ) (hi : i < 256) : ((back s').val[i]!).val = ext x i := by
    rw [ext_pos x ⟨i, hi⟩ _ rfl, ← ha ⟨i, hi⟩, s3, hs']; congr 1; simp_lists
  have s0 : shape.add_square_loop0 ⟨0#usize, 128#usize⟩ a ⟨back s'⟩ ⦃ z => ∀ i : ℕ, i < 384 → (z.val.val[i]!).val = ext x i ⦄ := by
    unfold shape.add_square_loop0
    refine index_loop _ (fun n (z : Zero' (Std.Array I32 384#usize)) => ∀ i : ℕ, i < 256 + n → (z.val.val[i]!).val = ext x i) _ _ _ _ (by simp) l0 ?_ ?_
    · rintro i it it' ⟨z⟩ hi e q
      have hi : i.val < 128 := by simpa using hi
      simp only [shape.add_square_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, core.num.I32.wrapping_neg]
      step with get_spec a i (by simp; omega) as ⟨u, hu⟩
      step as ⟨j, hj⟩
      step with upd_spec z j _ (by simp; omega) as ⟨z', hz⟩
      refine ⟨_, rfl, fun m hm => ?_⟩
      rw [hz, set_get _ _ _ _ (by simp; omega)]
      split_ifs with c
      · have vu : u.val = x ⟨i.val, by omega⟩ := by rw [hu]; exact ha ⟨i.val, by omega⟩
        have := abs_le.1 (bx ⟨i.val, by omega⟩)
        rw [ext_neg x ⟨i.val, by omega⟩ _ (by simp; omega), ← vu]
        show (-u.bv).toInt = _
        rw [BitVec.toInt_neg, IScalar.bv_toInt_eq]
        exact Glaze.Rotation.bmod_small (k := 31) (by rw [abs_lt]; constructor <;> omega)
      · exact q m (by omega)
    · intro it it' z e q
      simp only [shape.add_square_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with s0 as ⟨lg, hl⟩
  obtain ⟨long⟩ := lg
  dsimp only at hl
  have term (t i : ℕ) : |atN x i * ext x (t + i)| ≤ 330301440 * 330301440 := by
    rw [abs_mul]; exact mul_le_mul (bx _) (ext_le bx _) (abs_nonneg _) (by norm_num)
  have part (t n : ℕ) (m : ℕ) : |∑ i ∈ range n, atN x (m + i) * ext x (t + (m + i : ℕ))| ≤ n * (330301440 * 330301440) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => term t (m + i)).trans_eq (by simp))
  unfold shape.add_square_loop1
  refine index_loop _ (fun n (r : Half) => ∀ t : Fin 128, (r.val[t.val]!).val = o t + if t.val < n then spin x (adjoint x) (t.castLE (by omega)) else 0)
    _ _ _ _ (by simp) (fun t => by simpa using ho t) ?_ ?_
  · intro t it it' r ht e q
    have ht : t.val < 128 := by simpa using ht
    simp only [shape.add_square_loop1.body, e, bind_tc_ok, core.iter.traits.iterator.Iterator.step_by.trait_default,
      core.iter.traits.iterator.Iterator.step_by.default]
    have row : shape.add_square_loop1_loop0 ⟨⟨0#usize, 256#usize⟩, 64#usize⟩ a r ⟨long⟩ t ⦃ r' => ∀ j < 128, (r'.val[j]!).val =
        (r.val[j]!).val + if j = t.val then ∑ i ∈ range 256, atN x i * ext x (t.val + i) else 0 ⦄ := by
      unfold shape.add_square_loop1_loop0
      refine step_loop _ (fun n (r' : Half) => n % 64 = 0 ∧ ∀ j < 128, (r'.val[j]!).val =
        (r.val[j]!).val + if j = t.val then ∑ i ∈ range n, atN x i * ext x (t.val + i) else 0) _ _ _ _ _ (by simp) (by simp) ⟨rfl, by simp⟩ ?_ ?_
      · rintro f it it' r' hf e ⟨f0, q'⟩
        have hf : f.val < 256 := by simpa using hf
        have f1 : f.val ≤ 192 := by omega
        simp only [shape.add_square_loop1_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, Std.lift]
        step as ⟨i, hi⟩
        step as ⟨A, a1, a2⟩
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        step as ⟨B, b1, b2⟩
        · have := long.property; simp; omega
        have vA (k) (hk : k < 64) : (A.val[k]!).val = atN x (f.val + k) := by rw [← ax _ (by omega), a1]; congr 1; simp_lists
        have vB (k) (hk : k < 64) : (B.val[k]!).val = ext x (t.val + (f.val + k : ℕ)) := by
          rw [show (t.val + (f.val + k : ℕ) : ℤ) = (i1.val + k : ℕ) by omega, ← hl _ (by omega), b1]; congr 1; simp_lists
        have dot : shape.add_square_loop1_loop0_loop0 ⟨0#usize, 64#usize⟩ A B 0#i64 ⦃ s =>
            s.val = ∑ k ∈ range 64, atN x (f.val + k) * ext x (t.val + (f.val + k : ℕ)) ⦄ := by
          unfold shape.add_square_loop1_loop0_loop0
          refine index_loop _ (fun n (s : I64) => s.val = ∑ k ∈ range n, atN x (f.val + k) * ext x (t.val + (f.val + k : ℕ))) _ _ _ _ (by simp) (by simp) ?_ ?_
          · intro k it it' s hk e q
            have hk : k.val < 64 := by simpa using hk
            simp only [shape.add_square_loop1_loop0_loop0.body, e, bind_tc_ok, Std.lift]
            step as ⟨u, hu⟩
            step as ⟨w, hw⟩
            have vu : (IScalar.cast .I64 u).val = atN x (f.val + k.val) := by rw [← vA _ hk, getElem!_pos A.val _ (by scalar_tac), ← hu]; simp
            have vw : (IScalar.cast .I64 w).val = ext x (t.val + (f.val + k.val : ℕ)) := by rw [← vB _ hk, getElem!_pos B.val _ (by scalar_tac), ← hw]; simp
            have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 u) (IScalar.cast .I64 w)).val =
                atN x (f.val + k.val) * ext x (t.val + (f.val + k.val : ℕ)) := by
              rw [core.num.I64.wrapping_mul_val_eq, vu, vw]
              exact Glaze.Rotation.bmod_small (k := 63) ((term _ _).trans_lt (by norm_num))
            have b := part t.val (k.val + 1) f.val
            refine ⟨_, rfl, ?_⟩
            rw [add64 _ _ (by rw [q, m, ← sum_range_succ (fun k => atN x (f.val + k) * ext x (t.val + (f.val + k : ℕ)))]
                              exact b.trans_lt (by push_cast; omega)), q, m, sum_range_succ]
          · intro it it' s e q
            simp only [shape.add_square_loop1_loop0_loop0.body, e, bind_tc_ok]
            exact (spec_ok _).2 ⟨_, rfl, q⟩
        step with dot as ⟨s, hs⟩
        step with get_spec r' t (by simpa using ht) as ⟨u, hu⟩
        step with upd_spec r' t _ (by simpa using ht) as ⟨r2, h2'⟩
        have mn : min (f.val + 64) 256 = f.val + 64 := by omega
        refine ⟨_, rfl, by simp only [UScalar.ofNatCore_val_eq, mn]; omega, fun j hj => ?_⟩
        simp only [UScalar.ofNatCore_val_eq, mn]
        rw [h2', set_get _ _ _ _ (by simpa using ht)]
        split_ifs with c
        · have b1 := abs_le.1 (part t.val f.val 0)
          have b2 := abs_le.1 (part t.val 64 f.val)
          have b3 := abs_le.1 (bo ⟨_, ht⟩)
          have v0 := q ⟨_, ht⟩
          have v1 := q' _ ht
          simp only [lt_irrefl, if_false, if_true, add_zero, zero_add] at v0 v1 b1
          rw [add128 _ _ (by rw [Dr.up128, hs, hu, v1, v0, abs_lt]; constructor <;> omega), Dr.up128, hs, hu, v1, c, sum_range_add]; ring
        · have := q' j hj; rwa [if_neg c] at this
      · rintro it it' r' e ⟨-, q'⟩
        simp only [shape.add_square_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q'⟩
    rw [if_neg (by simp)]
    simp only [bind_tc_ok]
    step with row as ⟨r', hr⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [hr _ j.2, q]
    split_ifs with c1 c2 c3 c3 c2 c3 c3 <;> first | omega | skip
    obtain rfl : j = ⟨_, ht⟩ := Fin.ext c2
    rw [add_zero, ← gram_sum x _ ht]; rfl
  · intro it it' r e q
    simp only [shape.add_square_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun t => by rw [q, if_pos (by simp)]⟩

theorem add_load_spec {a out : Half} {s o : Fin 128 → ℤ} (ha : Has a s) (ho : Has out o) (b : U128) (b0 : 0 < b.val) (b1 : b.val < 2 ^ 100)
    (bs : ∀ t, 8 * |s t| ≤ b.val) (bo : ∀ t, |o t| ≤ 2 ^ 117) : shape.add_load a b out ⦃ r => Has r fun t => o t + 2 ^ 120 * s t / b.val ⦄ := by
  unfold shape.add_load shape.add_load_loop
  rw [kappa_val]
  refine index_loop _ (fun n (r : Half) => ∀ t : Fin 128, (r.val[t.val]!).val = o t + if t.val < n then 2 ^ 120 * s t / b.val else 0)
    _ _ _ _ (by simp) (fun t => by simpa using ho t) ?_ ?_
  · intro t it it' r ht e q
    have ht : t.val < 128 := by simpa using ht
    simp only [shape.add_load_loop.body, e, bind_tc_ok, Std.lift]
    step with get_spec a t (by simpa using ht) as ⟨u, hu⟩
    have vu : u.val = s ⟨_, ht⟩ := by rw [hu]; exact ha ⟨_, ht⟩
    have vb : (UScalar.hcast .I128 b).val = b.val := by rw [s128]; exact bmod_of (k := 127) rfl (by omega) (by omega)
    have c := bs ⟨_, ht⟩
    have c' := neg_abs_le (s ⟨_, ht⟩); have c'' := le_abs_self (s ⟨_, ht⟩)
    generalize UScalar.hcast .I128 b = y at *
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    step with up_spec w 120#u32 (by simp) (by rw [hw, abs_lt]; simp; constructor <;> omega) as ⟨w1, h1⟩
    have e1 : wv w1 / b.val = 2 ^ 120 * s ⟨_, ht⟩ / b.val + 2 ^ 120 := by
      rw [h1, hw, hi, vu, vb, ← Int.add_mul_ediv_right _ _ (Int.natCast_ne_zero.2 b0.ne')]
      exact congrArg (· / (b.val : ℤ)) (show (s ⟨_, ht⟩ + b.val) * 2 ^ 120 = _ by ring)
    have d : |2 ^ 120 * s ⟨_, ht⟩ / b.val| ≤ 2 ^ 117 := div_le (Int.natCast_pos.2 b0) (by rw [abs_mul, abs_of_pos (by positivity)]; linarith)
    have p0 : 0 ≤ wv w1 := by rw [h1, hw]; exact mul_nonneg (by omega) (by positivity)
    rw [abs_le] at d
    generalize hQ : 2 ^ 120 * s ⟨_, ht⟩ / (b.val : ℤ) = Q at d e1
    step with over_spec w1 b p0 b0 (by rw [e1]; linarith [d.2]) as ⟨z, hz⟩
    rw [e1] at hz; clear e1 p0
    step with one_shl 120#i32 120 rfl (by omega) as ⟨p, hp⟩
    step as ⟨m, hm⟩
    step with get_spec r t (by simpa using ht) as ⟨v, hv⟩
    have vv := q ⟨_, ht⟩
    rw [if_neg (lt_irrefl _), ← hv] at vv
    have := abs_le.1 (bo ⟨_, ht⟩)
    step as ⟨n, hn⟩
    step with upd_spec r t n (by simpa using ht) as ⟨r', hr⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [hr, set_get _ _ _ _ (by simpa using ht)]
    split_ifs with c1 c2 c2
    · obtain rfl : j = ⟨_, ht⟩ := Fin.ext c1
      rw [hQ]; omega
    · omega
    · rw [q, if_pos (by omega)]
    · rw [q, if_neg (by omega)]
  · intro it it' r e q
    simp only [shape.add_load_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun t => by rw [q, if_pos (by simp)]⟩
end Sh

end Refine.Pingo
