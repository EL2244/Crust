import Refine.GlazeProof.Proof.SystemParts
/-! # The norm, kappa c and the rotation -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical

variable {l : relation.Layout} {g : lppc.Global} {n : ℕ} {φ : Reading → F} {τ : F}

theorem aDigit_in {k t : ℕ} (hk : k < 4) (ht : t < 257) : (aDigit k t).1 < 146 ∧ (aDigit k t).2 = t % 16 := by
  simp only [aDigit, entry]; omega

/-- The terms of digit k of a_t in the square of a_t. -/
def squares (t k : ℕ) (R : Reading) : F := 9 ^ (2 * k) * R.two (aDigit k t) (aDigit k t) +
  ∑ j ∈ Ico (k + 1) 4, 2 * 9 ^ (k + j) * R.two (aDigit k t) (aDigit j t)

theorem square_terms_has (hl : LayoutIs l) (h : Has g n φ τ) (t k : Usize) (ht : t.val < 257) (hk : k.val < 4)
    (hn : n + (4 - k.val) ≤ 4096) :
    relation.square_terms l g t k ⦃ g' => Has g' (n + (4 - k.val)) (fun R => φ R + squares t.val k.val R) τ ⦄ := by
  unfold relation.square_terms relation.square_terms_loop
  have := h.quad
  have a4 := vAD
  have ik := aDigit_in hk ht
  step with a_digit_spec l hl k t hk ht as ⟨r, c, e1⟩
  step as ⟨i, hi⟩
  step with nine_has i (by omega) as ⟨f, cf, ef⟩
  step as ⟨v, hv⟩
  step as ⟨i1, hi1⟩
  have h0 := h.addQuad hv e1 e1 ik.1 (by omega) ik.1 cf
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec (Usize × Usize × Usize × field.Fp)) => k.val + 1 ≤ j ∧
    Has { g with quad := v } (n + (j - k.val)) (fun R => φ R + (9 ^ (2 * k.val) * R.two (aDigit k.val t.val) (aDigit k.val t.val) +
      ∑ j ∈ Ico (k.val + 1) j, 2 * 9 ^ (k.val + j) * R.two (aDigit k.val t.val) (aDigit j t.val))) τ)
    (fun v => Has { g with quad := v } (n + (4 - k.val)) (fun R => φ R + squares t.val k.val R) τ) _ _ _ (by omega)
    ⟨by omega, h0.mono (by omega) fun R => by rw [ef, hi, hi1]; simp⟩ ?_ ?_) fun v hv => (spec_ok _).2 hv
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < 4 := by omega
    have ij := aDigit_in hj ht
    have := h2.quad
    simp only [relation.square_terms_loop.body, e, bind_tc_ok]
    step with a_digit_spec l hl j t hj ht as ⟨r2, c2, e2⟩
    step as ⟨f2, cf2, ef2⟩
    step as ⟨s, hs⟩
    step with nine_has s (by omega) as ⟨f3, cf3, ef3⟩
    step with mul_spec _ _ cf2 cf3 as ⟨f4, cf4, ef4⟩
    step as ⟨v1, hv1⟩
    have e3 : (r2.val, c.val) = aDigit j.val t.val := by
      rw [Prod.ext_iff] at e1 e2 ⊢; simp only at e1 e2 ⊢; omega
    refine ⟨v1, rfl, by omega, (h2.addQuad hv1 e1 e3 ik.1 (by omega) ij.1 cf4).mono (by omega) fun R => ?_⟩
    have e2 : fp f2 = 2 := by rw [ef2]; rfl
    rw [sum_Ico_succ_top h1, ef4, ef3, e2, hs]; ring
  · rintro it it' v e ⟨_, h2⟩
    simp only [relation.square_terms_loop.body, e, bind_tc_ok]
    rw [a4] at h2
    exact (spec_ok _).2 ⟨v, rfl, h2⟩

theorem squares_sum (t : ℕ) (ht : t < 257) (R : Reading) : ∑ k ∈ range 4, squares t k R =
    ∑ k ∈ range 4, ∑ k' ∈ range 4, 9 ^ (k + k') * R.two (aDigit k t) (aDigit k' t) := by
  have c (k : ℕ) (hk : k < 4) : (aDigit k t).2 = t % 16 := (aDigit_in hk ht).2
  simp only [squares, sum_range_succ, sum_Ico_eq_sum_range, Reading.two, range_zero, sum_empty, Nat.reduceAdd, Nat.reduceSub,
    c 0 (by omega), c 1 (by omega), c 2 (by omega), c 3 (by omega), zero_add, Nat.reduceMul, add_zero]
  ring

theorem norm_is (hl : LayoutIs l) : relation.norm l ⦃ g => GlobalIs g
    ⟨fun r => ∑ t ∈ range 257, ∑ k ∈ range 4, ∑ k' ∈ range 4, 9 ^ (k + k') * r.two (aDigit k t) (aDigit k' t) +
      r.digits digit 0 8, (4101 ^ 2 - half 8 : ℤ)⟩ ⦄ := by
  unfold relation.norm relation.norm_loop0
  have N : relation.NORM.val = 4101 := by simp [relation.NORM]
  have ten : ∑ i ∈ range 4, (4 - i) = 10 := by decide
  step with default_has as ⟨g, hg⟩
  refine spec_bind (add_loop _ (fun t R => ∑ k ∈ range 4, squares t k R) (fun _ => 10) _ 257 vNA hg (by simp) ?_ ?_)
    fun g1 h1 => ?_
  · intro t it it' g m χ ht e h hm
    simp only [relation.norm_loop0.body, e, bind_tc_ok]
    unfold relation.norm_loop0_loop0
    refine spec_bind (add_loop _ (fun k R => squares t.val k R) (fun k => 4 - k) _ 4 vAD h (by omega) ?_ ?_)
      fun g1 h1 => (spec_ok _).2 ⟨g1, rfl, h1.mono (by omega) fun _ => rfl⟩
    · intro k it it' g m χ hk e h hm
      simp only [relation.norm_loop0_loop0.body, e, bind_tc_ok]
      step with square_terms_has hl h t k ht hk hm as ⟨g1, h1⟩
      exact ⟨g1, rfl, h1⟩
    · intro it it' g e
      simp [relation.norm_loop0_loop0.body, e]
  · intro it it' g e
    simp [relation.norm_loop0.body, e]
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  step with digits_has hl h1 blkDIGITS _ 8#usize 0 8 p0 rfl (by omega) (by simp) (by omega) 1#i64 (.inl rfl) as ⟨g2, h2⟩
  step as ⟨i, hi⟩
  step with half_has 8#usize (by simp) as ⟨y, hy⟩
  have := half_small 8 (by omega)
  rw [N] at hi
  step as ⟨z, hz⟩
  step with from_i64_spec z (by rw [hz, hy, hi, abs_lt]; omega) as ⟨f, cf, ef⟩
  refine (h2.aim f cf).is _ (by simp) (fun r => ?_) (by rw [ef, hz, hy, hi]; rfl)
  rw [sum_congr rfl fun t ht => squares_sum t (mem_range.1 ht) r]
  simp only [digit]; push_cast; ring

/-! ## The rotation -/

theorem put_a_has (hl : LayoutIs l) (h : Has g n φ τ) (i : Usize) (hi : i.val < 257) (x : field.Fp) (cx : Canon x)
    (hn : n + 4 ≤ 4096) : relation.put_a l g i x ⦃ g' => Has g' (n + 4) (fun R => φ R + fp x * R.a i.val) τ ⦄ := by
  unfold relation.put_a relation.put_a_loop
  refine spec_mono (add_loop _ (fun k R => fp x * (9 ^ k * R.one (aDigit k i.val))) (fun _ => 1) _ 4 vAD h (by simp; omega) ?_ ?_)
    fun g1 h1 => h1.mono (by simp) fun R => by rw [Reading.a, mul_sum]
  · intro k it it' g m χ hk e h hm
    have ik := aDigit_in hk hi
    have := h.lin
    simp only [relation.put_a_loop.body, e, bind_tc_ok]
    step with a_digit_spec l hl k i hk hi as ⟨r, c, e1⟩
    step with nine_has k (by omega) as ⟨f, cf, ef⟩
    step with mul_spec _ _ cx cf as ⟨f1, cf1, ef1⟩
    step as ⟨v, hv⟩
    exact ⟨_, rfl, (h.addLin hv e1 ik.1 (by omega) cf1).mono le_rfl fun R => by rw [ef1, ef, mul_assoc]⟩
  · intro it it' g e
    simp [relation.put_a_loop.body, e]

theorem ints_get {ty : IScalarTy} (v : List (IScalar ty)) (i : ℕ) (hi : i < v.length) : (ints v).getD i 0 = v[i].val := by
  simp [ints, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem rotated_is (hl : LayoutIs l) (rot : Slice I16) (hr : rot.val.length = 257 * 257) (t : Usize) (ht : t.val < 257) :
    relation.rotated l rot t ⦃ g => GlobalIs g
      ⟨fun r => r.one (vecF t.val) - ∑ i ∈ range 257, (ints rot.val).getD (257 * t.val + i) 0 * r.a i, 0⟩ ⦄ := by
  unfold relation.rotated relation.rotated_loop
  have na := vNA
  step with default_has as ⟨g, hg⟩
  step with put_has hl hg (by omega) blkFB t _ rfl (by omega) _ one_canon as ⟨g1, h1⟩
  refine spec_mono (add_loop _ (fun i R => -(((ints rot.val).getD (257 * t.val + i) 0 : ℤ) * R.a i)) (fun _ => 4) _ 257 vNA h1
    (by simp) ?_ ?_) fun g2 h2 => h2.is _ (by simp) (fun R => ?_) rfl
  · intro i it it' g m χ hi e h hm
    simp only [relation.rotated_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [na] at ha
    step as ⟨b, hb⟩
    have hb : b.val = 257 * t.val + i.val := by omega
    step as ⟨o, ho⟩
    have eo : (ints rot.val).getD (257 * t.val + i.val) 0 = o.val := by rw [← hb, ints_get _ _ (by omega), ho]
    rw [eo]
    split
    · step as ⟨x, hx⟩
      have hx : x.val = o.val := by rw [hx]; simp
      have : -2 ^ 15 ≤ o.val ∧ o.val < 2 ^ 15 := by scalar_tac
      step as ⟨y, hy⟩
      step with from_i64_spec y (by rw [hy, hx, abs_lt]; omega) as ⟨f, cf, ef⟩
      step with put_a_has hl h i hi f cf hm as ⟨g1, h1⟩
      exact ⟨g1, rfl, h1.mono le_rfl fun R => by rw [ef, hy, hx]; push_cast; ring⟩
    · rename_i h0
      have : o.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨g, rfl, h.mono (by omega) fun R => by simp [this]⟩
  · intro it it' g e
    simp [relation.rotated_loop.body, e]
  · simp only [one_fp, vecF, sum_neg_distrib]; ring

/-! ## kappa c -/

/-- The coefficient of kappa_j in coefficient t of kappa c. -/
def coefficient (c : List ℤ) (t j : ℕ) : ℤ := if j = 0 then c.getD t 0 else turned c j t - turned c (256 - j) t

theorem turned_has (c : Array I8 256#usize) (m t : Usize) (hm : m.val ≤ 256) (h0 : 0 < m.val) (ht : t.val < 256) :
    relation.turned c m t ⦃ y => y.val = turned (ints c.val) m.val t.val ∧ |y.val| ≤ 128 ⦄ := by
  unfold relation.turned turned
  have len : c.val.length = 256 := by simp
  split
  · rename_i h
    have h : m.val ≤ t.val := h
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have : -128 ≤ x.val ∧ x.val < 128 := by scalar_tac
    rw [if_pos h, ← hi, ints_get _ _ (by omega), ← hx, abs_le]
    simp; omega
  · rename_i h
    have h : ¬ m.val ≤ t.val := h
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy : y.val = x.val := by rw [hy]; simp
    have : -128 ≤ x.val ∧ x.val < 128 := by scalar_tac
    step as ⟨z, hz⟩
    have : t.val + 256 - m.val = j.val := by omega
    rw [if_neg h, this, ints_get _ _ (by omega), ← hx, hz, hy, abs_le]
    omega

/-- The row holds the coefficients for t. -/
def RowIs (row : Array I64 128#usize) (x : ℕ → ℤ) : Prop := ∀ j < 128, (row.val[j]!).val = x j ∧ |x j| ≤ 256

theorem kappa_c_has (c : Array I8 256#usize) : relation.kappa_c c ⦃ v =>
    List.Forall₂ RowIs v.val ((List.range 256).map (coefficient (ints c.val))) ⦄ := by
  unfold relation.kappa_c relation.kappa_c_loop0
  have len : c.val.length = 256 := by simp
  have nk := vNK
  refine spec_mono (append_loop RowIs _ (coefficient (ints c.val)) _ 256 rfl _ [] (by simp [alloc.vec.Vec.with_capacity])
    (by simp) ?_ ?_) fun v hv => by simpa using hv
  · intro t it it' v ht e hv
    simp only [relation.kappa_c_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy : y.val = x.val := by rw [hy]; simp
    have bx : -128 ≤ x.val ∧ x.val < 128 := by scalar_tac
    unfold relation.kappa_c_loop0_loop0
    refine spec_bind (fill_loop _ (fun j (w : I64) => w.val = coefficient (ints c.val) t.val j ∧ |w.val| ≤ 256) _ _ _
      (by rw [nk]; decide) (by rw [nk]; decide) ?_ ?_) fun row hrow => ?_
    · intro j it it' row h1 hj e _ _
      have h1 : 1 ≤ j.val := h1
      rw [nk] at hj
      simp only [relation.kappa_c_loop0_loop0.body, e, bind_tc_ok]
      step with turned_has c j t (by omega) (by omega) ht as ⟨a, ha, ba⟩
      step as ⟨i, hi⟩
      step with turned_has c i t (by omega) (by omega) ht as ⟨b, hb, bb⟩
      rw [abs_le] at ba bb
      step as ⟨d, hd⟩
      step as ⟨r, hr⟩
      refine ⟨d, ?_, by rw [hd, abs_le]; omega, by rw [hr]⟩
      rw [hd, ha, hb, hi, coefficient, if_neg (by omega)]
    · intro it it' row e
      simp [relation.kappa_c_loop0_loop0.body, e]
    · step as ⟨v1, hv1⟩
      refine ⟨v1, row, rfl, hv1, fun j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · have e0 : coefficient (ints c.val) t.val 0 = x.val := by rw [coefficient, if_pos rfl, ints_get _ _ (by omega), hx]
        rw [hrow.2 0 (.inl (by decide)), e0, abs_le]
        exact ⟨by simp [hy], by omega, by omega⟩
      · have := hrow.1 j h0 (by rw [nk]; exact hj)
        exact ⟨this.1, this.1 ▸ this.2⟩
  · intro it it' v e
    simp [relation.kappa_c_loop0.body, e]

theorem kappa_sum (c : List ℤ) (t : ℕ) (R : Reading) :
    ∑ j ∈ range 128, (coefficient c t j : F) * R.one (key j) = ∑ m ∈ range 256, (turned c m t : F) * R.kappa m := by
  rw [show 256 = 128 + (1 + 127) from rfl, sum_range_add, sum_range_add, ← sum_range_reflect _ 127,
    sum_range_succ' (fun j => (coefficient c t j : F) * R.one (key j)), sum_range_succ' (fun m => (turned c m t : F) * R.kappa m)]
  have a : ∀ j ∈ range 127, (coefficient c t (j + 1) : F) * R.one (key (j + 1)) =
      (turned c (j + 1) t : F) * R.kappa (j + 1) + (turned c (128 + (1 + (127 - 1 - j))) t : F) * R.kappa (128 + (1 + (127 - 1 - j))) := by
    intro j hj
    have := mem_range.1 hj
    rw [show 128 + (1 + (127 - 1 - j)) = 256 - (j + 1) by omega, coefficient, if_neg (by omega), Reading.kappa, Reading.kappa,
      if_pos (by omega), if_neg (by omega), if_neg (by omega), show 256 - (256 - (j + 1)) = j + 1 by omega]
    push_cast; ring
  rw [sum_congr rfl a, sum_add_distrib]
  simp only [coefficient, turned, Reading.kappa, sum_range_one, if_true, Nat.zero_le, Nat.sub_zero]
  simp
  ring

theorem product_is (hl : LayoutIs l) (row : Array I64 128#usize) (c : List ℤ) (t : Usize) (ht : t.val < 256)
    (hr : RowIs row (coefficient c t.val)) : relation.product l row t ⦃ g => GlobalIs g
      ⟨fun r => r.one (vecK t.val) - ∑ m ∈ range 256, turned c m t.val * r.kappa m, 0⟩ ⦄ := by
  unfold relation.product relation.product_loop
  have len : row.val.length = 128 := by simp
  step with default_has as ⟨g, hg⟩
  step with put_has hl hg (by omega) blkKB t _ rfl (by omega) _ one_canon as ⟨g1, h1⟩
  refine spec_mono (add_loop _ (fun j R => -((coefficient c t.val j : F) * R.one (key j))) (fun _ => 1) _ 128 vNK h1
    (by simp) ?_ ?_) fun g2 h2 => h2.is _ (by simp) (fun R => ?_) rfl
  · intro j it it' g m χ hj e h hm
    obtain ⟨e1, b1⟩ := hr j.val hj
    rw [getElem!_pos _ _ (by omega)] at e1
    rw [abs_le] at b1
    simp only [relation.product_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx : x.val = coefficient c t.val j.val := by rw [hx, e1]
    split
    · step as ⟨y, hy⟩
      have hy : y.val = coefficient c t.val j.val := by rw [hy, e1]
      step as ⟨z, hz⟩
      step with from_i64_spec z (by rw [hz, hy, abs_lt]; omega) as ⟨f, cf, ef⟩
      step with put_has hl h (by omega) blkKV j _ rfl (by omega) _ cf as ⟨g1, h1⟩
      exact ⟨g1, rfl, h1.mono le_rfl fun R => by rw [ef, hz, hy, key]; push_cast; ring⟩
    · rename_i h0
      have : x.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨g, rfl, h.mono (by omega) fun R => by rw [← hx, this]; simp⟩
  · intro it it' g e
    simp [relation.product_loop.body, e]
  · simp only [one_fp, vecK, sum_neg_distrib, kappa_sum]; ring

end Refine.Glaze.Argument
