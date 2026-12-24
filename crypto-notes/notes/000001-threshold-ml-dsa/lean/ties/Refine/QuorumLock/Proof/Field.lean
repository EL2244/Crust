import Refine.QuorumLock.Proof.Basics
import Refine.Mldsa.Proof.Scalar
/-! # Arithmetic in the field -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
variable {F : Type} [Field F] {U : F}
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec

theorem Root.cast (hU : Root U) {a b : ℕ} (h : a ≡ b [MOD 8380417]) : (a : F) = b :=
  have := hU.char
  (CharP.natCast_eq_natCast F 8380417).2 h

theorem Root.pt_inj (hU : Root U) {i j : ℕ} (hi : i < 200) (hj : j < 200) (h : (pt i : F) = pt j) : i = j := by
  have := hU.char
  have := (CharP.natCast_eq_natCast F 8380417).1 h
  unfold Nat.ModEq at this; omega

/-- Fermat's little theorem for the numbers in F. -/
theorem Root.pow_eq_inv (hU : Root U) (a : ℕ) : (a : F) ^ 8380415 = (a : F)⁻¹ := by
  have := hU.char
  have : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
  by_cases h : (a : F) = 0
  · rw [h, inv_zero, zero_pow (by norm_num)]
  · have e : (a : F) ^ 8380417 = a := by
      have := map_natCast (frobenius F 8380417) a
      rwa [frobenius_def] at this
    refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h ?_)
    rw [← pow_succ, ← pow_succ, one_mul, e]

theorem mul_F (hU : Root U) (a b : U32) (ha : a.val < 8380417) (hb : b.val < 8380417) :
    mldsa.ring.mul a b ⦃ r => r.val < 8380417 ∧ (r.val : F) = a.val * b.val ⦄ := by
  refine spec_mono (Mldsa.mul_spec a b ha hb) fun r ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [← Nat.cast_mul] at h2 ⊢
  exact hU.cast ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2)

theorem sub_F (hU : Root U) (a b : U32) (ha : a.val < 8380417) (hb : b.val < 8380417) :
    mldsa.ring.sub a b ⦃ r => r.val < 8380417 ∧ (r.val : F) = a.val - b.val ⦄ := by
  refine spec_mono (Mldsa.sub_spec a b ha hb) fun r ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [eq_sub_iff_add_eq, ← Nat.cast_add] at h2 ⊢
  exact hU.cast ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2)

attribute [local step] mul_F sub_F
attribute [-step] Mldsa.mul_spec Mldsa.sub_spec

theorem zero_get {k : ℕ} (hk : k < 9) : field.ZERO.val[k]!.val = 0 := by
  unfold field.ZERO
  rw [get_repeat _ (by simpa using hk)]; rfl
theorem zero_reduced : Reduced field.ZERO := fun k hk => by rw [zero_get hk]; norm_num
theorem elem_zero : elem U field.ZERO = 0 := sum_eq_zero fun k hk => by rw [zero_get (mem_range.1 hk)]; simp

@[step] theorem point_spec (i : Usize) (h : i.val < 200) : field.point i ⦃ r => r.val = i.val + 1 ⦄ := by
  unfold field.point
  step*

@[step] theorem scale_add_spec (hU : Root U) (a : Elem) (x : U32) (c : Elem) (ha : Reduced a) (hx : x.val < 8380417)
    (hc : Reduced c) : field.scale_add a x c ⦃ r => Reduced r ∧ elem U r = elem U a * x.val + elem U c ⦄ := by
  unfold field.scale_add field.scale_add_loop
  refine spec_mono (fill_loop _ (fun k v => v.val = (a.val[k]!.val * x.val + c.val[k]!.val) % 8380417) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' y _ hk e _ _
    simp only [field.scale_add_loop.body, e, bind_tc_ok]
    have h1 := ha k hk
    have h2 := hc k hk
    have h3 : a.val[k.val]!.val * x.val ≤ 8380417 * 8380417 := Nat.mul_le_mul h1.le hx.le
    step as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step as ⟨x1, hx1⟩
    have e1 : u1.val = a.val[k.val]!.val := by rw [hu1, hu]; simp
    have e2 : x1.val = x.val := by rw [hx1]; simp
    step as ⟨m, hm⟩
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    have e3 : v1.val = c.val[k.val]!.val := by rw [hv1, hv]; simp
    rw [e1, e2] at hm
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    step as ⟨z, hz⟩
    exact ⟨t, by rw [ht, hs, hm, e3], by rw [hz]⟩
  · intro it it' y e
    simp [field.scale_add_loop.body, e]
  · rintro r ⟨h, -⟩
    refine ⟨fun k hk => h k (by simp) hk ▸ Nat.mod_lt _ (by norm_num), ?_⟩
    simp only [elem, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [h k (by simp) (mem_range.1 hk), hU.cast (Nat.mod_modEq _ _)]
    push_cast; ring

@[step] theorem mul_add_spec (hU : Root U) (a b c : Elem) (ha : Reduced a) (hb : Reduced b) (hc : Reduced c) :
    field.mul_add a b c ⦃ r => Reduced r ∧ elem U r = elem U a * elem U b + elem U c ⦄ := by
  unfold field.mul_add field.mul_add_loop
  refine index_loop _ (fun k (s : Elem × Elem) => Reduced s.1 ∧ Reduced s.2 ∧ elem U s.2 = elem U a * U ^ k ∧
    elem U s.1 = elem U a * (∑ j ∈ range k, (b.val[j]!.val : F) * U ^ j) + elem U c) _ _ _ _ (by simp) (by simp [ha, hc]) ?_ ?_
  · rintro k it it' ⟨s, p⟩ hk e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [field.mul_add_loop.body, e, bind_tc_ok]
    have h5 := hb k hk
    have h6 := h2 8 (by norm_num)
    step*
    refine ⟨_, rfl, sum1_post, fun j hj => ?_, ?_, ?_⟩
    · have := h2 (j - 1) (by omega)
      interval_cases j <;> simp_all
    · rw [pow_succ, ← mul_assoc, ← h3]
      simp only [elem, sum_range_succ, range_zero, sum_empty, ← i1_post, ← i3_post, ← i4_post, ← i5_post, ← i6_post,
        ← i7_post, ← i8_post, ← i9_post, ← i10_post]
      simp [i2_post1]
      linear_combination (-(i1.val : F)) * hU.pow
    · rw [sum1_post1, h3, h4, sum_range_succ, i_post]; ring
  · rintro it it' ⟨s, p⟩ e ⟨h1, h2, h3, h4⟩
    simp only [field.mul_add_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h4⟩

@[step] theorem eval_spec (hU : Root U) (c : Slice Elem) (start step count : Usize) (x : U32) (hx : x.val < 8380417)
    (hc : ∀ a ∈ c.val, Reduced a) (hl : ∀ k < count.val, start.val + k * step.val < c.val.length) :
    field.eval c start step count x ⦃ r => Reduced r ∧
      elem U r = ∑ k ∈ range count.val, elem U c.val[start.val + k * step.val]! * (x.val : F) ^ k ⦄ := by
  unfold field.eval field.eval_loop
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ count.val ∧ Reduced s.1 ∧
    ∑ k ∈ range s.2.val, elem U c.val[start.val + k * step.val]! * (x.val : F) ^ k + elem U s.1 * (x.val : F) ^ s.2.val =
    ∑ k ∈ range count.val, elem U c.val[start.val + k * step.val]! * (x.val : F) ^ k) _ _ _ ?_
    ⟨le_rfl, zero_reduced, by simp [elem_zero]⟩
  rintro ⟨v, k⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.eval_loop.body
  split
  · have h4 := hl (k.val - 1) (by scalar_tac)
    have h5 := hc _ (get_mem h4)
    step as ⟨k1, hk1, _⟩
    rw [← hk1] at h4 h5
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [← hi, ← hi1] at h4 h5
    step as ⟨a, ha⟩
    step as ⟨w, hw, hw'⟩
    refine ⟨by omega, hw, ?_, by scalar_tac⟩
    rw [← h3, show k.val = k1.val + 1 by scalar_tac, sum_range_succ, hw', ha, hi1, hi]
    ring
  · have : k.val = 0 := by scalar_tac
    simp only [spec_ok]
    exact ⟨h2, by simpa [this] using h3⟩

theorem invert_spec (hU : Root U) (a : U32) (ha : a.val < 8380417) :
    field.invert a ⦃ r => r.val < 8380417 ∧ (r.val : F) = (a.val : F)⁻¹ ⦄ := by
  unfold field.invert field.invert_loop mldsa.ring.Q
  step as ⟨e, he, _⟩
  refine loop.spec_decr_nat (fun s => s.2.2.val) (fun s => s.1.val < 8380417 ∧ s.2.1.val < 8380417 ∧
    (s.1.val : F) * (s.2.1.val : F) ^ s.2.2.val = (a.val : F) ^ 8380415) _ _ _ ?_ ⟨by simp, ha, by simp [he]⟩
  rintro ⟨p, s, e⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.invert_loop.body
  split
  · step as ⟨i, hi⟩
    split
    · step*
      refine ⟨power1_post, square1_post, ?_, by scalar_tac⟩
      rw [← h3, power1_post1, square1_post1, show e.val = 2 * e1.val + 1 by scalar_tac]; ring
    · step*
      refine ⟨h1, square1_post, ?_, by scalar_tac⟩
      rw [← h3, square1_post1, show e.val = 2 * e1.val by scalar_tac]; ring
  · simp only [spec_ok]
    refine ⟨h1, ?_⟩
    rw [← hU.pow_eq_inv, ← h3, show e.val = 0 by scalar_tac]; ring
attribute [local step] invert_spec

/-- The parties whose place in w is set. -/
def members (n : ℕ) (w : Std.Array Bool 200#usize) : Finset (Fin n) := univ.filter fun i => w.val[i.val]! = true

theorem prod_members {M : Type} [CommMonoid M] (n : ℕ) (w : Std.Array Bool 200#usize) (j : Fin n) (g : ℕ → M) :
    ∏ m ∈ (members n w).erase j, g m.val = ∏ m ∈ range n, if w.val[m]! = true ∧ m ≠ j.val then g m else 1 := by
  rw [← Fin.prod_univ_eq_prod_range (fun m => if w.val[m]! = true ∧ m ≠ j.val then g m else 1), ← prod_filter]
  congr 1
  ext m; simp [members, Fin.ext_iff, and_comm]

@[step] theorem weight_spec (hU : Root U) (w : Std.Array Bool 200#usize) (n j : Usize) (hn : n.val ≤ 200) (hj : j.val < n.val) :
    field.weight w n j ⦃ r => r.val < 8380417 ∧
      (r.val : F) = _root_.QuorumLock.Opening.weight (members n.val w) (fun i => pt i.val) ⟨j.val, hj⟩ ⦄ := by
  unfold field.weight field.weight_loop
  refine spec_bind (index_loop _ (fun k (s : U32 × U32) => s.1.val < 8380417 ∧ s.2.val < 8380417 ∧
    (s.1.val : F) = (∏ m ∈ range k, if w.val[m]! = true ∧ m ≠ j.val then pt m else 1) ∧
    (s.2.val : F) = ∏ m ∈ range k, if w.val[m]! = true ∧ m ≠ j.val then pt m - pt j.val else 1)
    (fun s : U32 × U32 => s.1.val < 8380417 ∧ s.2.val < 8380417 ∧
    (s.1.val : F) = (∏ m ∈ range n.val, if w.val[m]! = true ∧ m ≠ j.val then pt m else 1) ∧
    (s.2.val : F) = ∏ m ∈ range n.val, if w.val[m]! = true ∧ m ≠ j.val then pt m - pt j.val else 1)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro m it it' ⟨a, b⟩ hm e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [field.weight_loop.body, e, bind_tc_ok]
    step*
    · refine ⟨_, rfl, above1_post, below1_post, ?_, ?_⟩ <;> rw [prod_range_succ, if_pos ⟨by simp_all, by scalar_tac⟩]
      · rw [above1_post1, h3, i_post]; rfl
      · rw [below1_post1, h4, i3_post1, i1_post, i2_post]; rfl
    · refine ⟨_, rfl, h1, h2, ?_, ?_⟩ <;> rw [prod_range_succ, if_neg (by simp_all), mul_one] <;> assumption
    · refine ⟨_, rfl, h1, h2, ?_, ?_⟩ <;> rw [prod_range_succ, if_neg (by simp_all), mul_one] <;> assumption
  · rintro it it' ⟨a, b⟩ e h
    simp only [field.weight_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    step*
    refine ⟨by assumption, ?_⟩
    have e1 := prod_members n.val w ⟨j.val, hj⟩ (pt (F := F))
    have e2 := prod_members n.val w ⟨j.val, hj⟩ fun m => pt (F := F) m - pt j.val
    simp only [_root_.QuorumLock.Opening.weight, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
      eval_X]
    rw [‹((_ : U32).val : F) = a.val * _›, i_post1, h3, h4, ← e1, ← e2, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    rw [← neg_sub (pt m.val : F), inv_neg]; ring

end Refine.QuorumLock
