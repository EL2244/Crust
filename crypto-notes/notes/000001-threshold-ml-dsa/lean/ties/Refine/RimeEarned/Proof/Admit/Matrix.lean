import Refine.RimeEarned.Proof.Admit.Kernel
/-! # The matrix of a row -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
open Chol
theorem pos_lt {m i i' j : ℕ} (h : i < i') (hj : j < m) : m * i + j < m * i' := by
  have : m * (i + 1) ≤ m * i' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at this; omega
theorem vset_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (y : T) (p : ℕ) (h : i.val < v.val.length) :
    (v.set i y).val[p]! = if p = i.val then y else v.val[p]! := by
  split
  · next c => subst c; simp_lists
  · simp_lists
theorem shl_fit (a : ℤ) (n : ℕ) (h : 0 ≤ a ∧ a * 2 ^ n < 2 ^ 63) : (a <<< n).bmod I64.size = a * 2 ^ n := by
  have := h.1
  rw [Int.shiftLeft_eq, I64.size, I64.numBits]
  exact exact_word (by rw [abs_of_nonneg (by positivity)]; exact h.2)
theorem i64_ends : I64.min = -2 ^ 63 ∧ I64.max = 2 ^ 63 - 1 := by simp [I64.min, I64.max, I64.numBits]
theorem matrix_inner_spec (k : Array I64 256#usize) (s : Slice U8) (m i e : Usize) (a : alloc.vec.Vec I64) (K : ℕ → ℤ) (f : ℕ → ℕ)
    (hk : ∀ j < 256, (k.val[j]!).val = K j ∧ |K j| ≤ 2 ^ 60) (hm : s.length = m.val ∧ m.val ≤ 41) (hi : i.val < m.val) (he : e.val = i.val + 1)
    (hf : ∀ j < m.val, (s.val[j]!).val = f j) (mono : ∀ j ≤ i.val, f j ≤ f i.val) (la : a.length = m.val * m.val)
    (zero : ∀ p, m.val * i.val ≤ p → (a.val[p]!).val = 0) :
    admit.matrix_loop0_loop0 ⟨0#usize, e⟩ k s m a i ⦃ r => r.length = m.val * m.val ∧ ∀ p, (r.val[p]!).val =
      if m.val * i.val ≤ p ∧ p ≤ m.val * i.val + i.val then -K (f i.val - f (p - m.val * i.val)) else (a.val[p]!).val ⦄ := by
  unfold admit.matrix_loop0_loop0
  have b1 := pos_lt (m := m.val) hi hi
  have b2 : m.val * m.val ≤ 41 * 41 := Nat.mul_le_mul hm.2 hm.2
  have := @usize_big
  refine index_loop _ (fun j (r : alloc.vec.Vec I64) => r.length = m.val * m.val ∧ ∀ p, (r.val[p]!).val =
    if m.val * i.val ≤ p ∧ p < m.val * i.val + j then -K (f i.val - f (p - m.val * i.val)) else (a.val[p]!).val) _ _ _ _
    (by simp) ⟨la, fun p => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro j it it' r hj en ⟨lr, hr⟩
    have hj : j.val ≤ i.val := by omega
    simp only [admit.matrix_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e1 : i1.val = f i.val := by rw [← hf _ hi, h1]; simp_lists
    have e2 : i2.val = f j.val := by rw [← hf _ (by omega), h2]; simp_lists
    have := mono _ hj
    step as ⟨i3, h3⟩
    have e4 : (core.convert.num.FromUsizeU8.from i3).val = f i.val - f j.val := by rw [← e1, ← e2, ← h3]; simp
    have l4 : f i.val - f j.val < 256 := by rw [← e1]; scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨i5, h5⟩
    obtain ⟨k1, k2⟩ := hk _ l4
    have e5 : i5.val = K (f i.val - f j.val) := by rw [← k1, h5, ← e4]; simp_lists
    refine spec_bind (Usize.mul_spec (by omega)) fun i6 h6 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i7 h7 => ?_
    have lr' : r.val.length = m.val * m.val := lr
    step as ⟨i8, back, h8, hb⟩
    have e8 : i8.val = 0 := by
      have := hr i7.val
      rw [if_neg (by omega), zero _ (by omega)] at this
      rw [← this, h8]; simp_lists
    rw [abs_le, ← e5] at k2
    step as ⟨i9, h9⟩
    refine ⟨_, rfl, by rw [hb]; simpa using lr, fun p => ?_⟩
    rw [hb]
    by_cases d : p = i7.val
    · subst d
      rw [if_pos (by omega), show i7.val - m.val * i.val = j.val by omega, ← e5, show -i5.val = i9.val by omega]; simp_lists
    · rw [show ((r.set i7 i9).val[p]!) = r.val[p]! by simp_lists, hr]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r en ⟨lr, hr⟩
    simp only [admit.matrix_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, lr, fun p => by rw [hr]; exact if_congr (by omega) rfl rfl⟩
theorem matrix_loop_spec (k : Array I64 256#usize) (s : Slice U8) (m : Usize) (K : ℕ → ℤ) (f : ℕ → ℕ)
    (hk : ∀ j < 256, (k.val[j]!).val = K j ∧ |K j| ≤ 2 ^ 60) (hm : s.length = m.val ∧ m.val ≤ 41)
    (hf : ∀ j < m.val, (s.val[j]!).val = f j) (mono : ∀ i < m.val, ∀ j ≤ i, f j ≤ f i) (a : alloc.vec.Vec I64)
    (la : a.length = m.val * m.val) (ha : ∀ p : ℕ, (a.val[p]!).val = 0) :
    admit.matrix_loop0 ⟨0#usize, m⟩ k s m a ⦃ r => r.length = m.val * m.val ∧ ∀ i < m.val, ∀ j ≤ i,
      (r.val[m.val * i + j]!).val = (if i = j then (2 ^ 60 - m.val * 2 ^ 36 : ℤ) else 0) - K (f i - f j) ⦄ := by
  unfold admit.matrix_loop0
  have b2 : m.val * m.val ≤ 41 * 41 := Nat.mul_le_mul hm.2 hm.2
  have := @usize_big
  have := hm.2
  refine index_loop _ (fun i (r : alloc.vec.Vec I64) => r.length = m.val * m.val ∧ (∀ i' < i, ∀ j ≤ i',
      (r.val[m.val * i' + j]!).val = (if i' = j then (2 ^ 60 - m.val * 2 ^ 36 : ℤ) else 0) - K (f i' - f j)) ∧
      ∀ p, m.val * i ≤ p → (r.val[p]!).val = 0) _ _ _ _ (by simp) ⟨la, by simp, fun p _ => ha p⟩ ?_ ?_
  · rintro i it it' r hi en ⟨lr, hr, hz⟩
    have b1 := pos_lt (m := m.val) hi hi
    simp only [admit.matrix_loop0.body, en, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by show i.val + 1 ≤ _; omega)) fun e he => ?_
    refine spec_bind (matrix_inner_spec k s m i e r K f hk hm hi he hf (mono _ hi) lr hz) fun a1 ⟨l1, h1⟩ => ?_
    have ends := i64_ends
    step as ⟨i2, e2⟩
    rw [shl_fit 1 60 (by norm_num)] at e2
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 m (by clear * - this; scalar_tac)) fun i3 h3 => ?_
    step as ⟨i4, e4⟩
    rw [shl_fit _ 36 (by omega)] at e4
    refine spec_bind (I64.sub_spec (by omega) (by omega)) fun i5 h5 => ?_
    refine spec_bind (Usize.mul_spec (by omega)) fun i6 h6 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i7 h7 => ?_
    have l1' : a1.val.length = m.val * m.val := l1
    have l7 : i7.val < a1.val.length := by omega
    have e7 := h1 i7.val
    rw [if_pos (by omega), show i7.val - m.val * i.val = i.val by omega] at e7
    have k2 := abs_le.1 (hk (f i.val - f i.val) (by omega)).2
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec a1 i7 l7) ?_
    rintro ⟨i8, back⟩ ⟨h8, hb⟩
    rw [getElem!_pos a1.val _ l7, ← h8] at e7
    simp only [uncurry_apply_pair]
    refine spec_bind (I64.add_spec (by omega) (by omega))
      fun i9 h9 => ?_
    rw [spec_ok]
    refine ⟨_, rfl, by rw [hb]; simpa using l1, fun i' hi' j hj => ?_, fun p hp => ?_⟩
    · rw [hb, vset_at _ _ _ _ l7]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with c | rfl
      · have := pos_lt (m := m.val) (j := j) c (by omega)
        rw [if_neg (by omega), h1, if_neg (by omega), hr i' c j hj]
      · by_cases d : i.val = j
        · subst d
          rw [if_pos rfl, if_pos (by omega)]; omega
        · rw [if_neg (by omega), h1, if_pos (by omega), if_neg d, Nat.add_sub_cancel_left, zero_sub]
    · rw [Nat.mul_succ] at hp
      rw [hb, vset_at _ _ _ _ l7, if_neg (by omega), h1, if_neg (by omega), hz p (by omega)]
  · rintro it it' r en ⟨lr, hr, -⟩
    simp only [admit.matrix_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, lr, hr⟩
theorem matrix_spec (k : Array I64 256#usize) (s : Slice U8) (m : ℕ) (K : ℕ → ℤ) (f : ℕ → ℕ)
    (hk : ∀ j < 256, (k.val[j]!).val = K j ∧ |K j| ≤ 2 ^ 60) (hm : s.length = m ∧ m ≤ 41)
    (hf : ∀ j < m, (s.val[j]!).val = f j) (mono : ∀ i < m, ∀ j ≤ i, f j ≤ f i) :
    admit.matrix k s ⦃ r => r.length = m * m ∧ ∀ i < m, ∀ j ≤ i,
      (r.val[m * i + j]!).val = (if i = j then (2 ^ 60 - m * 2 ^ 36 : ℤ) else 0) - K (f i - f j) ⦄ := by
  unfold admit.matrix
  have em : s.len.val = m := by simpa using hm.1
  have b2 : m * m ≤ 41 * 41 := Nat.mul_le_mul hm.2 hm.2
  have := @usize_big
  refine spec_bind (Usize.mul_spec (by rw [em]; omega)) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun a ⟨ha, la⟩ => ?_
  subst em
  refine matrix_loop_spec k s _ K f hk hm hf mono a (la.trans hn) fun p => ?_
  rw [ha, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
end Adm
end Refine.RimeEarned
