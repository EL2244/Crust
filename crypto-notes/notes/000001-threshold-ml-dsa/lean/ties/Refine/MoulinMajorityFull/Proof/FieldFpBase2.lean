import Refine.MoulinMajorityFull.Proof.FieldFpBase
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem shift_step (e j : ℕ) : e >>> j = 2 * (e >>> (j + 1)) + (e >>> j &&& 1) := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem fp_one_ok : FpOk field.Fp.ONE := by unfold FpOk field.Fp.ONE; simp
theorem fp_one_val : fpOf field.Fp.ONE = 1 := by unfold fpOf field.Fp.ONE; simp

theorem fp_pow_loop_spec (a : field.Fp) (e : U64) (r : field.Fp) (i : U32) (ha : FpOk a) (hr : FpOk r)
    (hi : i.val ≤ 64) (hrv : fpOf r = fpOf a ^ (e.val >>> i.val)) :
    field.Fp.pow_loop a e r i ⦃ res => FpOk res ∧ fpOf res = fpOf a ^ e.val ⦄ := by
  unfold field.Fp.pow_loop
  apply loop.spec_decr_nat (measure := fun p : field.Fp × U32 => p.2.val)
    (inv := fun p : field.Fp × U32 => FpOk p.1 ∧ p.2.val ≤ 64 ∧ fpOf p.1 = fpOf a ^ (e.val >>> p.2.val))
  · rintro ⟨r, i⟩ ⟨hr, hi, hrv⟩
    simp only at hr hi hrv ⊢
    unfold field.Fp.pow_loop.body
    split
    · step*
      all_goals
        have hj : i.val = i1.val + 1 := by omega
        have hb : i3.val = e.val >>> i1.val &&& 1 := by rw [i3_post, UScalar.val_and, i2_post]; rfl
        have hs := shift_step e.val i1.val
        rw [hj] at hrv
      · have hb1 : i3.val = 1 := by rw [‹i3 = 1#u64›]; rfl
        refine ⟨r1_post, by omega, ?_, by omega⟩
        rw [r1_post1, f_post1, hrv, hs, ← hb, hb1]; ring
      · have hb0 : i3.val = 0 := by
          have h1 : i3.val ≠ 1 := fun h => ‹¬ i3 = 1#u64› (UScalar.eq_of_val_eq (by rw [h]; rfl))
          have h2 : i3.val ≤ 1 := by rw [hb]; exact Nat.and_le_right
          omega
        refine ⟨r1_post, by omega, ?_, by omega⟩
        rw [r1_post1, hrv, hs, ← hb, hb0]; ring
    · have h0 : i.val = 0 := by
        by_contra h
        exact ‹¬ i > 0#u32› (by scalar_tac)
      simp only [spec_ok]
      refine ⟨hr, ?_⟩
      rw [hrv, h0, Nat.shiftRight_zero]
  · exact ⟨hr, hi, hrv⟩

theorem lz_le (e : U64) : BitVec.leadingZeros e.bv ≤ 64 := by
  unfold BitVec.leadingZeros; split <;> omega

theorem lz_spec (e : U64) : (core.num.U64.leading_zeros e).val ≤ 64 ∧
    e.val >>> (64 - (core.num.U64.leading_zeros e).val) = 0 := by
  have he : e.val < 2 ^ 64 := by scalar_tac
  have hv : (core.num.U64.leading_zeros e).val = BitVec.leadingZeros e.bv := by
    unfold core.num.U64.leading_zeros
    have := lz_le e
    simp [UScalar.val]
    omega
  rw [hv]
  refine ⟨lz_le e, ?_⟩
  unfold BitVec.leadingZeros
  split
  · rename_i h
    have : e.val = 0 := by show e.bv.toNat = 0; rw [h]; rfl
    simp [this]
  · rename_i h
    have h0 : e.val ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by exact h'))
    have hlog : Nat.log 2 e.bv.toNat = Nat.log 2 e.val := rfl
    have hl : Nat.log 2 e.val < 64 := Nat.log_lt_of_lt_pow h0 he
    rw [hlog, show 64 - (64 - Nat.log 2 e.val - 1) = Nat.log 2 e.val + 1 by omega, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

@[step] theorem fp_pow_spec' (a : field.Fp) (e : U64) (ha : FpOk a) :
    field.Fp.pow a e ⦃ r => FpOk r ∧ fpOf r = fpOf a ^ e.val ⦄ := by
  have hl := lz_spec e
  unfold field.Fp.pow
  step*
  refine fp_pow_loop_spec a e _ i1 ha fp_one_ok (by rw [i1_post]; simp only [UScalarTy.numBits]; omega) ?_
  rw [fp_one_val, i1_post, i_post]
  simp only [UScalarTy.numBits]
  rw [hl.2, pow_zero]

@[step] theorem fp_times_spec' (a b : field.Fp) : field.Fp.times a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold field.Fp.times
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  step*

def natAt (l : List field.Fp) (k : ℕ) : ℕ := (l.map (·.val)).getD k 0

def dotNat (a b : List field.Fp) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, natAt a k * natAt b k

theorem natAt_lt {l : List field.Fp} (hl : ∀ x ∈ l, FpOk x) (k : ℕ) : natAt l k < 16476570255361 := by
  unfold natAt
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
    exact hl _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by simpa using h)]; norm_num

theorem dotNat_le {a b : List field.Fp} (ha : ∀ x ∈ a, FpOk x) (hb : ∀ x ∈ b, FpOk x) (n : ℕ) :
    dotNat a b n ≤ n * 16476570255361 ^ 2 := by
  unfold dotNat
  calc ∑ k ∈ Finset.range n, natAt a k * natAt b k ≤ ∑ _k ∈ Finset.range n, 16476570255361 ^ 2 :=
        Finset.sum_le_sum fun k _ => by have := natAt_lt ha k; have := natAt_lt hb k; nlinarith
    _ = n * 16476570255361 ^ 2 := by simp

theorem natAt_get {l : List field.Fp} {k : ℕ} (h : k < l.length) : natAt l k = (l[k]).val := by
  unfold natAt; rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

theorem dotNat_succ (a b : List field.Fp) (n : ℕ) :
    dotNat a b (n + 1) = dotNat a b n + natAt a n * natAt b n := by
  unfold dotNat; rw [Finset.sum_range_succ]

theorem fp_dot_loop_spec (a b : Slice field.Fp) (count : Usize) (sum : U128) (i : Usize)
    (ha : ∀ x ∈ a.val, FpOk x) (hb : ∀ x ∈ b.val, FpOk x)
    (hca : count.val ≤ a.val.length) (hcb : count.val ≤ b.val.length)
    (hn : count.val < 2 ^ 32) (hi : i.val ≤ count.val) (hs : sum.val = dotNat a.val b.val i.val) :
    field.Fp.dot_loop a b count sum i ⦃ r => r.val = dotNat a.val b.val count.val ⦄ := by
  unfold field.Fp.dot_loop
  apply loop.spec_decr_nat (measure := fun p : U128 × Usize => count.val - p.2.val)
    (inv := fun p : U128 × Usize => p.2.val ≤ count.val ∧ p.1.val = dotNat a.val b.val p.2.val)
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    simp only at hj hs ⊢
    unfold field.Fp.dot_loop.body
    split
    · step*
      have hjc : j.val < count.val := by scalar_tac
      have hd := dotNat_succ a.val b.val j.val
      rw [natAt_get (by omega), natAt_get (by omega), ← f_post, ← f1_post] at hd
      have hbound := dotNat_le ha hb (j.val + 1)
      rw [hd] at hbound
      have hsum : sum1.val = s.val + i1.val := by
        rw [sum1_post, core.num.U128.wrapping_add_val_eq, size128]
        apply Nat.mod_eq_of_lt
        rw [hs, i1_post]
        have : (j.val + 1) * 16476570255361 ^ 2 < 2 ^ 128 := by nlinarith
        omega
      refine ⟨by omega, ?_, by omega⟩
      rw [i2_post, hd, hsum, hs, i1_post]
    · simp only [spec_ok]
      have : j.val = count.val := by scalar_tac
      rw [hs, this]
  · exact ⟨hi, hs⟩
end Refine.MoulinMajorityFull
