import Refine.Rime87.Proof.Keycheck.Base
/-! # keycheck.rs: the correlation -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

/-- The array e holds the coefficients of f, then their negatives. -/
def Doubled (e : Array I32 512#usize) (f : Fin 256 → ℤ) : Prop :=
  ∀ k : Fin 256, (e.val[k.val]!).val = f k ∧ (e.val[256 + k.val]!).val = -f k
/-- Coefficient j of f conj(f), as a sum over the places of f. -/
theorem times_conj_sum (f : Fin 256 → ℤ) (j : Fin 256) :
    times f (conj f) j = ∑ i : Fin 256, f i * if i.val + j.val < 256 then f (j + i) else -f (j + i) := by
  rw [times, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun i _ => ?_
  have := i.2; have := j.2
  simp only [Equiv.neg_apply, sub_neg_eq_add, conj, neg_neg, neg_eq_zero]
  by_cases hi : i = 0
  · subst hi; simp [mul_comm]
  · have h1 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have e : (-i).val = 256 - i.val := by rw [Fin.neg_def]; simp only; omega
    rw [if_neg hi]
    by_cases h : i.val + j.val < 256
    · rw [if_pos h, if_neg (by rw [Fin.le_def, e]; omega)]; ring
    · rw [if_neg h, if_pos (by rw [Fin.le_def, e]; omega)]; ring
theorem times_conj_zero (f : Fin 256 → ℤ) : 0 ≤ times f (conj f) 0 := by
  rw [times_conj_sum]
  refine sum_nonneg fun i _ => ?_
  rw [if_pos (by simp), zero_add]; exact mul_self_nonneg _
theorem Doubled.shift {e f} (h : Doubled e f) (i j : Fin 256) :
    (e.val[j.val + i.val]!).val = if i.val + j.val < 256 then f (j + i) else -f (j + i) := by
  have := i.2; have := j.2
  split_ifs with c
  · rw [← (h (j + i)).1, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  · rw [← (h (j + i)).2, Fin.val_add, show 256 + (j.val + i.val) % 256 = j.val + i.val by omega]
theorem Doubled.small {e f} (h : Doubled e f) {B : ℕ} (hf : Small B f) {i : ℕ} (hi : i < 512) :
    (e.val[i]!).val.natAbs ≤ B := by
  by_cases c : i < 256
  · rw [(h ⟨i, c⟩).1]; exact hf _
  · have := (h ⟨i - 256, by omega⟩).2
    rw [show 256 + (i - 256) = i by omega] at this
    rw [this, Int.natAbs_neg]; exact hf _
theorem correlation_spec (e : Array I32 512#usize) (f : Fin 256 → ℤ) (h : Doubled e f) {B : ℕ} (hf : Small B f)
    (hB : B ≤ 2 ^ 27) (j : Usize) (hj : j.val < 256) :
    keycheck.correlation e j ⦃ r => r.val = times f (conj f) ⟨j.val, hj⟩ ∧ r.val.natAbs ≤ 256 * B * B ⦄ := by
  unfold keycheck.correlation
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun n hn => ?_
  replace hn : n.val = j.val + 256 := hn
  refine spec_bind (Array.index_SliceIndexRangeUsizeSlice.step e _ (by scalar_tac) (by scalar_tac)) fun s ⟨hs, hl⟩ => ?_
  dsimp only at hs hl
  have hBB : B * B ≤ 2 ^ 27 * 2 ^ 27 := Nat.mul_le_mul hB hB
  unfold keycheck.correlation_loop
  refine range_loop _ 256 (fun i (x : I64) => x.val = ∑ k ∈ range i, (e.val[k]!).val * (e.val[j.val + k]!).val ∧
    x.val.natAbs ≤ i * (B * B)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi q ⟨h1, h2⟩
    unfold keycheck.correlation_loop.body
    dsimp only; rw [q]; simp only [bind_tc_ok]
    refine spec_bind (index_get e i (by scalar_tac)) fun a ha => ?_
    refine spec_bind (IScalar.cast_inBounds_spec .I64 a (by scalar_tac)) fun a' ha' => ?_
    refine spec_bind (Slice.index_usize_spec s i (by scalar_tac)) fun b hb => ?_
    replace hb : b = e.val[j.val + i.val]! := by
      rw [hb, ← getElem!_pos s.val i.val (by scalar_tac), hs, List.getElem!_slice _ _ _ _ (by simp; omega)]
    refine spec_bind (IScalar.cast_inBounds_spec .I64 b (by scalar_tac)) fun b' hb' => ?_
    have m : (a'.val * b'.val).natAbs ≤ B * B := by
      rw [Int.natAbs_mul, ha', hb', ha, hb]
      exact Nat.mul_le_mul (h.small hf (by omega)) (h.small hf (by omega))
    have m' : i.val * (B * B) ≤ 256 * (2 ^ 27 * 2 ^ 27) := Nat.mul_le_mul hi.le hBB
    have hc := wrapping_mul_i64 a' b' (by omega)
    simp only [Std.lift, bind_tc_ok]
    generalize core.num.I64.wrapping_mul a' b' = c at hc ⊢
    have w := wrapping_add_i64 x c (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [w, sum_range_succ, h1, hc, ha', hb', ha, hb]
    · rw [w, Nat.succ_mul]; omega
  · rintro it x q ⟨h1, h2⟩
    unfold keycheck.correlation_loop.body
    dsimp only; rw [q]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [mul_assoc]; exact h2⟩
    rw [h1, times_conj_sum, ← Fin.sum_univ_eq_sum_range fun k => (e.val[k]!).val * (e.val[j.val + k]!).val]
    exact sum_congr rfl fun i _ => by rw [(h i).1, h.shift i ⟨_, hj⟩]
end Rime.Mldsa87.MaskedForm.Tie
