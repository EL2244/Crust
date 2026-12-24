import Refine.MoulinHelped.Core.Proof.Field.F4Mul
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
open Refine.Helped.Small (F4 vals4 elem4)

def f4RowSum (row b : field.F4) (n : ℕ) : ℕ := ∑ k ∈ range n, (row.val[k]!).val * (b.val[k]!).val

theorem f4RowSum_succ (row b : field.F4) (n : ℕ) :
    f4RowSum row b (n + 1) = f4RowSum row b n + (row.val[n]!).val * (b.val[n]!).val := by
  unfold f4RowSum; rw [sum_range_succ]

theorem f4RowSum_le (row b : field.F4) (hr : F4Ok row) (hb : F4Ok b) (n : ℕ) (hn : n ≤ 4) :
    f4RowSum row b n ≤ n * 16476570255361 ^ 2 := by
  unfold f4RowSum
  calc ∑ k ∈ range n, (row.val[k]!).val * (b.val[k]!).val ≤ ∑ _k ∈ range n, 16476570255361 ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        have hk4 : k < 4 := by simp at hk; omega
        have h1 : (row.val[k]!).val < 16476570255361 := by
          have := f4_ok_idx hr k hk4; unfold FpOk at this; simpa [getElem!_pos row.val k (by simp [row.property]; omega)] using this
        have h2 : (b.val[k]!).val < 16476570255361 := by
          have := f4_ok_idx hb k hk4; unfold FpOk at this; simpa [getElem!_pos b.val k (by simp [b.property]; omega)] using this
        nlinarith
    _ = n * 16476570255361 ^ 2 := by simp

theorem f4_under_inner (b row : field.F4) (hb : F4Ok b) (hr : F4Ok row) :
    field.F4.under_loop0_loop0 b row 0#u128 0#usize ⦃ r => r.1 = b ∧ r.2.val = f4RowSum row b 4 ⦄ := by
  unfold field.F4.under_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : field.F4 × U128 × Usize => 4 - p.2.2.val)
    (inv := fun p => p.1 = b ∧ p.2.2.val ≤ 4 ∧ p.2.1.val = f4RowSum row b p.2.2.val)
  · rintro ⟨b', sum, s⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    subst h1
    unfold field.F4.under_loop0_loop0.body
    split
    · have hs : s.val < 4 := by scalar_tac
      step*
      have hf : f.val = (row.val[s.val]!).val := by rw [f_post, getElem!_pos row.val s.val (by simp [row.property]; omega)]
      have hf1 : f1.val = (b'.val[s.val]!).val := by rw [f1_post, getElem!_pos b'.val s.val (by simp [b'.property]; omega)]
      have hsucc := f4RowSum_succ row b' s.val
      have hle := f4RowSum_le row b' hr hb (s.val + 1) (by omega)
      refine ⟨by omega, ?_, by omega⟩
      have hi : i.val = (row.val[s.val]!).val * (b'.val[s.val]!).val := by rw [i_post, hf, hf1]
      rw [sum1_post, core.num.U128.wrapping_add_val_eq, size128, s1_post, hsucc, h3, hi]
      apply Nat.mod_eq_of_lt
      rw [hsucc] at hle
      have h4 : (s.val + 1) * 16476570255361 ^ 2 ≤ 4 * 16476570255361 ^ 2 := Nat.mul_le_mul_right _ (by omega)
      calc _ ≤ _ := hle
        _ ≤ _ := h4
        _ < _ := by norm_num
    · have : s.val = 4 := by scalar_tac
      simp only [spec_ok]
      exact ⟨trivial, by rw [h3, this]⟩
  · refine ⟨by simp, by simp, by simp [f4RowSum]⟩

theorem f4RowSum_four (row b : field.F4) :
    (f4RowSum row b 4 : Moulin.Fp) = ∑ s : Fin 4, fpOf (cell4 row s) * fpOf (cell4 b s) := by
  have hr := row.property; have hb := b.property
  simp only [f4RowSum, sum_range_succ, sum_range_zero, Fin.sum_univ_four, fpOf, cell4, List.get_eq_getElem]
  simp [getElem!_pos, hr, hb]

theorem cell4_set (p : field.F4) (c : Usize) (f : U64) (c2 : Fin 4) :
    cell4 (p.set c f) c2 = if c2.val = c.val then f else cell4 p c2 := by
  unfold cell4
  simp only [Array.set, List.get_eq_getElem, List.getElem_set]
  by_cases h : c2.val = c.val <;> simp [h, eq_comm]

theorem row_ok (m : Array (Array U64 4#usize) 4#usize) (hm : ∀ c s, FpOk (cell44 m c s)) (c : ℕ) (hc : c < 4) :
    F4Ok ((m.val)[c]'(by simp [m.property]; omega)) := fun s => hm ⟨c, hc⟩ s

attribute [local step] f4_under_inner

theorem f4_under_outer (b : field.F4) (m : Array (Array U64 4#usize) 4#usize) (p : field.F4) (hb : F4Ok b)
    (hm : ∀ c s, FpOk (cell44 m c s)) :
    field.F4.under_loop0 b m p 0#usize ⦃ r => ∀ c, FpOk (cell4 r c) ∧
      fpOf (cell4 r c) = ∑ s, fpOf (cell44 m c s) * vals4 (f4Of b) s ⦄ := by
  unfold field.F4.under_loop0
  apply loop.spec_decr_nat (measure := fun q : field.F4 × field.F4 × Usize => 4 - q.2.2.val)
    (inv := fun q => q.1 = b ∧ q.2.2.val ≤ 4 ∧ ∀ c2 : Fin 4, c2.val < q.2.2.val → FpOk (cell4 q.2.1 c2) ∧
      fpOf (cell4 q.2.1 c2) = ∑ s, fpOf (cell44 m c2 s) * vals4 (f4Of b) s)
  · rintro ⟨b', p', c'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    subst h1
    unfold field.F4.under_loop0.body
    split
    · have hc : c'.val < 4 := by scalar_tac
      have hrow := row_ok m hm c'.val hc
      step*
      · rw [self1_post1]
        have := f4RowSum_le row b' (by rw [row_post]; exact hrow) hb 4 le_rfl
        calc _ ≤ _ := this
          _ < _ := by norm_num
      · refine ⟨self1_post, by omega, fun c2 hc2 => ?_, by omega⟩
        rw [a_post, cell4_set]
        by_cases e : c2.val = c'.val
        · rw [if_pos e]
          refine ⟨f_post, ?_⟩
          rw [f_post1, self1_post1, f4RowSum_four]
          have : c2 = ⟨c'.val, hc⟩ := Fin.ext e
          subst this
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [f4_vals, row_post]
          rfl
        · rw [if_neg e]; exact h3 c2 (by omega)
    · have : c'.val = 4 := by scalar_tac
      simp only [spec_ok]
      exact fun c2 => h3 c2 (by omega)
  · refine ⟨by simp, by simp, fun c2 h => absurd h (by simp)⟩

@[step] theorem f4_under_spec' (b : field.F4) (m : Array (Array U64 4#usize) 4#usize) (hb : F4Ok b)
    (hm : ∀ c s, FpOk (cell44 m c s)) :
    field.F4.under b m ⦃ r => F4Ok r ∧ ∀ c, vals4 (f4Of r) c = ∑ s, fpOf (cell44 m c s) * vals4 (f4Of b) s ⦄ := by
  unfold field.F4.under
  refine spec_bind (f4_under_outer b m _ hb hm) fun r hr => ?_
  simp only [spec_ok]
  exact ⟨fun c => (hr c).1, fun c => by rw [f4_vals]; exact (hr c).2⟩

@[step] theorem f4_mul_spec' (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithMulF4F4.mul a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a * f4Of b ⦄ := by
  unfold field.F4.Insts.CoreOpsArithMulF4F4.mul
  refine spec_bind (f4_matrix_spec' a ha) fun m hm => ?_
  refine spec_mono (f4_under_spec' b m hb fun c s => (hm c s).1) ?_
  rintro r ⟨hr, hv⟩
  refine ⟨hr, f4_ext fun c => ?_⟩
  rw [hv c, Extension.vals_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [(hm c s).2]; rfl
end Refine.Helped
