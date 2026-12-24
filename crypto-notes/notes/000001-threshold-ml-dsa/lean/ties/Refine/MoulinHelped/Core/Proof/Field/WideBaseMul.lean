import Refine.MoulinHelped.Core.Proof.Field.Extension
import Refine.MoulinHelped.Core.Proof.Field.WideBase
open Common
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core

def wideRow (a : Fin 8 → Fq) (c s : Fin 8) : Fq := (if s ≤ c then 1 else 5) * a (c - s)

theorem wide_cell8_set (p : field.F8) (c : Usize) (f : U32) (c2 : Fin 8) :
    wcell8 (p.set c f) c2 = if c2.val = c.val then f else wcell8 p c2 := by
  unfold wcell8
  simp only [Array.set, List.get_eq_getElem, List.getElem_set]
  by_cases h : c2.val = c.val <;> simp [h, eq_comm]

theorem wide_five : FqOk 5#u32 ∧ fqOf 5#u32 = 5 := by
  unfold FqOk fqOf; simp [Common.q]

theorem wide_fin8_sub (c s : Fin 8) : (c - s).val = if s.val ≤ c.val then c.val - s.val else c.val + 8 - s.val := by
  rw [Fin.sub_def]; simp only [Fin.val_mk]; split_ifs <;> omega

theorem wide_cell_idx (a : field.F8) (i : Fin 8) (k : ℕ) (hk : k < a.val.length) (h : i.val = k) :
    wcell8 a i = a.val[k] := by
  unfold wcell8; simp only [List.get_eq_getElem]; congr

theorem wide_row_inner (a : field.F8) (row : field.F8) (c : Usize) (ha : F8Ok a) (hc : c.val < 8) :
    field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0 a c row 0#usize ⦃ r => r.1 = a ∧
      ∀ s2, FqOk (wcell8 r.2 s2) ∧ fqOf (wcell8 r.2 s2) = wideRow (Small.vals8 (f8Of a)) ⟨c.val, hc⟩ s2 ⦄ := by
  unfold field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : field.F8 × field.F8 × Usize => 8 - p.2.2.val)
    (inv := fun p => p.1 = a ∧ p.2.2.val ≤ 8 ∧ ∀ s2 : Fin 8, s2.val < p.2.2.val → FqOk (wcell8 p.2.1 s2) ∧
        fqOf (wcell8 p.2.1 s2) = wideRow (Small.vals8 (f8Of a)) ⟨c.val, hc⟩ s2)
  · rintro ⟨a', row', s'⟩ ⟨h1, h2, h4⟩
    simp only at h1 h2 h4 ⊢
    subst h1
    unfold field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0.body
    split
    · have hs' : s'.val < 8 := by scalar_tac
      have hf : ∀ f : U32, FqOk f → fqOf f = wideRow (Small.vals8 (f8Of a')) ⟨c.val, hc⟩ ⟨s'.val, hs'⟩ →
          ∀ s1 : Usize, s1.val = s'.val + 1 →
          s1.val ≤ 8 ∧ (∀ s2 : Fin 8, s2.val < s1.val → FqOk (wcell8 (row'.set s' f) s2) ∧
            fqOf (wcell8 (row'.set s' f) s2) = wideRow (Small.vals8 (f8Of a')) ⟨c.val, hc⟩ s2) ∧
          8 - s1.val < 8 - s'.val := by
        intro f hf hv s1 hs1
        refine ⟨by omega, fun s2 hs2 => ?_, by omega⟩
        rw [wide_cell8_set]
        by_cases e : s2.val = s'.val
        · have : s2 = ⟨s'.val, hs'⟩ := Fin.ext e
          subst this; simp [hf, hv]
        · simp only [e, if_false]; exact h4 s2 (by omega)
      split
      · step*
        subst_vars
        have hx : x.val < 8 := by omega
        refine hf _ (wide_f8_ok_idx ha _ hx) ?_ _ s1_post
        have e : (⟨c.val, hc⟩ - ⟨s'.val, hs'⟩ : Fin 8) = ⟨x.val, hx⟩ :=
          Fin.ext (by rw [wide_fin8_sub]; simp only; split_ifs <;> omega)
        unfold wideRow
        rw [e, wide_f8_vals, if_pos (by simp only [Fin.le_def]; omega), one_mul]
        rfl
      · have hlt : c.val < s'.val := by scalar_tac
        step*
        all_goals first | exact wide_five.1 | (subst_vars; exact wide_f8_ok_idx ha _ (by omega)) | skip
        rw [x_post] at f_post1
        subst_vars
        refine hf f f_post ?_ s1 s1_post
        rw [f_post1, wide_five.2]
        unfold wideRow
        rw [if_neg (by simp only [Fin.le_def]; omega), wide_f8_vals]
        congr 2
        exact (wide_cell_idx a' _ _ _ (by rw [wide_fin8_sub]; simp only; split_ifs <;> omega)).symm
    · have : s'.val = 8 := by scalar_tac
      simp only [spec_ok]
      exact ⟨trivial, fun s2 => h4 s2 (by omega)⟩
  · refine ⟨by simp, by simp, fun s2 h => absurd h (by simp)⟩

theorem wide_slice_val (a : Std.Array U32 8#usize) : (Array.to_slice a).val = a.val := by
  first | exact Array.to_slice_val a | simp [Array.to_slice]

theorem wide_ok_mem {x : field.F8} (h : ∀ i, FqOk (wcell8 x i)) : ∀ y ∈ x.val, FqOk y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hk8 : k < 8 := by simpa [x.property] using hk
  simpa [wcell8] using h ⟨k, hk8⟩

theorem wide_dotOf8 (x y : field.F8) :
    dotOf fqOf x.val y.val = ∑ s : Fin 8, fqOf (wcell8 x s) * fqOf (wcell8 y s) := by
  have hx := x.property; have hy := y.property
  unfold dotOf
  rw [hx, hy, min_self, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : s.val < 8 := s.isLt
  simp [wcell8, List.getElem?_eq_getElem (show s.val < x.val.length by rw [hx]; exact hs),
    List.getElem?_eq_getElem (show s.val < y.val.length by rw [hy]; exact hs)]

attribute [local step] wide_row_inner

theorem wide_mul_outer (a b : field.F8) (p : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0 a b p 0#usize ⦃ r => ∀ c, FqOk (wcell8 r c) ∧
      fqOf (wcell8 r c) = ∑ s, wideRow (Small.vals8 (f8Of a)) c s * Small.vals8 (f8Of b) s ⦄ := by
  unfold field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0
  apply loop.spec_decr_nat (measure := fun q : field.F8 × field.F8 × field.F8 × Usize => 8 - q.2.2.2.val)
    (inv := fun q => q.1 = a ∧ q.2.1 = b ∧ q.2.2.2.val ≤ 8 ∧ ∀ c2 : Fin 8, c2.val < q.2.2.2.val → FqOk (wcell8 q.2.2.1 c2) ∧
      fqOf (wcell8 q.2.2.1 c2) = ∑ s, wideRow (Small.vals8 (f8Of a)) c2 s * Small.vals8 (f8Of b) s)
  · rintro ⟨a', b', p', c'⟩ ⟨h1, h1', h2, h3⟩
    simp only at h1 h1' h2 h3 ⊢
    subst h1 h1'
    unfold field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0.body
    split
    · have hc : c'.val < 8 := by scalar_tac
      step*
      · rw [s_post, wide_slice_val]; exact wide_ok_mem (fun i => (self1_post1 i).1)
      · rw [s1_post, wide_slice_val]; exact wide_ok_mem hb
      · refine ⟨self1_post, by omega, fun c2 hc2 => ?_, by omega⟩
        rw [a_post, wide_cell8_set]
        by_cases e : c2.val = c'.val
        · rw [if_pos e]
          refine ⟨f_post, ?_⟩
          have : c2 = ⟨c'.val, hc⟩ := Fin.ext e
          subst this
          rw [f_post1, s_post, s1_post, wide_slice_val, wide_slice_val, wide_dotOf8]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(self1_post1 s).2, wide_f8_vals]
        · rw [if_neg e]; exact h3 c2 (by omega)
    · have : c'.val = 8 := by scalar_tac
      simp only [spec_ok]
      exact fun c2 => h3 c2 (by omega)
  · refine ⟨by simp, by simp, by simp, fun c2 h => absurd h (by simp)⟩

theorem wide_f8_mul (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithMulF8F8.mul a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a * f8Of b ⦄ := by
  unfold field.F8.Insts.CoreOpsArithMulF8F8.mul
  refine spec_bind (wide_mul_outer a b _ ha hb) fun r hr => ?_
  simp only [spec_ok]
  refine ⟨fun c => (hr c).1, wide_f8_ext fun c => ?_⟩
  rw [wide_f8_vals, (hr c).2, Extension.vals_mul]; rfl
end Refine.Helped
