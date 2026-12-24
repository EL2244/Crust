import Refine.MoulinCore.Proof.Field.F4Base
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
open Refine.Moulin.Small (F4 vals4 elem4)

theorem f4_array_eq (a b : field.F4) :
    core.array.equality.PartialEqArray.eq field.Fp.Insts.CoreCmpPartialEqFp a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec field.Fp.Insts.CoreCmpPartialEqFp
    a.to_slice b.to_slice fun x y => by simp [core.cmp.PartialEq.ne.default, field.Fp.Insts.CoreCmpPartialEqFp.eq])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]

theorem f4_eq_spec' (a b : field.F4) :
    field.F4.Insts.CoreCmpPartialEqF4.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold field.F4.Insts.CoreCmpPartialEqF4.eq
  rw [f4_array_eq]; simp

theorem f4_ne_spec' (a b : field.F4) :
    field.F4.Insts.CoreCmpPartialEqF4.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  simp [field.F4.Insts.CoreCmpPartialEqF4, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    field.F4.Insts.CoreCmpPartialEqF4.eq, f4_array_eq]

theorem cell44_set (m : Array (Array U64 4#usize) 4#usize) (c s : Usize) (f : U64) (hc : c.val < 4)
    (c2 s2 : Fin 4) :
    cell44 (m.set c (((m.val)[c.val]'(by simp [m.property]; omega)).set s f)) c2 s2 =
      if c2.val = c.val ∧ s2.val = s.val then f else cell44 m c2 s2 := by
  unfold cell44 cell4
  simp only [Array.set, List.get_eq_getElem, List.getElem_set]
  by_cases h1 : c2.val = c.val <;> by_cases h2 : s2.val = s.val
  · simp [h1, h2, List.getElem_set]
  · simp only [h1, h2, and_false, if_false, List.getElem_set, if_true, true_and]
    simp [h1, List.getElem_set]
    intro h; exact absurd h.symm h2
  all_goals
    have h1' : ¬ c.val = c2.val := fun h => h1 h.symm
    simp [h1, h1', List.getElem_set]

theorem f4_seven : FpOk 7#u64 ∧ fpOf 7#u64 = 7 := by
  unfold FpOk fpOf; simp [Moulin.P]

theorem fin4_sub (c s : Fin 4) : (c - s).val = if s.val ≤ c.val then c.val - s.val else c.val + 4 - s.val := by
  rw [Fin.sub_def]; simp only [Fin.val_mk]; split_ifs <;> omega

theorem f4_cell_idx (a : field.F4) (i : Fin 4) (k : ℕ) (hk : k < a.val.length) (h : i.val = k) :
    cell4 a i = a.val[k] := by
  unfold cell4; simp only [List.get_eq_getElem]; congr

theorem f4_matrix_inner (a : field.F4) (m : Array (Array U64 4#usize) 4#usize) (c : Usize) (ha : F4Ok a)
    (hc : c.val < 4) :
    field.F4.matrix_loop0_loop0 a m c 0#usize ⦃ r => r.1 = a ∧ (∀ c2 s2, c2.val ≠ c.val → cell44 r.2 c2 s2 = cell44 m c2 s2) ∧
      ∀ s2, FpOk (cell44 r.2 ⟨c.val, hc⟩ s2) ∧ fpOf (cell44 r.2 ⟨c.val, hc⟩ s2) = matrixOf (vals4 (f4Of a)) ⟨c.val, hc⟩ s2 ⦄ := by
  unfold field.F4.matrix_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : field.F4 × Array (Array U64 4#usize) 4#usize × Usize => 4 - p.2.2.val)
    (inv := fun p => p.1 = a ∧ p.2.2.val ≤ 4 ∧ (∀ c2 s2, c2.val ≠ c.val → cell44 p.2.1 c2 s2 = cell44 m c2 s2) ∧
      ∀ s2 : Fin 4, s2.val < p.2.2.val → FpOk (cell44 p.2.1 ⟨c.val, hc⟩ s2) ∧
        fpOf (cell44 p.2.1 ⟨c.val, hc⟩ s2) = matrixOf (vals4 (f4Of a)) ⟨c.val, hc⟩ s2)
  · rintro ⟨a', m', s'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    subst h1
    unfold field.F4.matrix_loop0_loop0.body
    split
    · have hs' : s'.val < 4 := by scalar_tac
      have hf : ∀ f : U64, FpOk f → fpOf f = matrixOf (vals4 (f4Of a')) ⟨c.val, hc⟩ ⟨s'.val, hs'⟩ →
          ∀ s1 : Usize, s1.val = s'.val + 1 →
          s1.val ≤ 4 ∧ (∀ c2 s2 : Fin 4, c2.val ≠ c.val →
            cell44 (m'.set c (((m'.val)[c.val]'(by simp [m'.property]; omega)).set s' f)) c2 s2 = cell44 m c2 s2) ∧
          (∀ s2 : Fin 4, s2.val < s1.val →
            FpOk (cell44 (m'.set c (((m'.val)[c.val]'(by simp [m'.property]; omega)).set s' f)) ⟨c.val, hc⟩ s2) ∧
            fpOf (cell44 (m'.set c (((m'.val)[c.val]'(by simp [m'.property]; omega)).set s' f)) ⟨c.val, hc⟩ s2) =
              matrixOf (vals4 (f4Of a')) ⟨c.val, hc⟩ s2) ∧ 4 - s1.val < 4 - s'.val := by
        intro f hf hv s1 hs1
        refine ⟨by omega, fun c2 s2 hc2 => ?_, fun s2 hs2 => ?_, by omega⟩
        · rw [cell44_set _ _ _ _ hc]; simp [hc2, h3 c2 s2 hc2]
        · rw [cell44_set _ _ _ _ hc]
          by_cases e : s2.val = s'.val
          · have : s2 = ⟨s'.val, hs'⟩ := Fin.ext e
            subst this; simp [hf, hv]
          · simp only [e, and_false, if_false]; exact h4 s2 (by omega)
      split
      · step*
        subst_vars
        have hx : x.val < 4 := by omega
        refine hf _ (f4_ok_idx ha _ hx) ?_ _ s1_post
        have e : (⟨c.val, hc⟩ - ⟨s'.val, hs'⟩ : Fin 4) = ⟨x.val, hx⟩ := Fin.ext (by rw [fin4_sub]; simp only; split_ifs <;> omega)
        unfold matrixOf
        rw [e, f4_vals, if_pos (by simp only [Fin.le_def]; omega), one_mul]
        rfl
      · have hlt : c.val < s'.val := by scalar_tac
        step*
        all_goals first | exact f4_seven.1 | (subst_vars; exact f4_ok_idx ha _ (by omega)) | skip
        rw [x_post] at f_post1
        subst_vars
        refine hf f f_post ?_ s1 s1_post
        rw [f_post1, f4_seven.2]
        unfold matrixOf
        rw [if_neg (by simp only [Fin.le_def]; omega), f4_vals]
        congr 2
        exact (f4_cell_idx a' _ _ _ (by rw [fin4_sub]; simp only; split_ifs <;> omega)).symm
    · have : s'.val = 4 := by scalar_tac
      simp only [spec_ok]
      exact ⟨trivial, h3, fun s2 => h4 s2 (by omega)⟩
  · refine ⟨by simp, by simp, fun _ _ _ => rfl, fun s2 h => absurd h (by simp)⟩

attribute [local step] f4_matrix_inner

theorem f4_matrix_outer (a : field.F4) (m : Array (Array U64 4#usize) 4#usize) (ha : F4Ok a) :
    field.F4.matrix_loop0 a m 0#usize ⦃ r => ∀ c2 s2, FpOk (cell44 r c2 s2) ∧
      fpOf (cell44 r c2 s2) = matrixOf (vals4 (f4Of a)) c2 s2 ⦄ := by
  unfold field.F4.matrix_loop0
  apply loop.spec_decr_nat (measure := fun p : field.F4 × Array (Array U64 4#usize) 4#usize × Usize => 4 - p.2.2.val)
    (inv := fun p => p.1 = a ∧ p.2.2.val ≤ 4 ∧ ∀ c2 : Fin 4, c2.val < p.2.2.val → ∀ s2, FpOk (cell44 p.2.1 c2 s2) ∧
      fpOf (cell44 p.2.1 c2 s2) = matrixOf (vals4 (f4Of a)) c2 s2)
  · rintro ⟨a', m', c'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    subst h1
    unfold field.F4.matrix_loop0.body
    split
    · have hc : c'.val < 4 := by scalar_tac
      step*
      refine ⟨by simp_all, by omega, fun c2 hc2 s2 => ?_, by omega⟩
      by_cases e : c2.val = c'.val
      · have : c2 = ⟨c'.val, hc⟩ := Fin.ext e
        subst this; exact self1_post2 s2
      · rw [self1_post1 c2 s2 e]; exact h3 c2 (by omega) s2
    · have : c'.val = 4 := by scalar_tac
      simp only [spec_ok]
      exact fun c2 s2 => h3 c2 (by omega) s2
  · refine ⟨by simp, by simp, fun c2 h => absurd h (by simp)⟩

@[step] theorem f4_matrix_spec' (a : field.F4) (ha : F4Ok a) :
    field.F4.matrix a ⦃ m => ∀ c s, FpOk (cell44 m c s) ∧ fpOf (cell44 m c s) = matrixOf (vals4 (f4Of a)) c s ⦄ := by
  unfold field.F4.matrix
  exact f4_matrix_outer a _ ha
end Refine.Moulin
