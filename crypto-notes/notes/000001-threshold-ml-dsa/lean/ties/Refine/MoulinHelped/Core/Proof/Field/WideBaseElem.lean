import Refine.MoulinHelped.Core.Proof.Field.F4At
import Refine.MoulinHelped.Core.Proof.Field.WideBase
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
open Refine.Helped.Small (F4 vals4 elem4)

theorem wide_f8_array_eq (a b : field.F8) :
    core.array.equality.PartialEqArray.eq field.Fq.Insts.CoreCmpPartialEqFq a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec field.Fq.Insts.CoreCmpPartialEqFq
    a.to_slice b.to_slice fun x y => by simp [core.cmp.PartialEq.ne.default, field.Fq.Insts.CoreCmpPartialEqFq.eq])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]

theorem wide_f8_eq (a b : field.F8) :
    field.F8.Insts.CoreCmpPartialEqF8.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold field.F8.Insts.CoreCmpPartialEqF8.eq
  rw [wide_f8_array_eq]; simp

theorem wide_f8_ONE : F8Ok field.F8.ONE ∧ f8Of field.F8.ONE = 1 := by
  have h0 : FqOk field.Fq.ZERO := by unfold FqOk field.Fq.ZERO; simp
  have z0 : fqOf field.Fq.ZERO = 0 := by unfold fqOf field.Fq.ZERO; simp
  have h1 : FqOk field.Fq.ONE := by unfold FqOk field.Fq.ONE; simp
  have o1 : fqOf field.Fq.ONE = 1 := by unfold fqOf field.Fq.ONE; simp
  have v1 : ∀ i, Small.vals8 (1 : Small.F8) i = if i = 0 then 1 else 0 := by
    intro i
    have e : (1 : Small.F8) = Small.vals8.symm (fun k : Fin 8 => if k = 0 then 1 else 0) := by
      rw [Extension.symm_eq]; simp
    rw [e, LinearEquiv.apply_symm_apply]
  refine ⟨fun i => ?_, wide_f8_ext fun i => ?_⟩
  · fin_cases i <;> simp [field.F8.ONE, *]
  · rw [wide_f8_vals, v1]
    fin_cases i <;> simp [wcell8, field.F8.ONE, *]

theorem wide_f4_inj {a b : field.F4} (ha : F4Ok a) (hb : F4Ok b) (h : f4Of a = f4Of b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_get (by simp [a.property, b.property])
  intro n h1 h2
  have hn : n < 4 := by simpa [a.property] using h1
  have e := congrArg (fun x => vals4 x ⟨n, hn⟩) h
  simp only [vals4_f4Of] at e
  exact fpOf_inj (ha ⟨n, hn⟩) (hb ⟨n, hn⟩) e

theorem wide_f8_inj {a b : field.F8} (ha : F8Ok a) (hb : F8Ok b) (h : f8Of a = f8Of b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_get (by simp [a.property, b.property])
  intro n h1 h2
  have hn : n < 8 := by simpa [a.property] using h1
  have e := congrArg (fun x => Small.vals8 x ⟨n, hn⟩) h
  simp only [vals8_f8Of] at e
  exact fqOf_inj (ha ⟨n, hn⟩) (hb ⟨n, hn⟩) e

theorem wide_f8_read (values : Slice field.Fq) (i : Usize) (h : 8 * i.val + 8 ≤ values.val.length) :
    field.F8.Insts.Moulin_coreFieldElementFq.read values i ⦃ r =>
      ∀ c : Fin 8, wcell8 r c = values.val[8 * i.val + c.val]'(by have := c.isLt; omega) ⦄ := by
  unfold field.F8.Insts.Moulin_coreFieldElementFq.read
  step*
  have hv : ∀ k (hk : k < 8), (v.val)[k]'(by rw [v_post]; simp [List.slice, i1_post, i2_post, i3_post]; omega) =
      values.val[8 * i.val + k]'(by omega) := by
    intro k hk
    simp only [v_post, List.slice, i1_post, i2_post, i3_post, List.getElem_take, List.getElem_drop]
  intro c
  fin_cases c <;> simp [wcell8, Array.make, f_post, f1_post, f2_post, f3_post, f4_post, f5_post, f6_post, f7_post, hv]
end Refine.Helped
