import Refine.RimeEarned.Proof.Rows
import Refine.RimeEarned.Proof.Pieces.Base
/-! # The calls on a row -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {x : params.Row} {ρ : Row}

theorem odd_spec (h : IsRow x ρ) : params.Row.odd x ⦃ r => r.val = ρ.odd ⦄ := RimeEarned.odd_spec h.first
theorem den_spec (h : IsRow x ρ) : params.Row.den x ⦃ r => r.val = ρ.den ⦄ := RimeEarned.den_spec h.first
theorem row_digest_spec {φ : Fns} (C : Laws φ) (h : IsRow x ρ) : params.Row.digest x ⦃ r => bytes r.val = ρ.digest φ ⦄ := digest_spec C h.first
theorem weight_spec (h : IsRow x ρ) (k inside : Usize) (hi : 1 ≤ inside.val ∧ inside.val ≤ min k.val ρ.T) :
    params.Row.weight x k inside ⦃ r => r.val = ρ.w k.val inside.val ⦄ := by
  obtain ⟨nd, -, hw⟩ := h.counted.sizes
  have hg := h.counted.g
  have hs := h.forall₂
  have l := hs.length_eq
  unfold params.Row.weight params.Row.weight_loop
  refine index_loop _ (fun j (r : I64) => r.val = (((ρ.sizes.take j).find? (·.k = k.val)).elim 0 (·.w[inside.val - 1]!) : ℕ)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi' e hr
    have hx : i.val < x.sizes.val.length := by simpa using hi'
    have hy : i.val < ρ.sizes.length := l ▸ hx
    obtain ⟨ek, -, ew⟩ := hs.get hx hy
    simp only [List.get_eq_getElem] at ek ew
    unfold params.Row.weight_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem hy, Option.toList_some, List.find?_append]
    step as ⟨s, es⟩
    split_ifs with c
    · have c : ρ.sizes[i.val].k = k.val := by rw [← ek, ← es, c]
      have lw := (hw _ (List.getElem_mem hy)).1
      have lx : x.sizes.val[i.val].w.val.length = k.val := by rw [← ints_length, ew, List.length_map, lw, c]
      step as ⟨s1, es1⟩
      step as ⟨j, hj⟩
      refine spec_bind (vec_index s1.w j (by rw [es1, lx]; omega)) fun y hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have none : (ρ.sizes.take i.val).find? (·.k = k.val) = none := List.find?_eq_none.2 fun z hz q => by
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hz
        rw [List.length_take] at ha
        have := (List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨a, by simp; omega⟩) (a₂ := ⟨i.val, by simp; omega⟩)
          (by simpa [c] using q)
        simp at this; omega
      have g := congrArg (·[j.val]?) ew
      have jl : j.val < x.sizes.val[i.val].w.val.length := by omega
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem jl, List.getElem?_eq_getElem (show j.val < ρ.sizes[i.val].w.length by omega),
        Option.map_some, Option.some.injEq] at g
      rw [none, hy', es1, getElem!_pos x.sizes.val[i.val].w.val _ jl, g, ← hj]
      simp [c, List.getElem?_eq_getElem (show j.val < ρ.sizes[i.val].w.length by omega)]
    · have c : ρ.sizes[i.val].k ≠ k.val := fun q => c (UScalar.eq_of_val_eq (by rw [es, ek, q]))
      exact (spec_ok _).2 ⟨_, rfl, by rw [hr]; simp [c]⟩
  · intro it it' r e hr
    unfold params.Row.weight_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, List.take_of_length_le (by simp [l])]; rfl⟩
end Refine.RimeEarned.Pieces
