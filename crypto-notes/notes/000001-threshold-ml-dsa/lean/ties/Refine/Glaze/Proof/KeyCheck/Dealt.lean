import Refine.Glaze.Proof.KeyCheck.Tests
/-! # The half of kappa, and the zero rest -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (read_spec)
open _root_.Glaze _root_.Glaze.Proof

theorem or_zero (a b : I64) : a ||| b = 0#i64 ↔ a = 0#i64 ∧ b = 0#i64 := by
  simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_or]
  exact BitVec.or_eq_zero_iff
theorem adjoint_get (h : List ℤ) (t : ℕ) (ht : t < 256) :
    (selfAdjoint h)[t] = if t < 128 then h[t]! else if t = 128 then 0 else -h[256 - t]! := by
  rw [selfAdjoint, Vector.getElem_ofFn]
theorem k1_half (h : List ℤ) : K1 (selfAdjoint h) ↔ |h[0]!| ≤ 29524 ∧ ∀ t < 128, t ≠ 0 → |h[t]!| ≤ 364 := by
  unfold K1
  rw [adjoint_get h 0 (by omega), if_pos (by omega)]
  refine and_congr_right fun _ => ⟨fun k t ht t0 => ?_, fun k t t0 => ?_⟩
  · have := k ⟨t, by omega⟩ fun c => t0 (congrArg Fin.val c)
    rwa [Fin.getElem_fin, adjoint_get, if_pos ht] at this
  · rw [Fin.getElem_fin, adjoint_get]
    have t1 : t.val ≠ 0 := fun c => t0 (Fin.ext c)
    have t2 := t.isLt
    split_ifs with c1 c2
    · exact k _ c1 t1
    · simp
    · rw [abs_neg]; exact k _ (by omega) (by omega)

theorem blank_spec (x : Slice Ints) : key.blank x ⦃ b => b = true ↔ ¬ ∃ a ∈ x.val.map ip, a ≠ 0 ⦄ := by
  have hN := N_val
  have outer : key.blank_loop0 ⟨0#usize, x.len⟩ x 0#i64 ⦃ r => r = 0#i64 ↔ ∀ j < x.val.length, ∀ i < 256, (x.val[j]!).val[i]! = 0#i64 ⦄ := by
    unfold key.blank_loop0
    refine index_loop _ (fun k (r : I64) => r = 0#i64 ↔ ∀ j < k, ∀ i < 256, (x.val[j]!).val[i]! = 0#i64) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro j it it' r hj e a
      have hj : j.val < x.val.length := by simpa using hj
      simp only [key.blank_loop0.body, e, bind_tc_ok]
      have inner : key.blank_loop0_loop0 ⟨0#usize, ring.N⟩ x r j ⦃ z => z = 0#i64 ↔ r = 0#i64 ∧
          ∀ i < 256, (x.val[j.val]!).val[i]! = 0#i64 ⦄ := by
        unfold key.blank_loop0_loop0
        refine index_loop _ (fun k (z : I64) => z = 0#i64 ↔ r = 0#i64 ∧ ∀ i < k, (x.val[j.val]!).val[i]! = 0#i64)
          _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro i it it' z hi e b
          have hi : i.val < 256 := hN ▸ hi
          simp only [key.blank_loop0_loop0.body, e, bind_tc_ok, lift]
          step with (show x.index_usize j ⦃ p => p = x.val[j.val]! ⦄ by step as ⟨p, ep⟩; rw [ep, getElem!_pos]) as ⟨p, ep⟩
          step with read_spec p i hi as ⟨u, eu⟩
          refine ⟨_, rfl, ?_⟩
          rw [or_zero, b, Nat.forall_lt_succ_right, and_assoc, ← ep, ← eu]
        · intro it it' z e b
          simp only [key.blank_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, by rwa [hN] at b⟩
      step with inner as ⟨z, b⟩
      exact ⟨_, rfl, by rw [b, a]; exact Nat.forall_lt_succ_right.symm⟩
    · intro it it' r e a
      simp only [key.blank_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
  unfold key.blank
  step with outer as ⟨r, hr⟩
  rw [decide_eq_true_iff, hr]
  refine ⟨fun g ⟨a, ha, n⟩ => n ?_, fun g j hj i hi => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    refine Vector.ext fun i hi => ?_
    have := g j hj i hi
    rw [getElem!_pos x.val j hj] at this
    rw [ip_get, this, Vector.getElem_zero]; rfl
  · have e : ip x.val[j] = 0 := by
      by_contra n
      exact g ⟨_, List.mem_map_of_mem (List.getElem_mem hj), n⟩
    have := congrArg (fun v : R => v[i]) e
    simp only [ip_get, Vector.getElem_zero] at this
    rw [getElem!_pos x.val j hj]
    exact IScalar.eq_of_val_eq this

end Refine.Glaze.KeyCheck
