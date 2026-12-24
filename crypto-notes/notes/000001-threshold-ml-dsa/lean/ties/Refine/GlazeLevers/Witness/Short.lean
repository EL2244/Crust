import Refine.GlazeLevers.Witness.Matrix
/-! # An idle matrix passes K2, and a long one fails -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Finset GlazeLasting.Matrix

theorem fold_diag (m : ℕ) (D : ℤ) (hD : 2 ^ 45 < D) (A : Square) (hA : ∀ i j, A i j = if i = j then D else 0) : ∀ j ≤ m,
    (List.range j).foldlM (column m A) 0 = some fun i k => if i = k ∧ k < j then ((D - 2 ^ 45).toNat.sqrt : ℤ) else 0 := by
  intro j hj
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    have s1 : ∑ k ∈ range j, (if j = k ∧ k < j then ((D - 2 ^ 45).toNat.sqrt : ℤ) else 0) ^ 2 = 0 :=
      sum_eq_zero fun k hk => by rw [if_neg (by omega)]; simp
    have s2 (i) : ∑ k ∈ range j, (if i = k ∧ k < j then ((D - 2 ^ 45).toNat.sqrt : ℤ) else 0) * (if j = k ∧ k < j then ((D - 2 ^ 45).toNat.sqrt : ℤ) else 0) = 0 :=
      sum_eq_zero fun k hk => by rw [if_neg (show ¬ (j = k ∧ k < j) by omega)]; simp
    simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, column, s1, s2, hA, if_true, sub_zero]
    rw [if_pos ⟨by omega, fun i hi => by rw [if_neg (by have := mem_Ioo.1 hi; omega)]; simp⟩]
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq]
    funext i k
    by_cases a : i = k <;> by_cases b : k = j <;> by_cases c : i = j <;> simp_all <;> omega
/-- An idle matrix (all entries zero, any number of columns) passes K2 in each class. -/
theorem short_idle (c) (n : ℕ) : Short (sizes c) (.replicate (sizes c).rows (.replicate n 0)) := by
  have z (i j : ℕ) : GlazeLasting.Matrix.inner (List.replicate (sizes c).rows (List.replicate n (0 : ℤ)))[i]! (List.replicate (sizes c).rows (List.replicate n (0 : ℤ)))[j]! = 0 := by
    refine sum_eq_zero fun k hk => ?_
    by_cases h : i < (sizes c).rows
    · rw [getElem!_pos _ i (by simpa using h), List.getElem_replicate] at hk ⊢
      rw [getElem!_pos (List.replicate n (0 : ℤ)) k (mem_range.1 hk), List.getElem_replicate, zero_mul]
    · rw [getElem!_neg (List.replicate (sizes c).rows (List.replicate n (0 : ℤ))) i (by simpa using h)] at hk; exact absurd (mem_range.1 hk) (Nat.not_lt_zero _)
  have hD : (2 : ℤ) ^ 45 < 2 ^ 40 * (2 ^ 14 * ((sizes c).f : ℤ) * (sizes c).cap) := by cases c <;> simp [sizes, kind]
  have hA : ∀ i j, scaled (sizes c) (.replicate (sizes c).rows (.replicate n 0)) i j = if i = j then 2 ^ 40 * (2 ^ 14 * ((sizes c).f : ℤ) * (sizes c).cap) else 0 := fun i j => by
    unfold scaled; rw [z]; split <;> simp
  refine ⟨_, fold_diag _ _ hD _ hA _ le_rfl, fun i hi => ?_⟩
  generalize (2 : ℤ) ^ 40 * (2 ^ 14 * ((sizes c).f : ℤ) * (sizes c).cap) = D at *
  have sq : (((D - 2 ^ 45).toNat.sqrt : ℕ) : ℤ) * ((D - 2 ^ 45).toNat.sqrt : ℕ) ≤ D := by
    have := Nat.sqrt_le (D - 2 ^ 45).toNat
    have : (((D - 2 ^ 45).toNat : ℕ) : ℤ) = D - 2 ^ 45 := Int.toNat_of_nonneg (by omega)
    nlinarith [(Nat.cast_le (α := ℤ)).2 (Nat.sqrt_le (D - 2 ^ 45).toNat)]
  dsimp only
  rw [sum_eq_zero fun j hj => ?_]
  · rw [hA, if_pos rfl, sum_eq_single i (fun k _ hk => by rw [if_neg (by omega)]; simp) (by simp [hi]), if_pos ⟨rfl, hi⟩]; omega
  · have := ne_of_mem_erase hj
    rw [hA, if_neg this.symm, sum_eq_zero fun k _ => ?_]; · simp
    by_cases a : i = k <;> by_cases b : j = k <;> simp_all
theorem copy_at {α} [Inhabited α] (n : ℕ) (a : α) {i} (h : i < n) : (List.replicate n a)[i]! = a := by
  rw [getElem!_pos (List.replicate n a) i (by simpa using h), List.getElem_replicate]
/-- K2 refuses a matrix of 256 or more columns with all entries 733 in class A. -/
theorem long_fails (n : ℕ) (hn : 256 ≤ n) : ¬ Short (sizes .A) (.replicate (sizes .A).rows (.replicate n 733)) := by
  rintro ⟨L, -, h⟩
  have := bounds (sizes .A) _ n L (fun i hi => by rw [copy_at _ _ hi, List.length_replicate]) h fun r => if r = 0 then 1 else 0
  have e : 0 < (sizes .A).rows ∧ (sizes .A).f = 27 ∧ (sizes .A).cap = 4096 := ⟨by decide, rfl, rfl⟩
  generalize (sizes .A).rows = m at *
  have one : ∑ r ∈ range m, (if r = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
    rw [sum_eq_single 0 (fun b _ hb => by rw [if_neg hb]; ring) (fun q => absurd (mem_range.2 e.1) q)]; simp
  rw [e.2.1, e.2.2, one, sum_congr rfl (g := fun _ => (733 : ℝ) ^ 2) fun c hc => ?_, sum_const, card_range, nsmul_eq_mul] at this
  · have b : (256 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; nlinarith
  · rw [sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, mul_zero]) (fun q => absurd (mem_range.2 e.1) q), copy_at _ _ e.1, copy_at _ _ (mem_range.1 hc)]; simp
/-- **K2 is idle in neither direction.** -/
theorem tested : (∀ c n, Short (sizes c) (.replicate (sizes c).rows (.replicate n 0))) ∧ ∀ n, 256 ≤ n → ¬ Short (sizes .A) (.replicate (sizes .A).rows (.replicate n 733)) :=
  ⟨short_idle, long_fails⟩
end Refine.GlazeLevers.Matrix
