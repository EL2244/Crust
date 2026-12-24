import Refine.GlazeLasting.Proof.Store
import Refine.GlazeLasting.Proof.Matrix
/-! # The premises on stores and matrices can be met -/
noncomputable section
namespace Refine.GlazeLasting
open Rust

/-- Each member of the right sizes has a store of its own, so Load takes some bytes. -/
theorem Store.some_store (μ : Member) (h : μ.Sized) (k : μ.key.length = 64) : ∃ σ : Store, σ.Of μ := by
  obtain ⟨a, b, c, d, e⟩ := h
  let z : Common.Bytes := .replicate 64 0
  refine ⟨⟨μ.key, z, z, μ.pairs[μ.party]!, μ.party, μ.T, μ.pairs.length, .replicate 143360 0,
    (List.range (μ.pairs.length - 1)).map fun i => ⟨Trees.names z μ.party (Store.partner μ.party i) 0, 11, .replicate 992 0, .replicate 683 0⟩,
    (List.range (μ.pairs.length - 1)).map fun i => ⟨Trees.names z (Store.partner μ.party i) μ.party 0, 11, .replicate 31 0, .replicate 10912 0, .replicate 683 0⟩⟩,
    ⟨⟨a, b, c, d, e⟩, List.length_replicate, ⟨(List.length_map _).trans List.length_range, (List.length_map _).trans List.length_range⟩, fun p m => ?_, fun p m => ?_⟩, ⟨k, List.length_replicate, List.length_replicate⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i p m => ?_, fun i p m => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, List.length_replicate⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, List.length_replicate⟩
  all_goals
    rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at m
    obtain ⟨j, hj, rfl⟩ := m
    obtain rfl : i = j := by have := List.getElem?_eq_some_iff.1 hj; obtain ⟨_, e⟩ := this; simpa using e
  · exact ⟨rfl, List.length_replicate⟩
  · exact ⟨rfl, List.length_replicate, List.length_replicate, fun x m => by rw [List.eq_of_mem_replicate m]; norm_num⟩
/-- K2 passes on the matrix with no column. -/
theorem Matrix.some_short : Matrix.Short (.replicate 48 []) := by
  have g i j : Matrix.shifted (.replicate 48 []) i j = if i = j then 6 * 2 ^ 68 else 0 := by
    have : (List.replicate 48 ([] : List ℤ))[i]!.length = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [Matrix.shifted, Matrix.inner, this]; split <;> norm_num
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = Nat.cast (6 * 2 ^ 68 - 2 ^ 42 : ℤ).toNat.sqrt := ⟨_, rfl⟩
  have r2 : r * r ≤ 6 * 2 ^ 68 := by 
    have := Int.ofNat_le.2 (Nat.sqrt_le (6 * 2 ^ 68 - 2 ^ 42 : ℤ).toNat)
    rw [Nat.cast_mul, ← hr, Int.toNat_of_nonneg (by norm_num)] at this; omega
  have fold k (hk : k ≤ 48) : (List.range k).foldlM (Matrix.column (Matrix.shifted (.replicate 48 []))) 0 = some fun i j => if i = j ∧ j < k then r else 0 := by
    induction k with
    | zero => exact congrArg some (by funext i j; simp)
    | succ k ih =>
      have z i : ∑ j ∈ Finset.range k, (if i = j ∧ j < k then r else 0) * (if k = j ∧ j < k then r else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [if_neg (c := k = j ∧ j < k) (by omega), mul_zero]
      have z' : ∑ j ∈ Finset.range k, (if k = j ∧ j < k then r else 0) ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]; rfl
      rw [List.range_succ, List.foldlM_append, ih (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Matrix.column, z, z', g, if_true, sub_zero, ← hr]
      rw [if_pos ⟨by norm_num, fun i m => by rw [if_neg (Finset.mem_Ioo.1 m).1.ne']; simp⟩]
      refine congrArg some (funext fun i => funext fun j => ?_)
      split_ifs <;> first | rfl | omega | simp
  refine ⟨_, fold 48 le_rfl, fun i hi => ?_⟩
  have p j : ∑ k ∈ Finset.range 48, (if i = k ∧ k < 48 then r else 0) * (if j = k ∧ k < 48 then r else 0) = if i = j then r * r else 0 := by
    rw [Finset.sum_eq_single i (fun k _ n => by rw [if_neg (by omega), zero_mul]) (fun n => (n (Finset.mem_range.2 hi)).elim), if_pos ⟨rfl, hi⟩]
    split_ifs <;> first | rfl | omega | simp
  simp only [g, p, if_true]
  rw [Finset.sum_eq_zero fun j m => by rw [if_neg (Finset.ne_of_mem_erase m).symm, if_neg (Finset.ne_of_mem_erase m).symm]; simp]
  omega
end Refine.GlazeLasting
