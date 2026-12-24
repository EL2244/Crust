import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck.Deal
variable {L F : Type} [Field L] [Algebra Fq L] [Field F] [Fintype F] [DecidableEq F] [Algebra F (V L)]

theorem sum_blocks {M : Type} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ∀ k, ∑ t ∈ Finset.range (k * N), g t = ∑ j ∈ Finset.range k, ∑ c : Fin N, g (j * N + c)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_blocks N g k, Finset.sum_range_succ, Finset.sum_range fun c => g (k * N + c)]

def colsOn (u0 : ℕ) (ϑ : Fin 28 → F) : ℕ → V L →ₗ[Fq] V L :=
  colWeight (fun b => if h : b < 28 then algebraMap F (V L) (ϑ ⟨b, h⟩) else 0) u0

theorem bitProd_on (ϑ : Fin 28 → F) (t : ℕ) :
    Whole.bitProd 28 (fun b => if h : b < 28 then algebraMap F (V L) (ϑ ⟨b, h⟩) else 0) t = wt ϑ t :=
  bitProd_eq (fun b => dif_pos b.2) t

theorem colWeight_eq {θ : ℕ → V L} {ϑ : Fin 28 → F} (h : ∀ b : Fin 28, θ b = algebraMap F (V L) (ϑ b)) (u0 : ℕ) :
    colWeight θ u0 = colsOn u0 ϑ := by
  funext u
  simp only [colsOn, colWeight, bitProd_eq h, bitProd_on]

theorem weighs_blocks {N : ℕ} (hN : 0 < N) (π : Fin N → V L →ₐ[Fq] V L) (hπ : Apart π) {u0 k : ℕ}
    (hlen : u0 + k * N ≤ 2 ^ 28) :
    Weighs (fun (ϑ : Fin 28 → F) u => if u < u0 then LinearMap.mulLeft Fq (wt ϑ u : V L) else ∑ c : Fin N,
      .mulLeft Fq (wt ϑ (u0 + (u - u0) * N + c) : V L) ∘ₗ (π c).toLinearMap) (u0 + k) := by
  have hd : ∀ j (c : Fin N), (j * N + c) / N = j ∧ (j * N + c) % N = c := fun j c =>
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt c.2, Nat.zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]⟩
  refine ⟨u0 + k * N, fun t d => if t < u0 then d t else
    π ⟨(t - u0) % N, Nat.mod_lt _ hN⟩ (d (u0 + (t - u0) / N)), hlen, fun ϑ d => ?_, fun d h u hu => ?_⟩
  · rw [Finset.sum_range_add, Finset.sum_range_add, sum_blocks]
    congr 1
    · exact Finset.sum_congr rfl fun u hu => by simp [Finset.mem_range.1 hu]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [if_neg (by omega), LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Nat.add_sub_cancel_left, if_neg (Nat.not_lt.2 (Nat.le_add_right u0 _)), (hd j c).1, (hd j c).2,
        Nat.add_assoc]
      rfl
  · by_cases h0 : u < u0
    · simpa [h0] using h u (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h0)
      refine hπ _ fun c => ?_
      have hj : (j + 1) * N ≤ k * N := Nat.mul_le_mul_right _ (by omega)
      have e := h (u0 + (j * N + c)) (by have := c.2; rw [Nat.succ_mul] at hj; omega)
      simpa only [Nat.add_sub_cancel_left, if_neg (Nat.not_lt.2 (Nat.le_add_right u0 _)), (hd j c).1, (hd j c).2] using e

theorem weighs_colsOn {u0 k : ℕ} (hlen : u0 + k * 3584 ≤ 2 ^ 28) : Weighs (colsOn (L := L) (F := F) u0) (u0 + k) := by
  have e : colsOn (L := L) (F := F) u0 = fun ϑ u => if u < u0 then LinearMap.mulLeft Fq (wt ϑ u : V L) else
      ∑ c : Fin 3584, .mulLeft Fq (wt ϑ (u0 + (u - u0) * 3584 + c) : V L) ∘ₗ (inAll Fq L c).toLinearMap := by
    funext ϑ u
    simp only [colsOn, colWeight, bitProd_on]
  rw [e]
  exact weighs_blocks (by norm_num) _ (vectors_apart L) hlen

theorem cols_count {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] (c : Ctx K A P) (s : Sid P A) (prev : List Shape) :
    (c.cols s prev).length = 1 + (c.circ.rows s prev + c.nmask s prev + s.f) / (s.f + 1) +
      ((if prev = [] then 2 * s.chunks else 0) + s.f) / (s.f + 1) := by
  have e : (1 + s.f) / (s.f + 1) = 1 := by rw [Nat.add_comm]; exact Nat.div_self (Nat.succ_pos _)
  simp only [Ctx.cols, Ctx.parts, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, Nat.zero_add, e, Nat.add_zero, Nat.add_assoc]
  split_ifs <;> simp [two_mul, Nat.add_assoc]
end Gyre.Async.Base.Luck
