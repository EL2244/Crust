import Moulin.Proof.Majority.Alg.Field
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Witness.Controls.Spec
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem single_fst (a k : ℕ) (d : Fp) : ((Pi.single a ((d, 0) : Twin) : Vals) k).1 = if k = a then d else 0 := by
  rcases eq_or_ne k a with rfl | h <;> simp [*]
theorem single_snd (a k : ℕ) (d : Fp) : ((Pi.single a ((d, 0) : Twin) : Vals) k).2 = 0 := by
  rcases eq_or_ne k a with rfl | h <;> simp [*]
theorem skip_swap (n : ℕ × ℕ) (d : Fp) (v : Vals) (h : 0 < n.1) :
    skip n (swap n d v) = skip n v - (Pi.single 0 ((d, 0) : Twin) : Vals) := by
  funext i
  have h1 : n.1 + i ≠ 0 := by omega
  refine Prod.ext ?_ ?_
  · simp only [skip, swap, Pi.sub_apply, Pi.add_apply, Prod.fst_sub, Prod.fst_add, single_fst, if_neg h1,
      Nat.add_eq_left, add_zero]
  · simp only [skip, swap, Pi.sub_apply, Pi.add_apply, Prod.snd_sub, Prod.snd_add, single_snd, add_zero, sub_zero]
theorem wide_single (d : Fp) : wide (Pi.single 0 ((d, 0) : Twin) : Vals) = (algebraMap Fp Kp d, 0) := by
  refine Prod.ext ?_ ?_
  · show ofCoords (fun c : Fin 8 => ((Pi.single 0 ((d, 0) : Twin) : Vals) c).1) = algebraMap Fp Kp d
    rw [elem4_eq, Finset.sum_eq_single 0 (fun c _ h => by
      simp [Pi.single_eq_of_ne (show (c : ℕ) ≠ 0 from fun e => h (Fin.ext e))]) (by simp), Algebra.algebraMap_eq_smul_one]
    simp
  · show coordsq.symm (fun c : Fin 16 => ((Pi.single 0 ((d, 0) : Twin) : Vals) c).2) = 0
    simp only [single_snd]
    exact map_zero coordsq.symm
theorem sum_swap_fst (n : ℕ × ℕ) (d : Fp) (v : Vals) (h : 0 < n.1) (e : ℕ) (x : Kp) :
    ∑ k ∈ range n.1, (swap n d v k).1 • x ^ (k + e) = ∑ k ∈ range n.1, (v k).1 • x ^ (k + e) + d • x ^ e := by
  have step : ∀ k ∈ range n.1, (swap n d v k).1 • x ^ (k + e) =
      (v k).1 • x ^ (k + e) + (if k = 0 then d • x ^ e else 0) := by
    intro k hk
    have hk' : k ≠ n.1 := (mem_range.1 hk).ne
    simp only [swap, Pi.sub_apply, Pi.add_apply, Prod.fst_sub, Prod.fst_add, single_fst, if_neg hk', sub_zero]
    split_ifs with h0
    · subst h0; rw [add_smul, zero_add]
    · rw [add_zero, add_zero]
  rw [sum_congr rfl step, sum_add_distrib, sum_ite_eq' (range n.1) 0, if_pos (mem_range.2 h)]
theorem sum_swap_snd (n : ℕ × ℕ) (d : Fp) (v : Vals) (e : ℕ) (x : Kq) :
    ∑ k ∈ range n.2, (swap n d v k).2 • x ^ (k + e) = ∑ k ∈ range n.2, (v k).2 • x ^ (k + e) := by
  refine sum_congr rfl fun k _ => ?_
  simp only [swap, Pi.sub_apply, Pi.add_apply, Prod.snd_sub, Prod.snd_add, single_snd, add_zero, sub_zero]
theorem fitSumF_swap (zero : Bool) (n : ℕ × ℕ) (d : Fp) (v : Vals) (r : Kp × Kq) (h : 0 < n.1) :
    fitSumF zero n r (swap n d v) = narrow (wide (skip n v) + (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + if zero then 0 else 1),
      ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + if zero then 0 else 1)) + (d • r.1 ^ (if zero then 0 else 1) - algebraMap Fp Kp d, 0)) := by
  unfold fitSumF
  rw [skip_swap n d v h, wide_sub, wide_single, sum_swap_fst n d v h, sum_swap_snd]
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> abel

theorem fromZero : FromZero := by
  refine ⟨rfl, fun n d v h => ⟨fun r => ?_, fun hd r e => ?_⟩⟩
  · rw [fitSumF_swap true n d v r h]
    unfold fitSumF
    congr 1
    simp only [if_true, pow_zero, ← Algebra.algebraMap_eq_smul_one, sub_self]
    exact (add_zero _).trans rfl
  · have e' : fitSumF false n r (swap n d v) = fitSumF false n r v := e
    rw [fitSumF_swap false n d v r h] at e'
    have e'' := narrow_injective e'
    have z := congrArg Prod.fst (add_eq_left.1 e'')
    simp only [Bool.false_eq_true, if_false, pow_one, Prod.fst_zero, sub_eq_zero, Algebra.algebraMap_eq_smul_one] at z
    exact smul_right_injective Kp hd z
end MoulinHelped.Ablation
