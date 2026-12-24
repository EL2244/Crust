-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Fit`.
import Moulin.Proof.Majority.Check.Round
import MoulinMajority.Adaptive.Static.Model.Task
import MoulinMajority.Proof.AlgVals
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof Polynomial
open Common (q Fq)
open Moulin.Engine (nth)
attribute [local irreducible] instFintypeF4 instFintypeF8

def wideHom : Vals →+ Kp × Kq := ⟨⟨wide, by simpa using wide_add 0 0⟩, wide_add⟩
theorem skip_add (n : ℕ × ℕ) (x y : Vals) : skip n (x + y) = skip n x + skip n y := rfl
theorem fitSum_add (n : ℕ × ℕ) (r : Kp × Kq) (x y : Vals) : fitSum n r (x + y) = fitSum n r x + fitSum n r y := by
  simp only [fitSum, skip_add, wide_add, ← narrow_add]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib] <;> abel
def fitSumHom (n : ℕ × ℕ) (r : Kp × Kq) : Vals →+ Vals :=
  ⟨⟨fitSum n r, by simpa using fitSum_add n r 0 0⟩, fitSum_add n r⟩
theorem fitSum_sub (n : ℕ × ℕ) (r : Kp × Kq) (x y : Vals) : fitSum n r (x - y) = fitSum n r x - fitSum n r y :=
  map_sub (fitSumHom n r) x y

theorem card_fit_roots {k K : Type} [_root_.Field k] [_root_.Field K] [Fintype K] [Algebra k K] (b : K) (n : ℕ)
    (e : ℕ → k) (h : (∃ j < n, e j ≠ 0) ∨ b ≠ 0) : #{r : K | b + ∑ j ∈ range n, e j • r ^ (j + 1) = 0} ≤ n := by
  let p : K[X] := C b + ∑ j ∈ range n, monomial (j + 1) (algebraMap k K (e j))
  have hc (i : ℕ) : p.coeff (i + 1) = if i < n then algebraMap k K (e i) else 0 := by
    simp only [p, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial, Nat.succ_ne_zero, if_false, zero_add, add_left_inj]
    split_ifs with hi
    · rw [sum_eq_single i (fun j _ hj => if_neg fun he => hj (by omega)) (fun h => absurd (mem_range.2 hi) h), if_pos rfl]
    · exact sum_eq_zero fun j hj => if_neg fun he => hi (by have := mem_range.1 hj; omega)
  have h0 : p.coeff 0 = b := by
    simp [p, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial]
  have hp : p ≠ 0 := fun hz => by
    rcases h with ⟨j, hj, hne⟩ | hb
    · have := hc j
      rw [hz, coeff_zero, if_pos hj] at this
      exact hne ((map_eq_zero_iff _ (algebraMap k K).injective).1 this.symm)
    · exact hb (h0 ▸ hz ▸ coeff_zero 0)
  have hd : p.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans (mem_range.1 hj)
  refine (Chk.card_roots_le hp fun r hr => ?_).trans hd
  rw [mem_filter] at hr
  rw [← hr.2]
  simp only [p, eval_add, eval_C, eval_finsetSum, eval_monomial, Algebra.smul_def]
theorem fitSum_fst (n : ℕ × ℕ) (r : Kp × Kq) (e : Vals) :
    (wide (fitSum n r e)).1 = ofCoords (fun c => (e (n.1 + c)).1) + ∑ k ∈ range n.1, (e k).1 • r.1 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.fst_add]
  congr 1
theorem fitSum_snd (n : ℕ × ℕ) (r : Kp × Kq) (e : Vals) :
    (wide (fitSum n r e)).2 = coordsq.symm (fun c => (e (n.2 + c)).2) + ∑ k ∈ range n.2, (e k).2 • r.2 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.snd_add]
  congr 1
theorem fitSum_roots4 (n : ℕ × ℕ) (s : Kq) (e : Vals) (h : (∃ k < n.1, (e k).1 ≠ 0) ∨ ∃ c < 8, (e (n.1 + c)).1 ≠ 0) :
    #{r : Kp | (wide (fitSum n (r, s) e)).1 = 0} ≤ n.1 := by
  simp only [fitSum_fst]
  refine card_fit_roots _ _ _ (h.imp id fun ⟨c, hc, hne⟩ hb => hne ?_)
  have := congrFun (ofCoords.injective (hb.trans (map_zero ofCoords).symm)) ⟨c, hc⟩
  simpa using this
theorem fitSum_roots8 (n : ℕ × ℕ) (r : Kp) (e : Vals) (h : (∃ k < n.2, (e k).2 ≠ 0) ∨ ∃ c < 16, (e (n.2 + c)).2 ≠ 0) :
    #{s : Kq | (wide (fitSum n (r, s) e)).2 = 0} ≤ n.2 := by
  simp only [fitSum_snd]
  refine card_fit_roots _ _ _ (h.imp id fun ⟨c, hc, hne⟩ hb => hne ?_)
  have := congrFun (coordsq.symm.injective (hb.trans (map_zero coordsq.symm).symm)) ⟨c, hc⟩
  simpa using this
end MoulinMajority.Adaptive
