import Moulin.Model.Renyi.Defs

open Finset

namespace Moulin.Proof.Renyi.L2P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem nsq_dS (d : ℕ → ℝ) (S : Finset ι) (K : ℕ) : nsq S K (dS d S) = aRK d S.card K := by
  classical
  unfold nsq aRK dS
  set e : S ≃ Fin S.card := S.equivFin
  refine Finset.sum_nbij' (fun m k => m (e.symm k))
    (fun n i => if h : i ∈ S then n (e ⟨i, h⟩) else 0) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_piAntidiag] at hm
    rw [mem_piAntidiag]
    refine ⟨?_, fun i _ => mem_univ i⟩
    rw [← hm.1, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun x : S => m x)
  · intro n hn
    rw [mem_piAntidiag] at hn
    rw [mem_piAntidiag]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← hn.1, ← Finset.sum_coe_sort S]
      calc ∑ x : S, (if h : (x : ι) ∈ S then n (e ⟨x, h⟩) else 0) = ∑ x : S, n (e x) :=
            Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]
        _ = univ.sum n := Equiv.sum_comp e n
    · by_contra h
      exact hi (dif_neg h)
  · intro m hm
    rw [mem_piAntidiag] at hm
    funext i
    by_cases h : i ∈ S
    · simp only [dif_pos h, Equiv.symm_apply_apply, Subtype.coe_mk]
    · simp only [dif_neg h]
      by_contra h'
      exact h (hm.2 i (Ne.symm h'))
  · intro n _
    funext k
    simp only [dif_pos (e.symm k).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro m _
    rw [← Finset.prod_pow]
    rw [← Finset.prod_coe_sort S]
    exact (Equiv.prod_comp e.symm (fun x : S => d (m x) ^ 2)).symm

theorem gen (d : ℕ → ℝ) (r : ℕ) (z X : ℝ) (Ks : Finset ℕ) (hz : 0 ≤ z)
    (hX : ∀ n, ∑ k ∈ range n, d k ^ 2 * z ^ k ≤ X) : ∑ K ∈ Ks, aRK d r K * z ^ K ≤ X ^ r := by
  classical
  set g : (Fin r → ℕ) → ℝ := fun m => ∏ i, (d (m i) ^ 2 * z ^ (m i)) with hgdef
  have hg0 : ∀ m, 0 ≤ g m := fun m => prod_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hz _)
  have h1 : ∀ K, aRK d r K * z ^ K = ∑ m ∈ piAntidiag (univ : Finset (Fin r)) K, g m := by
    intro K
    unfold aRK
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_piAntidiag] at hm
    simp only [hgdef, prod_mul_distrib]
    congr 1
    rw [prod_pow_eq_pow_sum, hm.1]
  have hdisj : (Ks : Set ℕ).PairwiseDisjoint fun K => piAntidiag (univ : Finset (Fin r)) K := by
    intro K _ K' _ hne
    refine disjoint_left.2 fun m h h' => hne ?_
    rw [mem_piAntidiag] at h h'
    rw [← h.1, ← h'.1]
  have hsub : Ks.biUnion (fun K => piAntidiag (univ : Finset (Fin r)) K) ⊆
      Fintype.piFinset fun _ => range (Ks.sup id + 1) := by
    intro m hm
    rw [mem_biUnion] at hm
    obtain ⟨K, hK, hm⟩ := hm
    rw [mem_piAntidiag] at hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have a1 : m i ≤ K := by
      rw [← hm.1]; exact single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    have a2 : K ≤ Ks.sup id := Finset.le_sup (f := id) hK
    omega
  calc ∑ K ∈ Ks, aRK d r K * z ^ K
        = ∑ K ∈ Ks, ∑ m ∈ piAntidiag (univ : Finset (Fin r)) K, g m := sum_congr rfl fun K _ => h1 K
    _ = ∑ m ∈ Ks.biUnion (fun K => piAntidiag (univ : Finset (Fin r)) K), g m :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin r => range (Ks.sup id + 1)), g m :=
        sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hg0 m
    _ = ∏ _i : Fin r, ∑ k ∈ range (Ks.sup id + 1), d k ^ 2 * z ^ k :=
        (prod_univ_sum (fun _ => range (Ks.sup id + 1)) fun _ k => d k ^ 2 * z ^ k).symm
    _ ≤ ∏ _i : Fin r, X :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hz _))
          fun i _ => hX (Ks.sup id + 1)
    _ = X ^ r := by simp

end Moulin.Proof.Renyi.L2P
