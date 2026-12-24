import Common.Tools.Product
/-! Independent draws: entries that a test does not read, and one entry drawn apart. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Subgaussian
open scoped ENNReal
variable {κ β : Type} [Fintype κ]

theorem mean_pi_congr {P P' : κ → PMF β} (S : κ → Prop) (h : ∀ k, S k → P k = P' k) {F : (κ → β) → ℝ≥0∞}
    (hF : ∀ y y', (∀ k, S k → y k = y' k) → F y = F y') : mean (pi P) F = mean (pi P') F := by
  by_cases n : Nonempty (κ → β)
  · obtain ⟨d⟩ := n
    have key (P : κ → PMF β) : mean (pi P) F = mean (pi fun k => (P k).map fun b => if S k then b else d k) F := by
      rw [pi_map, mean_map]
      exact congrArg _ (funext fun y => hF _ _ fun k s => by simp [s])
    rw [key P, key P']
    congr 2
    funext k
    by_cases s : S k
    · rw [h k s]
    · simp only [s, if_false]
      exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  · exact absurd ⟨(pi P).support_nonempty.some⟩ n
theorem mean_pi_update (P : κ → PMF β) (j : κ) (F : (κ → β) → ℝ≥0∞) :
    mean (pi P) F = mean (P j) fun a => mean (pi P) fun y => F (update y j a) := by
  have one (y : κ → β) : pi (fun k => if k = j then P j else PMF.pure (y k)) = (P j).map (update y j) := by
    ext z
    rw [pi_apply, PMF.map_apply, tsum_eq_single (z j) fun a ha => by rw [if_neg fun e => ha (by simp [e])],
      Fintype.prod_eq_mul_prod_subtype_ne _ j, if_pos rfl]
    split_ifs with e
    · rw [prod_eq_one fun k _ => by rw [if_neg k.2, e, update_of_ne k.2]; simp, mul_one]
    · obtain ⟨k, hk⟩ := not_forall.1 (mt funext e)
      have n : k ≠ j := fun q => hk (by simp [q])
      rw [update_of_ne n] at hk
      rw [prod_eq_zero (mem_univ (⟨k, n⟩ : {k // k ≠ j})) (by simp [n, hk]), mul_zero]
  have all : pi P = (pi P).bind fun y => (P j).map (update y j) := by
    simp only [← one]
    rw [← pi_bind P fun k b => if k = j then P j else PMF.pure b]
    congr 1
    funext k
    by_cases e : k = j
    · simp [e]
    · simp [e]
  rw [mean_comm]
  conv_lhs => rw [all]
  simp only [mean_bind, mean_map]
end ExactSeeds.SlotRuns.Proof
