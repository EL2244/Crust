import Graupel.Statement.LockTies
import Graupel.LockHides.Proof.Cost
import Graupel.LockHides.Proof.Each
import Common.Hops.Reduction
/-! # The lock at Graupel's own choice: premises, the form of a reduction, and sizes -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common Common.Hop

/-- A choice calls `H` once for each of the 16 candidates. -/
theorem pick_calls (x : pick.Data) (w : Fin 16 → pick.Value) : Law.Calls (fun _ => true) (pick.select x w) 16 :=
  calls_le (n := 16 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (calls_one _)) (fun _ => calls_pure _) le_rfl
theorem pick_fits : PickFits := ⟨⟨fun _ => inferInstanceAs (Countable Out), by
  show (unif Out).map _ = _
  rw [unif_each, unif_each]; exact each_restrict _ (Fin.castLE_injective _), by decide⟩, pick_calls⟩
/-- The answers of the oracle calls have a bounded size. -/
theorem pick_small : Small (Call.isOracle (S := pick)) (Call.Reply pick) :=
  ⟨Fintype.card Out + Fintype.card LockMatrix, fun
    | .oracle (.inl _), _ => Function.Embedding.nonempty_of_card_le (α := Out)
        (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)
    | .oracle (.inr _), _ => Function.Embedding.nonempty_of_card_le (α := LockMatrix)
        (by rw [Fintype.card_fin]; exact Nat.le_add_left _ _)
    | .challenge .., h => absurd h (by simp [Call.isOracle])
    | .lock .., h => absurd h (by simp [Call.isOracle])⟩
theorem pick_reduction : IsReduction := fun m =>
  reduces _ _ _ _ _ _ _ _ _ (reduction pick m) _ _ _ _ _ _ (fun _ => 1) (Few _) 16 2 (cost.1 _ m).1
    ((cost.1 _ m).2.1 16 pick_calls)
    (fun s h => h.1.trans (by exact_mod_cast Nat.mul_le_mul_left 16 h.2))
    ⟨fun | .inl _ => ⟨inferInstanceAs (Fintype Out), inferInstanceAs (Nonempty Out), rfl⟩
         | .inr _ => ⟨inferInstanceAs (Fintype LockMatrix), inferInstanceAs (Nonempty LockMatrix), rfl⟩,
      fun | .inl _ => List.mem_cons_self | .inr _ => List.mem_cons_of_mem _ List.mem_cons_self⟩
    pick_small ⟨0, fun _ h => absurd h (by simp)⟩ (.inl le_rfl)
theorem lock_sizes : Sizes := ⟨by simp [LockTag, ZMod.card, P], by decide +kernel⟩
theorem ratio_per_value : RatioPerValue := by
  have h : (2 : ℝ) ≤ (1 + 1 / 2 ^ 61 : ℝ) ^ (2 ^ 61 : ℕ) := by
    have := one_add_mul_le_pow (a := (1 / 2 ^ 61 : ℝ)) (by norm_num) (2 ^ 61)
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have e : (2 ^ 60 * (768 * 64) * 256 : ℕ) = 2 ^ 61 * 6291456 := by norm_num
  unfold RatioPerValue
  rw [e, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h _
theorem pointMass_fits : pointMass.Fits := ⟨fun _ => inferInstanceAs (Countable Bool), by
  show (unif Out).map _ = _
  rw [unif_each, unif_each]; exact each_restrict _ (Fin.castLE_injective _), by decide⟩
theorem pointMass_not_reduction (m fits kinds k w c) : ¬ Reduction (reduction pointMass m) Call.isOracle (fun _ => false)
    (reduction pointMass m).run (·.2.2) fits (answering pointMass) kinds k w c := fun h => by
  obtain ⟨i, j, e⟩ := h.2.2.2.1.1 (.inl ())
  have e' : (pure true : PMF Bool) = @PMF.uniformOfFintype Bool i j := e
  have a : false ∈ (@PMF.uniformOfFintype Bool i j).support := @PMF.mem_support_uniformOfFintype Bool i j false
  rw [← e'] at a
  exact absurd (show false ∈ (PMF.pure true).support from a) (by simp)
theorem point_mass_fails : PointMassFails := ⟨pointMass_fits, pointMass_not_reduction⟩
end Graupel.Lock
