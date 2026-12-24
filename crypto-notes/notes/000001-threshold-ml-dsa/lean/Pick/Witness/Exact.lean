import Pick.Main

/-! # The ranked pick: the premises can be met, and the bound is reached

A window `[0, W)` for `θ_k + E` meets the premises. When
every cap is at least the order statistic of its rank, nothing is lost, and each challenge is picked with exactly its
ideal chance `e^{θ_k} g(v_k)/Z`, so the mass identity cannot be tightened. -/
noncomputable section
namespace Pick.Witness
open Classical MeasureTheory Finset Real

/-- A window `[0, W)` meets the premises, for any caps and scores. -/
theorem window_ok {J : ℕ} (cap score : Fin J → ℝ) (W : ℝ) :
    (⟨cap, score, fun _ => Set.Ico 0 W⟩ : Attempt J).Ok :=
  fun _ => ⟨measurableSet_Ico, Set.Ico_subset_Ici_self⟩

/-- Such a window at `W = 7/2` and `J = 16` challenges. -/
example (cap score : Fin 16 → ℝ) : (⟨cap, score, fun _ => Set.Ico 0 (7 / 2)⟩ : Attempt 16).Ok :=
  window_ok cap score _

/-- With every cap at least the order statistic of its rank, each challenge is picked with exactly its ideal chance. -/
theorem exact_of_caps {J : ℕ} (a : Attempt J) (hA : a.Ok) (hcap : ∀ i, kthLargest a.score i ≤ a.cap i) (k : Fin J) :
    a.mass k = a.ideal k := by
  obtain ⟨hle, hsum⟩ := massIdentity' J a hA
  have hlost : a.lost = 0 := by
    unfold Attempt.lost
    rw [Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [exp_le_exp.mpr (hcap i)]), zero_div]
  rw [hlost] at hsum
  have hnn : ∀ k ∈ univ, 0 ≤ a.ideal k - a.mass k := fun k _ => sub_nonneg.mpr (hle k)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hsum (Finset.sum_nonneg hnn)) k (mem_univ k)
  linarith

end Pick.Witness
