import Nunatak.Engine.Proof.Check.Round
/-! # Sound with hidden coins

The round-by-round form, and from it Lemma 6: with uniform weights and points that each follow `Coin`, a cheating prover
that adapts each message to the points before it passes with chance at most `soundBound`. A run that passes either
starts from a state that is not doomed, or has a first level whose point left a doomed state. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

theorem roundByRound : RoundByRound := by
  intro E K _ _ _ φ hφ nd hnd hE pr hfit u v l₁ l₂ st₁ pv
  refine ⟨fun w msgs msgs' pts pts' j h => doomed_congr φ nd pr u v l₁ l₂ st₁ pv w msgs msgs' pts pts' j h,
    fun hf msgs pts => start_bound φ hφ nd pr u v l₁ l₂ st₁ pv hf msgs pts, fun w msgs pts j hd => ?_,
    fun w msgs pts hd => hd⟩
  obtain ⟨j, hj⟩ := j
  exact step_bound φ nd hnd hE pr hfit u v l₁ l₂ st₁ pv w msgs pts j hj hd

section Sound
variable {E K : Type} [Field E] [Fintype E] [CommRing K]

/-- The message of level `k` reads the points before `k` alone. -/
theorem run_congr (Q : Prover E) (w : ℕ → E) {pts pts' : Fin 5 → E} (k : Fin 5)
    (h : ∀ i : Fin 5, (i : ℕ) < k → pts i = pts' i) : Q.run w pts k = Q.run w pts' k := by
  unfold Prover.run
  congr 1
  funext i
  exact h _ (by simp [Fin.castLE])

/-- Whether the state after `j` coins is doomed, in a run of the prover `Q`. -/
def chain (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E) (Q : Prover E)
    (w : Fin pr.length → E) (pts : Fin 5 → E) (j : ℕ) : Prop :=
  Doomed φ nd pr u v l₁ l₂ (weights w) st₁ pv (Q.run (weights w) pts) pts j

theorem chain_update (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E)
    (Q : Prover E) (w : Fin pr.length → E) (pts : Fin 5 → E) (j : ℕ) (hj : j < 5) (z : E) :
    (chain φ nd pr u v l₁ l₂ st₁ pv Q w (update pts ⟨j, hj⟩ z) j ↔ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j) ∧
    (chain φ nd pr u v l₁ l₂ st₁ pv Q w (update pts ⟨j, hj⟩ z) (j + 1) ↔
      Doomed φ nd pr u v l₁ l₂ (weights w) st₁ pv (Q.run (weights w) pts) (update pts ⟨j, hj⟩ z) (j + 1)) := by
  have hne : ∀ k : Fin 5, (k : ℕ) < j → update pts ⟨j, hj⟩ z k = pts k := fun k hk =>
    update_of_ne (fun e => by rw [e] at hk; exact lt_irrefl _ hk) _ _
  have hrun : ∀ k : Fin 5, (k : ℕ) ≤ j → Q.run (weights w) (update pts ⟨j, hj⟩ z) k = Q.run (weights w) pts k :=
    fun k hk => run_congr Q _ k fun i hi => hne i (by omega)
  constructor
  · exact doomed_congr φ nd pr u v l₁ l₂ st₁ pv _ _ _ _ _ j fun k hk => ⟨hrun k hk.le, hne k hk⟩
  · exact doomed_congr φ nd pr u v l₁ l₂ st₁ pv _ _ _ _ _ (j + 1) fun k hk => ⟨hrun k (by omega), rfl⟩

/-- A run that passes either starts from a state that is not doomed, or has a first level whose point left a doomed
state. -/
theorem ind_pass_le (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E) (Q : Prover E)
    (w : Fin pr.length → E) (pts : Fin 5 → E) :
    ind (test (pair₁ φ nd pr u l₁ (weights w) st₁ pts) (pair₂ φ nd pr v l₂ (weights w) (Q.run (weights w) pts) pv pts)) ≤
      ind (¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0) + ∑ j ∈ range 5,
        ind (chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧ ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1)) := by
  by_cases ht : test (pair₁ φ nd pr u l₁ (weights w) st₁ pts)
    (pair₂ φ nd pr v l₂ (weights w) (Q.run (weights w) pts) pv pts)
  · have h5 : ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 5 := by
      intro hd; simp only [chain, Doomed] at hd; exact hd ht
    rw [ind_pos ht]
    by_cases h0 : chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0
    · have : ∃ j ∈ range 5, chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧
          ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1) := by
        by_contra hno
        push_neg at hno
        have hall : ∀ j, j ≤ 5 → chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j := by
          intro j hj
          induction j with
          | zero => exact h0
          | succ j ih => exact hno j (mem_range.2 (by omega)) (ih (by omega))
        exact h5 (hall 5 le_rfl)
      obtain ⟨j, hj, hj'⟩ := this
      refine le_add_left ((ind_pos hj').ge.trans (single_le_sum (f := fun j =>
        ind (chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧ ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1)))
        (fun _ _ => zero_le) hj))
    · rw [ind_pos h0]; exact le_self_add
  · rw [ind_neg ht]; exact zero_le

theorem sound : Sound := by
  intro E K _ _ _ φ hφ nd hnd hE pr hfit u v l₁ l₂ hf st₁ pv Ω ρ P
  unfold accepts soundBound
  refine mean_le _ fun ω _ => ?_
  set Q := P ω
  set N : ℝ≥0∞ := ((Fintype.card E - 2 ^ 16 : ℕ) : ℝ≥0∞)
  -- the start
  have h0 : mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
      ind (¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0)) ≤ 1 / Fintype.card E := by
    have hc : ∀ w pts, chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0 ↔
        Doomed φ nd pr u v l₁ l₂ (weights w) st₁ pv (fun _ _ => 0) (fun _ => 0) 0 := fun w pts =>
      doomed_congr φ nd pr u v l₁ l₂ st₁ pv _ _ _ _ _ 0 fun k hk => absurd hk (Nat.not_lt_zero _)
    simp only [hc, mean_const]
    exact start_bound φ hφ nd pr u v l₁ l₂ st₁ pv hf _ _
  -- each level
  have hj : ∀ j ∈ range 5, mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
      ind (chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧ ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1)))
        ≤ deg pr.sum j / N := by
    intro j hj
    have hj5 : j < 5 := mem_range.1 hj
    refine mean_le _ fun w _ => ?_
    rw [mean_each_update (fun _ => coin nd) ⟨j, hj5⟩, mean_comm]
    refine mean_le _ fun pts _ => ?_
    simp only [(chain_update φ nd pr u v l₁ l₂ st₁ pv Q w pts j hj5 _).1,
      (chain_update φ nd pr u v l₁ l₂ st₁ pv Q w pts j hj5 _).2]
    by_cases hd : chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j
    · simp only [hd, true_and]
      exact step_bound φ nd hnd hE pr hfit u v l₁ l₂ st₁ pv (weights w) (Q.run (weights w) pts) pts j hj5 hd
    · simp only [hd, false_and, ind_false, mean_const]; exact zero_le
  calc mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
        ind (test (pair₁ φ nd pr u l₁ (weights w) st₁ pts)
          (pair₂ φ nd pr v l₂ (weights w) ((P ω).run (weights w) pts) pv pts)))
      ≤ mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
        ind (¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0) + ∑ j ∈ range 5,
          ind (chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧ ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1))) :=
        mean_mono _ fun w _ => mean_mono _ fun pts _ => ind_pass_le φ nd pr u v l₁ l₂ st₁ pv Q w pts
    _ = mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
          ind (¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts 0)) + ∑ j ∈ range 5,
        mean (unif (Fin pr.length → E)) (fun w => mean (each 5 fun _ => coin nd) fun pts =>
          ind (chain φ nd pr u v l₁ l₂ st₁ pv Q w pts j ∧ ¬ chain φ nd pr u v l₁ l₂ st₁ pv Q w pts (j + 1))) := by
        simp only [mean_add, mean_sum]
    _ ≤ 1 / Fintype.card E + ∑ j ∈ range 5, (deg pr.sum j : ℝ≥0∞) / N := add_le_add h0 (sum_le_sum hj)
    _ = 1 / Fintype.card E + (∑ k ∈ range 5, deg pr.sum k : ℕ) / N := by
        rw [Nat.cast_sum]; simp only [div_eq_mul_inv, sum_mul]

end Sound
end Nunatak.Engine.Check
