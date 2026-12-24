import RimeCapped.Levers.Proof.End.Masses
/-! # The masses, summed over the lists of values -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} (ch : Out → Challenge)

/-- The mean over the rank n, the values os and the number i. -/
def avg (F : Fin ρ.k → (Fin ρ.G → Out) → Fin ρ.g → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Fin ρ.k)) fun n => mean (unif (Fin ρ.G → Out)) fun os => mean (unif (Fin ρ.g)) (F n os)
theorem avg_mono {F F' : Fin ρ.k → (Fin ρ.G → Out) → Fin ρ.g → ℝ≥0∞} (h : ∀ n os i, F n os i ≤ F' n os i) : avg F ≤ avg F' :=
  mean_mono _ fun n _ => mean_mono _ fun os _ => mean_mono _ fun i _ => h n os i
/-- A planted value, read on the list that shows. -/
theorem avg_plant (h : ∃ o, ρ.Fits (ch o)) (Φ : Fin ρ.k → (Fin ρ.G → Out) → Fin ρ.G → ℝ≥0∞) :
    mean (fitLaw ρ ch) (fun o => avg fun n os i => (nth ch os i).elim 0 fun m => Φ n (update os m o) m) =
      mean (unif (Fin ρ.G → Out)) fun os => if #(firsts (ch ∘ os)) = ρ.g then (∑ n, ∑ m ∈ firsts (ch ∘ os), Φ n os m) / (ρ.g : ℕ) / (ρ.k : ℕ) else 0 := by
  have e (n : Fin ρ.k) : (mean (fitLaw ρ ch) fun o => mean (unif (Fin ρ.G → Out)) fun os => mean (unif (Fin ρ.g)) fun i =>
      (nth ch os i).elim 0 fun m => Φ n (update os m o) m) =
      mean (unif (Fin ρ.G → Out)) fun os => if #(firsts (ch ∘ os)) = ρ.g then (∑ m ∈ firsts (ch ∘ os), Φ n os m) / (ρ.g : ℕ) else 0 := by
    calc _ = mean (unif (Fin ρ.g)) fun i => mean (unif (Fin ρ.G → Out)) fun os =>
          (nth ch os i).elim 0 fun m => mean (fitLaw ρ ch) fun o => Φ n (update os m o) m := by
          rw [mean_comm, mean_comm (unif (Fin ρ.g))]
          refine congrArg _ (funext fun os => (mean_comm ..).trans (congrArg _ (funext fun i => ?_)))
          cases nth ch os i
          exacts [mean_const .., rfl]
      _ = mean (unif (Fin ρ.G → Out)) fun os => mean (unif (Fin ρ.g)) fun i => (nth ch os i).elim 0 (Φ n os) := by
          rw [mean_comm (unif (Fin ρ.G → Out))]; exact congrArg _ (funext fun i => redraw ch h i (Φ n))
      _ = _ := congrArg _ (funext fun os => by
          split_ifs with c
          · rw [mean_unif, Fintype.card_fin]
            exact congrArg (· / _) ((numbers_earlier.sum_among c ρ.g _).trans (by rw [filter_true_of_mem fun n hn => c ▸ numbers_earlier.2 n hn]))
          · simp only [nth, among_none c, Option.elim_none, mean_const])
  unfold avg
  rw [mean_comm]
  simp only [e]
  rw [mean_comm]
  refine congrArg _ (funext fun os => ?_)
  split_ifs
  · simp only [mean_unif, Fintype.card_fin, div_eq_mul_inv, ← sum_mul]
  · exact mean_const ..

variable (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (V : (Fin ρ.G → Out) → Fin ρ.k → Fin ρ.G → ℝ≥0∞)
/-- The win at the planted input m, and the wins at the other fit inputs if m is not among the best. -/
def heads (n : Fin ρ.k) (os : Fin ρ.G → Out) (m : Fin ρ.G) : ℝ≥0∞ := V os ((Sim.ranked (ch ∘ os) (s (ch ∘ os)) m).getD n) m
def tails (n : Fin ρ.k) (os : Fin ρ.G → Out) (m : Fin ρ.G) : ℝ≥0∞ :=
  if Sim.ranked (ch ∘ os) (s (ch ∘ os)) m = none then ∑ m' ∈ (firsts (ch ∘ os)).erase m, V os n m' else 0
theorem mix (hk : ρ.k ≤ ρ.g) {π π' l : ℝ≥0∞} (hf : π ≠ 0 → ∃ o, ρ.Fits (ch o))
    (h1 : ∀ N : ℕ, N + ρ.k = ρ.g → π / (ρ.g : ℕ) * (ρ.k : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N))
    (h2 : ∀ N : ℕ, N + 1 + ρ.k = ρ.g → π / (ρ.g : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)) :
    π * mean (fitLaw ρ ch) (fun o => avg fun n os i => (nth ch os i).elim 0 fun m => heads ch s V n (update os m o) m) ≤
      l * (π * mean (fitLaw ρ ch) (fun o => avg fun n os i => (nth ch os i).elim 0 fun m => tails ch s V n (update os m o) m) +
        π' * avg fun n os _ => ∑ m ∈ firsts (ch ∘ os), V os n m) := by
  by_cases z : π = 0
  · rw [z, zero_mul]; exact zero_le
  rw [avg_plant ch (hf z), avg_plant ch (hf z), avg, mean_comm (unif (Fin ρ.k)), ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_mul]
  refine mean_mono _ fun os _ => ?_
  split_ifs with c
  swap; · rw [mul_zero]; exact zero_le
  have := mul_le_mul_left (masses_pick (s := s (ch ∘ os)) c hk (V os) h1 h2) ((ρ.k : ℕ) : ℝ≥0∞)⁻¹
  simp only [mean_const, mean_unif, Fintype.card_fin, heads, tails, ← sum_filter, sum_add_distrib, ← mul_sum, div_eq_mul_inv] at this ⊢
  refine (le_of_eq ?_).trans (this.trans_eq ?_) <;> ring
end RimeCapped.Levers.End
