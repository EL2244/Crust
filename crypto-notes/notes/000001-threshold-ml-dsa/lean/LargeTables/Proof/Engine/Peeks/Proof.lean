import LargeTables.Proof.Engine.Peeks.Tools

/-! The comparison of two worlds, and the union bound. -/
noncomputable section
namespace LargeTables.Peeks
open Common Classical
open scoped ENNReal
variable {Q : Type} {R : Q → Type} {α Ω : Type}

/-- The worth of the rest of a run after the log τ, with the chance of this log. -/
def World.value (W : World R Ω) (φ : Ω → α → Log R → ℝ≥0∞) (D : Prog Q R α) (τ : Log R) : ℝ≥0∞ :=
  mean W.μ fun ω => W.weight ω τ * mean (lawWith (W.host ω) D τ) fun r => φ ω r.1 r.2
theorem mean_tsum {β ι : Type} (p : PMF β) (g : ι → β → ℝ≥0∞) : mean p (fun b => ∑' i, g i b) = ∑' i, mean p (g i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
namespace World
variable (W : World R Ω) (φ : Ω → α → Log R → ℝ≥0∞) (τ : Log R)
theorem value_ret (a : α) : W.value φ (.ret a) τ = W.mass (φ · a τ) τ := by simp only [value, mass, lawWith, mean_pure]
theorem value_draw {β : Type} (p : PMF β) (k : β → Prog Q R α) : W.value φ (.draw p k) τ = mean p fun b => W.value φ (k b) τ := by
  simp only [value, lawWith, mean_bind, ← mean_mul]; exact mean_comm ..
theorem value_ask (q : Q) (k : R q → Prog Q R α) : W.value φ (.ask q k) τ = ∑' r, W.value φ (k r) (τ ++ [⟨q, r⟩]) := by
  simp only [value, lawWith, host, mean_bind, mean_map, weight_snoc, ← mean_tsum]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun r => (mul_assoc ..).symm
theorem value_nil (D : Prog Q R α) : W.value φ D [] = mean (W.run D) fun r => φ r.1 r.2.1 r.2.2 := by
  simp only [value, weight_nil, one_mul, mean_run]
theorem value_one (D : Prog Q R α) : W.value (fun _ _ _ => 1) D τ = W.mass 1 τ := by simp [value, mass]
end World

theorem compare : Compare := by
  intro Q R α Ω Ω' W W' D I φ φ' e h
  rw [← W.value_nil, ← W'.value_nil]
  generalize ([] : Log R) = τ at e
  induction D generalizing τ with
  | ret a => rw [World.value_ret, World.value_ret]; exact h a τ e
  | draw p k ih => rw [World.value_draw, World.value_draw]; exact mean_mono _ fun b hb => ih b τ (e b hb)
  | ask q k ih => rw [World.value_ask, World.value_ask]; exact ENNReal.tsum_le_tsum fun r => ih r _ (e r)

theorem union : Union := by
  intro Q R α Ω W D J B c e h
  have key (τ : Log R) (e : Asks J D τ) : W.value (fun ω _ τ' => ind (Hit (B ω) τ')) D τ + W.mass 1 τ * total c τ ≤
      W.mass (fun ω => ind (Hit (B ω) τ)) τ + W.value (fun _ _ τ' => total c τ') D τ := by
    clear ‹Asks J D []›
    induction D generalizing τ with
    | ret a =>
      rw [World.value_ret, World.value_ret, ← W.mass_mul_const]
      simp
    | draw p k ih =>
      rw [World.value_draw, World.value_draw, ← mean_add_const, add_comm (W.mass _ _), ← mean_add_const]
      exact mean_mono _ fun b hb => (ih b τ (e b hb)).trans_eq (add_comm ..)
    | ask q k ih =>
      have split (φ : Ω → R q → ℝ≥0∞) : ∑' r, W.mass (φ · r) (τ ++ [⟨q, r⟩]) = W.mass (fun ω => mean (W.f ω q) (φ ω)) τ := by
        simp only [World.mass, World.weight_snoc, ← mean_tsum]
        refine congrArg _ (funext fun ω => ?_)
        rw [mean, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun r => mul_assoc ..
      have one : ∑' r, W.mass 1 (τ ++ [⟨q, r⟩]) = W.mass 1 τ := by
        simpa [Pi.one_def] using split fun _ _ => 1
      have fin : c τ q * W.mass 1 τ ≠ ⊤ ∨ c τ q * W.mass 1 τ = ⊤ := (Classical.em _).symm
      have all := ENNReal.tsum_le_tsum fun r => ih r _ (e.2 r)
      simp only [ENNReal.tsum_add, total_snoc, ENNReal.tsum_mul_right, one, ← World.value_ask] at all
      have hit : ∑' r, W.mass (fun ω => ind (Hit (B ω) (τ ++ [⟨q, r⟩]))) (τ ++ [⟨q, r⟩]) ≤
          W.mass (fun ω => ind (Hit (B ω) τ)) τ + c τ q * W.mass 1 τ := by
        refine (split fun ω r => ind (Hit (B ω) (τ ++ [⟨q, r⟩]))).trans_le (le_trans ?_ (add_le_add_right (h τ q e.1) _))
        rw [← W.mass_add]
        refine W.mass_mono fun ω _ => ?_
        rw [add_comm, ← mean_add_const]
        exact mean_mono _ fun r _ => by rw [ind_congr hit_snoc, add_comm]; exact ind_or_le ..
      rcases fin with fin | top
      · have := all.trans (add_le_add_left hit _)
        rw [mul_add, ← add_assoc, mul_comm _ (c τ q), add_right_comm (W.mass _ τ)] at this
        exact (ENNReal.add_le_add_iff_right fin).1 this
      · have big : W.mass 1 τ * (total c τ + c τ q) ≤ W.value (fun _ _ τ' => total c τ') (.ask q k) τ := by
          rw [World.value_ask, ← one, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← total_snoc c τ ⟨q, r⟩, ← W.mass_mul_const, World.mass, World.value]
          refine mean_mono _ fun ω _ => ?_
          by_cases w : W.weight ω (τ ++ [⟨q, r⟩]) = 0
          · simp [w]
          refine mul_le_mul_right (le_mean _ fun x hx => ?_) _
          obtain ⟨t, ht⟩ := (W.mem_law (ends_prefix (k r) _) w x hx).1
          rw [← ht, Pi.one_apply, one_mul]
          generalize τ ++ [⟨q, r⟩] = σ
          clear ht
          induction t using List.reverseRecOn with
          | nil => simp
          | append_singleton t a ih => rw [← List.append_assoc, total_snoc]; exact ih.trans le_self_add
        rw [mul_add, mul_comm _ (c τ q), top, add_top, top_le_iff] at big
        simp [big]
  have := key [] e
  rw [W.value_nil, W.value_nil] at this
  simpa [not_hit_nil, World.mass] using this

end LargeTables.Peeks
