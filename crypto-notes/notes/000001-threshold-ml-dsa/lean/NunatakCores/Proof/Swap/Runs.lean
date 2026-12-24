import NunatakCores.Proof.Tools
/-! # Hosts that differ at one call of a run -/
noncomputable section
namespace NunatakCores.Swap
open Classical Function Common
open scoped ENNReal
variable {α σ γ Q : Type} {R : Q → Type} {Inv After : σ → Prop}

/-- A value that one call alone reads may be drawn at this call, on states that meet an invariant. -/
theorem mean_once_inv (μ : PMF γ) {h : γ → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ → PMF (R x × σ)}
    (keeps : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2)
    (stays : ∀ x s, Inv s → After s → ∀ r ∈ (h' x s).support, After r.2)
    (step : ∀ x s, Inv s → (∀ b, h b x s = h' x s) ∨
      ¬ After s ∧ μ.bind (fun b => h b x s) = h' x s ∧ ∀ r ∈ (h' x s).support, After r.2)
    (D : Prog Q R α) (F : α × σ → ℝ≥0∞) {s : σ} (i : Inv s) :
    mean μ (fun b => mean (lawWith (h b) D s) F) = mean (lawWith h' D s) F := by
  have late (b : γ) (D : Prog Q R α) (s : σ) (i : Inv s) (a : After s) : lawWith (h b) D s = lawWith h' D s :=
    (lawWith_congr (Inv := fun s => Inv s ∧ After s)
      (fun x s a => (((step x s a.1).resolve_right fun e => e.1 a.2) b).symm)
      (fun x s a r hr => ⟨keeps x s a.1 r hr, stays x s a.1 a.2 r hr⟩) D ⟨i, a⟩).symm
  induction D generalizing s with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih _ i]
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases step x s i with e | ⟨-, e, e'⟩
    · simp only [e]; rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1 (keeps x s i r hr)
    · rw [← e, mean_bind]
      refine mean_congr _ fun b hb => mean_congr _ fun r hr => ?_
      have m : r ∈ (h' x s).support := e ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩
      rw [late b _ _ (keeps x s i r m) (e' r m)]

/-- Four hosts that differ at one call alone keep a bound between sums that holds at this call. -/
theorem mean_four {h₁ h₂ h₃ h₄ : (x : Q) → σ → PMF (R x × σ)} {ε : ℝ≥0∞}
    (keeps : ∀ x s, Inv s → ∀ r ∈ (h₁ x s).support, Inv r.2)
    (stays : ∀ x s, Inv s → After s → ∀ r ∈ (h₁ x s).support, After r.2)
    (step : ∀ x s, Inv s → (h₂ x s = h₁ x s ∧ h₃ x s = h₁ x s ∧ h₄ x s = h₁ x s) ∨
      ¬ After s ∧ (∀ r, r ∈ (h₁ x s).support ∨ r ∈ (h₂ x s).support ∨ r ∈ (h₃ x s).support ∨ r ∈ (h₄ x s).support →
        Inv r.2 ∧ After r.2) ∧
      ∀ φ : R x × σ → ℝ≥0∞, (∀ r, φ r ≤ 1) → mean (h₁ x s) φ + mean (h₃ x s) φ ≤ mean (h₂ x s) φ + mean (h₄ x s) φ + ε)
    (D : Prog Q R α) {F : α × σ → ℝ≥0∞} (one : ∀ r, F r ≤ 1) {s : σ} (i : Inv s) :
    mean (lawWith h₁ D s) F + mean (lawWith h₃ D s) F ≤ mean (lawWith h₂ D s) F + mean (lawWith h₄ D s) F + ε := by
  have late {h : (x : Q) → σ → PMF (R x × σ)} (e : ∀ x s, Inv s → After s → h x s = h₁ x s) (D : Prog Q R α) (s : σ)
      (a : Inv s ∧ After s) : lawWith h D s = lawWith h₁ D s :=
    (lawWith_congr (Inv := fun s => Inv s ∧ After s) (fun x s a => (e x s a.1 a.2).symm)
      (fun x s a r hr => ⟨keeps x s a.1 r hr, stays x s a.1 a.2 r hr⟩) D a).symm
  have same (x s) (i : Inv s) (a : After s) := (step x s i).resolve_right fun e => e.1 a
  induction D generalizing s with
  | ret a => exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add, ← mean_add, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases step x s i with ⟨e2, e3, e4⟩ | ⟨-, m, e⟩
    · rw [e2, e3, e4, ← mean_add, ← mean_add, ← mean_add_const]
      exact mean_mono _ fun r hr => ih r.1 (keeps x s i r hr)
    · rw [mean_congr (h₂ x s) fun r hr => by rw [late (fun x s i a => (same x s i a).1) _ _ (m r (.inr (.inl hr)))],
        mean_congr (h₃ x s) fun r hr => by rw [late (fun x s i a => (same x s i a).2.1) _ _ (m r (.inr (.inr (.inl hr))))],
        mean_congr (h₄ x s) fun r hr => by rw [late (fun x s i a => (same x s i a).2.2) _ _ (m r (.inr (.inr (.inr hr))))]]
      exact e _ fun r => mean_le_one _ one
end NunatakCores.Swap
