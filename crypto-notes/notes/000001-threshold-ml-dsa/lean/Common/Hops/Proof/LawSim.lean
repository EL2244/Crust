import Common.Hops.Proof.LawVia
/-! # Simulates: relations, weights and potentials between random hosts -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}
variable (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)

theorem val_ret (a : α) (s : σ) : val h fin (.ret a) s = fin a s := avg_pure _ _
theorem val_draw (q : PMF β) (k : β → Prog Q R α) (s : σ) :
    val h fin (.draw q k) s = avg q fun b => val h fin (k b) s := avg_bind _ _ _
theorem val_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := avg_bind _ _ _
variable {h fin} {h' : (x : Q) → τ → PMF (R x × τ)} {fin' : α → τ → ℝ≥0∞}
theorem val_le_rel (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih => intro s t e; rw [val_ask, val_ask]; exact step x s t _ _ e fun r s' t' e' => ih r s' t' e'
theorem val_le_weight (κ : τ → σ → ℝ≥0∞) (Inv : τ → Prop) (last : ∀ a t, Inv t → ∑' s, κ t s * fin a s ≤ fin' a t)
    (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2)
    (step : ∀ x t F, Inv t → ∑' s, κ t s * avg (h x s) F ≤ avg (h' x t) fun r => ∑' s, κ r.2 s * F (r.1, s))
    (p : Prog Q R α) : ∀ t, Inv t → ∑' s, κ t s * val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro t e; simp only [val_ret]; exact last a t e
  | draw q k ih =>
    intro t e
    simp only [val_draw]
    calc ∑' s, κ t s * avg q (fun b => val h fin (k b) s) = avg q fun b => ∑' s, κ t s * val h fin (k b) s := by
          unfold avg
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun b => tsum_congr fun s => mul_left_comm ..
      _ ≤ _ := avg_le_avg fun b _ => ih b t e
  | ask x k ih =>
    intro t e
    simp only [val_ask]
    exact (step x t _ e).trans (avg_le_avg fun r hr => ih r.1 r.2 (keep x t e r hr))
theorem val_le_falls (Ψ : σ → ℝ≥0∞) (last : ∀ a s, fin a s ≤ Ψ s) (step : ∀ x s, avg (h x s) (fun r => Ψ r.2) ≤ Ψ s)
    (p : Prog Q R α) : ∀ s, val h fin p s ≤ Ψ s := by
  induction p with
  | ret a => intro s; rw [val_ret]; exact last a s
  | draw q k ih => intro s; rw [val_draw]; exact (avg_le_avg fun b _ => ih b s).trans (avg_const q _).le
  | ask x k ih => intro s; rw [val_ask]; exact (avg_le_avg fun r _ => ih r.1 r.2).trans (step x s)
theorem simulates : Simulates := fun _ _ _ _ _ _ _ _ _ p =>
  ⟨fun Rel a b => val_le_rel Rel a b p, fun κ Inv a b c => val_le_weight κ Inv a b c p, fun Ψ a b => val_le_falls Ψ a b p⟩
end Common.Hop
