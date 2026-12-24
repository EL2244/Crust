import Common.Tools.Law

/-! # Two hosts that a kernel on states relates

The state of the first host has the distribution `K t` when the second host is in the state `t`. So the second host may leave values
undrawn that the first one holds unseen. A marked call may lose `δ`, as a right guess does. -/
noncomputable section
namespace Pingo.Game
open Common
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

theorem run_kernel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (K : τ → PMF σ) {Inv : τ → Prop}
    {o : Q → Bool} {δ : ℝ≥0∞} (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2)
    (step : ∀ x t, Inv t → ∀ F : R x × σ → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean (K t) (fun s => mean (h x s) F) ≤ mean (h' x t) (fun r => mean (K r.2) fun s => F (r.1, s)) + (o x).toNat * δ)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1)
    (last : ∀ a t, Inv t → mean (K t) (fun s => φ (a, s)) ≤ φ' (a, t)) {p : Prog Q R α} {m : ℕ} (hp : Law.Calls o p m)
    {t : τ} (ht : Inv t) : mean (K t) (fun s => mean (lawWith h p s) φ) ≤ mean (lawWith h' p t) φ' + m * δ := by
  induction p generalizing t m with
  | ret a => simp only [lawWith, mean_pure]; exact (last a t ht).trans le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b (hp b hb) ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (step x t ht (fun r => mean (lawWith h (k r.1) r.2) φ) fun r => mean_le_one _ one).trans ?_
    calc _ ≤ mean (h' x t) (fun r => mean (lawWith h' (k r.1) r.2) φ' + (m - (o x).toNat : ℕ) * δ) + (o x).toNat * δ := by
          gcongr; exact mean_mono _ fun r hr => ih r.1 (hp.2 _) (keep x t ht r hr)
      _ = _ := by rw [mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]
end Pingo.Game
