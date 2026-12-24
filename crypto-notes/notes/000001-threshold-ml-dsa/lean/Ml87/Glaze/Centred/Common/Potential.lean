import Ml87.Glaze.Common.Tools.Law
-- A part of `Common.Tools.Law` that the copy in `Ml87/Glaze/Common` leaves out, with no constant changed.
/-! # A potential that rises at marked calls, and the distribution of one draw -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}
section Run
variable (h : (x : Q) → σ → PMF (R x × σ))
variable (φ : β × σ → ℝ≥0∞)
variable {h}
/-- A potential that rises by at most `δ` in the mean at a marked call, on states of an invariant with a budget. With
`Ψ = ind ∘ Bad` it bounds the probability of a bad event by `m δ`. -/
theorem mean_lawWith_le_calls {Ψ : σ → ℝ≥0∞} {δ : ℝ≥0∞} {Inv : ℕ → σ → Prop} {c : Q → Bool}
    (hi : ∀ x s n, (c x).toNat ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - (c x).toNat) r.2)
    (hh : ∀ x s n, (c x).toNat ≤ n → Inv n s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ)
    {p : Prog Q R α} {m n : ℕ} (hp : Law.Calls o p m) (hc : Law.Calls c p n) {s : σ} (hs : Inv n s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + m * δ := by
  induction p generalizing s m n with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) (hc b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + (m - (o x).toNat : ℕ) * δ :=
        mean_mono _ fun r hr => ih r.1 (hp.2 _) (hc.2 _) (hi x s n hc.1 hs r hr)
      _ ≤ Ψ s + (o x).toNat * δ + (m - (o x).toNat : ℕ) * δ := by
        rw [mean_add_const]; gcongr; exact hh x s n hc.1 hs
      _ = Ψ s + m * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
end Run
namespace Env
variable (E : Env Q R)
theorem law_sample (l : PMF α) : E.law (sample l) = l :=
  ext_mean fun φ => by simp only [mean_law, mean_lawWith_sample, mean_const]
end Env
end Common
