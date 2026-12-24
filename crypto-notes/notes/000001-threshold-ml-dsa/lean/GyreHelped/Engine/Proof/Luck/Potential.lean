import Common.Tools.Law
/-! # A potential with two kinds of marked calls

A potential that no answer raises in the mean, on the states of an invariant, but by `a` at a call of the first kind and by `b` at
a call of the second kind, rises by at most `m a + n b` over a run with at most `m` and `n` such calls. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Common
open scoped ENNReal

variable {Q σ α : Type} {R : Q → Type}

theorem mean_lawWith_le_two {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {Inv : σ → Prop} {o₁ o₂ : Q → Bool}
    {a b : ℝ≥0∞} (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o₁ x).toNat * a + (o₂ x).toNat * b)
    {p : Prog Q R α} {m n : ℕ} (h₁ : p.Calls o₁ m) (h₂ : p.Calls o₂ n) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + m * a + n * b := by
  induction p generalizing s m n with
  | ret x => exact (mean_pure _ _).le.trans (le_add_right le_self_add)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun c _ => ih c (h₁ c) (h₂ c) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + (m - (o₁ x).toNat : ℕ) * a + (n - (o₂ x).toNat : ℕ) * b :=
        mean_mono _ fun r hr => ih r.1 (h₁.2 _) (h₂.2 _) (hi x s hs r hr)
      _ ≤ Ψ s + (o₁ x).toNat * a + (o₂ x).toNat * b + (m - (o₁ x).toNat : ℕ) * a + (n - (o₂ x).toNat : ℕ) * b := by
        rw [mean_add_const, mean_add_const]; gcongr; exact hh x s hs
      _ = Ψ s + m * a + n * b := by
        have e₁ : ((o₁ x).toNat : ℝ≥0∞) * a + (m - (o₁ x).toNat : ℕ) * a = m * a := by
          rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' h₁.1]
        have e₂ : ((o₂ x).toNat : ℝ≥0∞) * b + (n - (o₂ x).toNat : ℕ) * b = n * b := by
          rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' h₂.1]
        calc Ψ s + (o₁ x).toNat * a + (o₂ x).toNat * b + (m - (o₁ x).toNat : ℕ) * a + (n - (o₂ x).toNat : ℕ) * b
            = Ψ s + ((o₁ x).toNat * a + (m - (o₁ x).toNat : ℕ) * a) +
              ((o₂ x).toNat * b + (n - (o₂ x).toNat : ℕ) * b) := by ring
          _ = Ψ s + m * a + n * b := by rw [e₁, e₂, add_assoc]
end GyreHelped.Engine.Luck
