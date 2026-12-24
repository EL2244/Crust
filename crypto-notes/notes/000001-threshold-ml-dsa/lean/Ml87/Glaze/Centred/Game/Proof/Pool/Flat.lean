import Ml87.Glaze.Centred.Game.Proof.Pool.Plan
-- A copy of `Glaze.Centred.Game.Proof.Pool.Flat` at the constants of ML-DSA-87.
/-! # One host for all layers, and programs that pay -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical
open scoped ENNReal
variable {Γ : Setting} {α β σ : Type} (C : Finset (Party Γ.ρ))

/-- The coins over the base. -/
def lower (priv set split : Bool) := under (base C priv set) (coinLayer (R := Rest.Ans) C split)
/-- All layers below the caller. -/
def flat (Qa Qr : ℕ) (priv set split : Bool) : (x : Mid Γ) → Up Γ × CoinSt Γ × BaseSt Γ → PMF (x.Ans × Up Γ × CoinSt Γ × BaseSt Γ) :=
  under (lower C priv set split) (upper C Qa Qr)
theorem mean_run (Qa Qr : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : End Γ α → ℝ≥0∞) :
    mean (run C Qa Qr priv set split D) φ = mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) fun K =>
      mean (lawWith (flat C Qa Qr priv set split) D ({}, {}, { K := K }, {}, {})) fun r => φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [run, mean_bind]
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]; rfl

section Paid
variable {Q : Type} {R : Q → Type} {c : Q → ℕ}
theorem Paid.mono {p : Prog Q R α} {m n : ℕ} (h : Paid c p m) (le : m ≤ n) : Paid c p n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem Paid.bind {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (h : Paid c p m) (hf : ∀ a, Paid c (f a) n) :
    Paid c (p >>= f) (m + n) := by
  induction p generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left ..)
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => have := h.1; exact ⟨by omega, fun r => (ih r (h.2 r)).mono (by omega)⟩
/-- An invariant that reads the budget holds at the end. -/
theorem Paid.inv {h : (x : Q) → σ → PMF (R x × σ)} {Inv : ℕ → σ → Prop}
    (hi : ∀ x s n, c x ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - c x) r.2) {p : Prog Q R α} {n : ℕ} (hp : Paid c p n) {s : σ}
    (hs : Inv n s) : ∀ r ∈ (lawWith h p s).support, ∃ m, Inv m r.2 := by
  induction p generalizing s n with
  | ret a => intro r hr; exact ⟨n, by rwa [mem_lawWith_pure.1 hr]⟩
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp.2 y.1) (hi x s n hp.1 hs y hy) r hb
/-- A potential that reads the budget and falls in the mean bounds each value below it. -/
theorem Paid.potential {h : (x : Q) → σ → PMF (R x × σ)} {Inv : ℕ → σ → Prop} {Ψ : ℕ → σ → ℝ≥0∞} {φ : α × σ → ℝ≥0∞}
    (hi : ∀ x s n, c x ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - c x) r.2)
    (hh : ∀ x s n, c x ≤ n → Inv n s → mean (h x s) (fun r => Ψ (n - c x) r.2) ≤ Ψ n s) (fin : ∀ a n s, Inv n s → φ (a, s) ≤ Ψ n s)
    {p : Prog Q R α} {n : ℕ} (hp : Paid c p n) {s : σ} (hs : Inv n s) : mean (lawWith h p s) φ ≤ Ψ n s := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans (fin a n s hs)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hs)
  | ask x k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s n hp.1 hs r hr)).trans (hh x s n hp.1 hs))
end Paid

end Glaze.Game.Hybrid
