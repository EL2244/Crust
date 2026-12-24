import Ml87.Glaze.Centred.Game.Proof.Pool.LateHop
import Ml87.Glaze.Centred.Game.Proof.Pool.LateCount
-- A copy of `Glaze.Centred.Game.Proof.Pool.Late` at the constants of ML-DSA-87.
/-! # The hop to late secrets -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ))
namespace Late

/-- The keys and the tosses, as a program on the secrets. -/
def apart (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → KeySt Γ × TossSt Γ →
    Prog (SecOp Γ) SecOp.Ans (Two (fun _ => Coin) Rest.Ans x × KeySt Γ × TossSt Γ)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (padHost C priv x s.1)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> sample (keyHost C priv x s.1)
  | .inr (.inr (.inl x)), s => (·, s) <$> call x
  | .inr (.inr (.inr x)), s => (fun r => (r.1, s.1, r.2)) <$> sample (tossHost set x s.2)
theorem mean_apart (priv set : Bool) {h : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)}
    {B : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Coin) Rest.Ans x × BaseSt Γ)}
    (own : ∀ x s, B (.inr (.inr (.inl x))) s = (h x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2))
    (e₁ : ∀ x, B (.inl x) = base C priv set (.inl x)) (e₂ : ∀ x, B (.inr (.inl x)) = base C priv set (.inr (.inl x)))
    (e₃ : ∀ x, B (.inr (.inr (.inr x))) = base C priv set (.inr (.inr (.inr x))))
    (p : Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) α) (s : BaseSt Γ) (φ : α × BaseSt Γ → ℝ≥0∞) :
    mean (lawWith B p s) φ = mean (lawWith h (p.serve (apart C priv set) (s.1, s.2.2)) s.2.1) fun r =>
      φ (r.1.1, r.1.2.1, r.2, r.1.2.2) := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under h (apart C priv set)) (fun u => (u.1.1, u.2, u.1.2)) (h' := B) _ p ((s.1, s.2.2), s.2.1),
    mean_map]
  rintro (x | x | x | x) u <;> refine ext_mean fun g => ?_ <;>
    simp only [under, apart, own, e₁, e₂, e₃, base, mean_map, mean_lawWith_map, mean_lawWith_sample, lawWith_call]
theorem paid_apart (priv set : Bool) (x : PadOp Γ ⊕ Rest Γ) (s) : Paid asks (apart C priv set x s) (weight 0 x) := by
  rcases x with x | x | x | x
  exacts [paid_map (paid_sample _ _), paid_map (paid_sample _ _), paid_map (paid_call (by cases x <;> simp [asks, weight, tests])),
    paid_map (paid_sample _ _)]
end Late
open Late

/-- **Late secrets.** A test that reads neither the names nor the table of the secrets gains at most `m / 2 ^ 256` from early secrets. -/
theorem late_mean (N : Γ.ρ.N < 64) (Qa Qr : ℕ) (priv set split : Bool) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ} (paid : Paid cost D m)
    {φ : End Γ α → ℝ≥0∞} (one : ∀ e, φ e ≤ 1) (blind : ∀ e, φ e.wiped = φ e) :
    mean (run C Qa Qr priv set split D) φ ≤ mean (lateRun C Qa Qr priv set split D) φ + m / 2 ^ 256 := by
  rw [run, lateRun, mean_bind, mean_bind, ← mean_add_const]
  refine mean_mono _ fun K _ => ?_
  rw [mean_apart C priv set (h := secHost) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    mean_apart C priv set (h := lateHost) (B := lateBase C priv set) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  have := late_alone (F := fun r => φ (r.1.1, r.1.2.1, { seen := r.2.1, made := r.2.2 }, r.1.2.2)) (fun _ => one _)
    (paid_serve (paid_apart C priv set) (paid_serve (paid_coin C split)
      (paid_serve (fun x s => paid_upper C N Qa Qr x s (.inr rfl)) paid {}) {}) ({ K := K }, {}))
  rw [div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · exact mean_congr _ fun r _ => (blind _).symm
  · congr 1; exact mean_congr _ fun r _ => blind (r.1.1, r.1.2.1, r.2, r.1.2.2)
theorem late_odds (N : Γ.ρ.N < 64) (Qa Qr : ℕ) (priv set split : Bool) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ} (paid : Paid cost D m)
    {E : End Γ α → Prop} (blind : ∀ e, E e.wiped ↔ E e) :
    odds (run C Qa Qr priv set split D) E ≤ odds (lateRun C Qa Qr priv set split D) E + m / 2 ^ 256 := by
  have := late_mean C N Qa Qr priv set split paid (φ := fun e => ind (E e)) (fun _ => ind_le_one _) fun e => ind_congr (blind e)
  simpa [odds] using toReal_le_add (mean_ind_ne_top _ _) (ENNReal.div_ne_top (by simp) (by simp)) this

end Glaze.Game.Hybrid
