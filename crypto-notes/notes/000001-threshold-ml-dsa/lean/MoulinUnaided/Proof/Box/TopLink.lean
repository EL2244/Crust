import Common.Hops.Proof.LawSim
import MoulinUnaided.Proof.Box.Base
open Common.Hop
noncomputable section
namespace MoulinUnaided.Box
open Classical Shared.Games Common Shared.Gauss
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

theorem val_le_one (h : (x : Q) → σ → PMF (R x × σ)) {fin : α → σ → ℝ≥0∞} (le : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) :
    val h fin p s ≤ 1 := val_le_falls (fun _ => 1) le (fun _ _ => (avg_const _ _).le) p s
theorem one_le_val {h : (x : Q) → τ → PMF (R x × τ)} {fin : α → τ → ℝ≥0∞} {Done : τ → Prop}
    (stays : ∀ x t, Done t → ∀ r ∈ (h x t).support, Done r.2) (last : ∀ a t, Done t → 1 ≤ fin a t) (p : Prog Q R α) :
    ∀ t, Done t → 1 ≤ val h fin p t := by
  induction p with
  | ret a => intro t e; rw [val_ret]; exact last a t e
  | draw q k ih => intro t e; rw [val_draw]; exact (avg_const q 1).ge.trans (mean_mono _ fun b _ => ih b t e)
  | ask x k ih =>
    intro t e; rw [val_ask]; exact (avg_const _ 1).ge.trans (mean_mono _ fun r hr => ih r.1 r.2 (stays x t e r hr))
theorem link {h : (x : Q) → σ → PMF (R x × σ)} {b b' : (x : Q) → τ → PMF (R x × τ)} {κ : τ → PMF σ} {Inv Done : τ → Prop}
    {bud : τ → ℕ} {c c' : Q → τ → ℕ} {u : ℝ≥0∞} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (le : ∀ a s, fin a s ≤ 1)
    (last : ∀ a t, Inv t → avg (κ t) (fin a) ≤ fin' a t)
    (couples : ∀ x t (F : R x × σ → ℝ≥0∞), Inv t → (∀ r, F r ≤ 1) →
      avg (κ t) (fun s => avg (h x s) F) ≤ avg (b x t) (fun r => avg (κ r.2) fun s => F (r.1, s)) + c x t * u)
    (keeps : ∀ x t, Inv t → avg (b x t) (fun r => if Inv r.2 then 0 else 1) ≤ c' x t * u)
    (pays : ∀ x t, Inv t → ∀ r ∈ (b x t).support, bud r.2 + c x t + c' x t ≤ bud t)
    (same : ∀ x t, Inv t → Done t ∨ b x t = b' x t) (won : ∀ (p : Prog Q R α) t, Done t → 1 ≤ val b' fin' p t)
    (p : Prog Q R α) : ∀ t, Inv t → avg (κ t) (val h fin p) ≤ val b' fin' p t + bud t * u := by
  induction p with
  | ret a => intro t e; rw [val_ret]; exact (mean_congr _ fun s _ => val_ret ..).trans_le ((last a t e).trans le_self_add)
  | draw q k ih =>
    intro t e
    rw [val_draw, ← avg_const q (bud t * u), ← mean_add]
    exact (mean_congr _ fun s _ => val_draw ..).trans_le ((mean_comm ..).trans_le (mean_mono _ fun x _ => ih x t e))
  | ask x k ih =>
    intro t e
    rcases same x t e with d | d
    · exact (mean_le _ fun s _ => val_le_one h le _ s).trans ((won _ t d).trans le_self_add)
    rw [val_ask, ← d]
    refine (mean_congr _ fun s _ => val_ask ..).trans_le ((couples x t _ e fun r => val_le_one h le _ _).trans ?_)
    have step : avg (b x t) (fun r => avg (κ r.2) fun s => val h fin (k r.1) s) ≤
        avg (b x t) (fun r => val b' fin' (k r.1) r.2 + bud r.2 * u) + c' x t * u := by
      refine le_trans ?_ (add_le_add_right (keeps x t e) _)
      rw [← mean_add]
      refine mean_mono _ fun r _ => ?_
      by_cases i : Inv r.2
      · exact (ih r.1 r.2 i).trans le_self_add
      · rw [if_neg i]; exact (mean_le _ fun s _ => val_le_one h le _ s).trans le_add_self
    refine (add_le_add_left step _).trans ?_
    rw [mean_add, add_assoc, add_assoc, ← avg_const (b x t) (c' x t * u + c x t * u), ← mean_add]
    refine add_le_add_right (mean_le _ fun r hr => ?_) _
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_left ?_ _
    exact_mod_cast (by have := pays x t e r hr; omega : bud r.2 + (c' x t + c x t) ≤ bud t)
end MoulinUnaided.Box
