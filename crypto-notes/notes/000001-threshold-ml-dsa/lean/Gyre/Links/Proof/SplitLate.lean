import Gyre.Links.Proof.SplitTools
/-! # Secrets that are read once may be drawn at the start -/
noncomputable section
namespace Gyre.Links
open Common Classical Function
open scoped ENNReal
variable {Q α σ ι K : Type} {R : Q → Type}
variable (h' : (ι → K) → (x : Q) → σ → PMF (R x × σ)) (U : σ → Set ι)

theorem spent_eq (keep : ∀ κ x s, ∀ r ∈ (h' κ x s).support, U s ⊆ U r.2)
    (off : ∀ κ κ' x s, (∀ i ∉ U s, κ i = κ' i) → h' κ x s = h' κ' x s) {κ κ' : ι → K} (p : Prog Q R α) (s : σ)
    (e : ∀ i ∉ U s, κ i = κ' i) : lawWith (h' κ) p s = lawWith (h' κ') p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, ih _ s e]
  | ask x k ih =>
    simp only [lawWith, ← off κ κ' x s e]
    refine ext_mean fun g => ?_
    simp only [mean_bind]
    exact mean_congr _ fun r hr => by rw [ih r.1 r.2 fun i hi => e i fun h => hi (keep κ x s r hr h)]
/-- The host `h` draws afresh what `h' κ` reads from `κ`, at places that are spent afterwards. -/
theorem drawn_late [Fintype (ι → K)] [Nonempty K] (h : (x : Q) → σ → PMF (R x × σ)) (keep : ∀ κ x s, ∀ r ∈ (h' κ x s).support, U s ⊆ U r.2)
    (off : ∀ κ κ' x s, (∀ i ∉ U s, κ i = κ' i) → h' κ x s = h' κ' x s)
    (reads : ∀ κ κ' x s r, (∀ i ∈ U r.2, κ i = κ' i) → h' κ x s r = h' κ' x s r)
    (mix : ∀ x s, h x s = (unif (ι → K)).bind fun κ => h' κ x s) (F : α × σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    mean (lawWith h p s) F = mean (unif (ι → K)) fun κ => mean (lawWith (h' κ) p s) F := by
  induction p generalizing s with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind, ih]; rw [mean_comm]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih, mix]
    let G (κ : ι → K) (r : R x × σ) := mean (lawWith (h' κ) (k r.1) r.2) F
    have key (r : R x × σ) : mean (unif (ι → K)) (fun κ => h' κ x s r * G κ r) =
        mean (unif (ι → K)) fun κ => h' κ x s r * mean (unif (ι → K)) fun b => G b r := by
      rw [mean_piecewise (U r.2)]
      refine mean_congr _ fun a _ => ?_
      rw [← mean_mul]
      refine mean_congr _ fun b _ => ?_
      rw [reads _ a x s r fun i hi => by simp [hi]]
      simp only [G]
      rw [spent_eq h' U keep off (κ' := b) (k r.1) r.2 fun i hi => by simp [hi]]
    show mean _ (fun κ => mean (h' κ x s) fun r => mean _ fun b => G b r) = mean _ fun κ => mean (h' κ x s) (G κ)
    calc _ = ∑' r, mean (unif (ι → K)) fun κ => h' κ x s r * mean (unif (ι → K)) fun b => G b r := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ = ∑' r, mean (unif (ι → K)) fun κ => h' κ x s r * G κ r := tsum_congr fun r => (key r).symm
      _ = _ := by simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
end Gyre.Links
