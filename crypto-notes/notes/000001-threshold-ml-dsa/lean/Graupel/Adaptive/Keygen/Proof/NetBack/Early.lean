import Graupel.Adaptive.Keygen.Proof.NetBack.Ratio
/-! # A private table beside any host: draws that nobody reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Function Common
open scoped ENNReal
variable {Q Q' Z V α β σ μ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → μ → PMF (R x × μ)) (ν : PMF V)
abbrev beside := under g (keeps fun _ : Z => ν)
variable {g ν}
theorem beside_left (x) (τ : Tab fun _ : Z => V) (m) : beside g ν (.inl x) (τ, m) = (g x m).map fun r => (r.1, τ, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem beside_some {z v} {τ : Tab fun _ : Z => V} (e : τ z = some v) (m) : beside g ν (.inr z) (τ, m) = .pure (v, τ, m) := by
  simp only [under, keeps, e, lawWith_pure, PMF.pure_map]
theorem beside_none {z} {τ : Tab fun _ : Z => V} (e : τ z = none) (m) :
    beside g ν (.inr z) (τ, m) = ν.map fun v => (v, update τ z (some v), m) := by
  simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem early (p : Prog (Q ⊕ Z) (Two R fun _ => V) α) (z : Z) (τ : Tab fun _ : Z => V) (m : μ) (e : τ z = none) (φ : α → μ → ℝ≥0∞) :
    mean (lawWith (beside g ν) p (τ, m)) (fun r => φ r.1 r.2.2) =
      mean ν fun v => mean (lawWith (beside g ν) p (update τ z (some v), m)) fun r => φ r.1 r.2.2 := by
  induction p generalizing τ m with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw q k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b τ m e)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with x | y
    · simp only [beside_left, mean_map]; rw [mean_comm]; exact congrArg _ (funext fun r => ih r.1 τ r.2 e)
    by_cases q : y = z
    · subst q
      rw [beside_none e, mean_map]
      exact congrArg _ (funext fun v => by rw [beside_some (update_self ..), mean_pure])
    rcases u : τ y with _ | w
    · have u' (v) : update τ z (some v) y = none := (update_of_ne q ..).trans u
      simp only [beside_none u, beside_none (u' _), mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun w => (ih w _ m ((update_of_ne (Ne.symm q) ..).trans e)).trans ?_)
      simp only [update_comm q]
    · have u' (v) : update τ z (some v) y = some w := (update_of_ne q ..).trans u
      simp only [beside_some u, beside_some (u' _), mean_pure]
      exact ih w τ m e
/-- A host may draw one more entry after each answer. -/
theorem mean_more (k : (x : Q') → σ → Prog (Q ⊕ Z) (Two R fun _ => V) (R' x × σ)) (more : σ → Option Z) (p : Prog Q' R' α) (s : σ)
    (t : Tab (fun _ : Z => V) × μ) (φ : α × σ → μ → ℝ≥0∞) :
    mean (lawWith (beside g ν) (p.serve k s) t) (fun r => φ r.1 r.2.2) = mean (lawWith (beside g ν) (p.serve (fun x s => k x s >>= fun r =>
      (more r.2).elim (pure ()) (fun z => (fun _ => ()) <$> call (Sum.inr z)) >>= fun _ => pure r) s) t) fun r => φ r.1 r.2.2 := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, pure_bind]
    rw [mean_lawWith_seq, mean_lawWith_seq]
    refine congrArg _ (funext fun ⟨r, τ, m⟩ => (ih ..).trans ?_)
    dsimp only
    rcases more r.2 with _ | z
    · rfl
    rw [Option.elim_some, bind_map_left, mean_lawWith_seq, lawWith_call]
    rcases e : τ z with _ | v
    · rw [beside_none e, mean_map]; exact early _ z τ m e _
    · rw [beside_some e, mean_pure]
/-- A weight that no answer raises in the mean. -/
theorem mean_risk (H : (x : Q) → σ → PMF (R x × σ)) (w : σ → ℝ≥0∞) (step : ∀ x s, mean (H x s) (fun r => w r.2) ≤ w s) (p : Prog Q R α) (s : σ) :
    mean (lawWith H p s) (fun r => w r.2) ≤ w s := by
  induction p generalizing s with
  | ret a => exact (mean_pure ..).le
  | draw q k ih => exact (mean_bind ..).trans_le (mean_le _ fun b _ => ih b s)
  | ask x k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans (step x s))
end Graupel.Adaptive.Keygen.NetBack
