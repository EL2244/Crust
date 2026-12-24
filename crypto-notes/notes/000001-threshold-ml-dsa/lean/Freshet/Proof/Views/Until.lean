import Common.Tools.Law
import Common.Tools.Coupled
/-! # Two tools for runs: a draw made early, and a run that follows another until a flag

* `lawWith_early`: a host that draws a value at one step of the run may instead find it drawn before the run, if no step
  before it reads it and every step after it reads it from the state.
* `mean_lawWith_follow`: a host whose answers, on the outcomes that leave its flag down, are at most those of a second
  host on the image of its state under a map. Then the runs compare the same way, for tests of the end weighted by the
  flag being down. This is identical until bad with the flag on the first host's side, so that its chance is the one
  to bound. -/
noncomputable section
namespace Freshet.Tools
open Common Classical
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-- **A draw made early.** -/
theorem lawWith_early (μ : PMF β) {h : (x : Q) → σ → PMF (R x × σ)} {h' : β → (x : Q) → σ → PMF (R x × σ)}
    (Fresh : σ → Prop)
    (hstep : ∀ x s, Fresh s → (∀ b, h' b x s = h x s) ∨
      (h x s = μ.bind (fun b => h' b x s) ∧ ∀ b, ∀ r ∈ (h' b x s).support, ¬ Fresh r.2))
    (hlate : ∀ b x s, ¬ Fresh s → h' b x s = h x s)
    (hstay : ∀ x s, ¬ Fresh s → ∀ r ∈ (h x s).support, ¬ Fresh r.2)
    (p : Prog Q R α) (s : σ) (hs : Fresh s) : lawWith h p s = μ.bind fun b => lawWith (h' b) p s := by
  have late : ∀ b (p : Prog Q R α) s, ¬ Fresh s → lawWith h p s = lawWith (h' b) p s := fun b p s hs =>
    lawWith_congr (Inv := fun s => ¬ Fresh s) (fun x s hs => (hlate b x s hs).symm) hstay p hs
  induction p generalizing s with
  | ret a => exact (PMF.bind_const μ _).symm
  | draw l k ih =>
    show l.bind (fun c => lawWith h (k c) s) = μ.bind fun b => l.bind fun c => lawWith (h' b) (k c) s
    rw [PMF.bind_comm μ l]; exact congrArg l.bind (funext fun c => ih c s hs)
  | ask x k ih =>
    show (h x s).bind (fun r => lawWith h (k r.1) r.2) = μ.bind fun b => (h' b x s).bind fun r => lawWith (h' b) (k r.1) r.2
    rcases hstep x s hs with e | ⟨e, hf⟩
    · have inner : ∀ r ∈ (h x s).support, lawWith h (k r.1) r.2 = μ.bind fun b => lawWith (h' b) (k r.1) r.2 :=
        fun r _ => by
          by_cases hr : Fresh r.2
          · exact ih r.1 r.2 hr
          · rw [← PMF.bind_const μ (lawWith h (k r.1) r.2)]
            exact congrArg μ.bind (funext fun b => late b _ _ hr)
      rw [bind_congr_support (h x s) inner, PMF.bind_comm]
      exact congrArg μ.bind (funext fun b => by rw [e b])
    · rw [e, PMF.bind_bind]
      exact congrArg μ.bind (funext fun b => bind_congr_support _ fun r hr => late b _ _ (hf b r hr))

/-- **Following a second host until a flag.** -/
theorem mean_lawWith_follow {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    (Bad : σ → Prop)
    (step : ∀ x s, ¬ Bad s → ∀ F : R x × τ → ℝ≥0∞,
      mean (h x s) (fun r => ind (¬ Bad r.2) * F (r.1, abs r.2)) ≤ mean (h' x (abs s)) F)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (p : Prog Q R α) (s : σ) (G : α × τ → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => ind (¬ Bad r.2) * G (r.1, abs r.2)) ≤ mean (lawWith h' p (abs s)) G := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact mul_le_of_le_one_left' (ind_le_one _)
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    exact mean_mono l fun c _ => ih c s
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hs : Bad s
    · refine (mean_le _ fun r hr => mean_le _ fun r' hr' => ?_).trans zero_le
      have := lawWith_inv (Inv := Bad) stays (k r.1) (stays x s hs r hr) r' hr'
      simp [ind, this]
    · have inner : ∀ r ∈ (h x s).support, mean (lawWith h (k r.1) r.2) (fun r' => ind (¬ Bad r'.2) * G (r'.1, abs r'.2)) ≤
          ind (¬ Bad r.2) * mean (lawWith h' (k r.1) (abs r.2)) G := fun r _ => by
        by_cases hr : Bad r.2
        · refine (mean_le _ fun r' hr' => ?_).trans zero_le
          have := lawWith_inv (Inv := Bad) stays (k r.1) hr r' hr'
          simp [ind, this]
        · simp only [ind, hr, not_false_eq_true, if_true, one_mul]; exact ih r.1 r.2
      exact (mean_mono _ inner).trans (step x s hs fun y => mean (lawWith h' (k y.1) y.2) G)

/-- **Following a second host until a flag, on the states of an invariant.** -/
theorem mean_lawWith_follow_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    (Bad Inv : σ → Prop)
    (step : ∀ x s, Inv s → ¬ Bad s → ∀ F : R x × τ → ℝ≥0∞,
      mean (h x s) (fun r => ind (¬ Bad r.2) * F (r.1, abs r.2)) ≤ mean (h' x (abs s)) F)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (keeps : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (p : Prog Q R α) (s : σ) (hs : Inv s) (G : α × τ → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => ind (¬ Bad r.2) * G (r.1, abs r.2)) ≤ mean (lawWith h' p (abs s)) G := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact mul_le_of_le_one_left' (ind_le_one _)
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    exact mean_mono l fun c _ => ih c s hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hb : Bad s
    · refine (mean_le _ fun r hr => mean_le _ fun r' hr' => ?_).trans zero_le
      have := lawWith_inv (Inv := Bad) stays (k r.1) (stays x s hb r hr) r' hr'
      simp [ind, this]
    · have inner : ∀ r ∈ (h x s).support, mean (lawWith h (k r.1) r.2) (fun r' => ind (¬ Bad r'.2) * G (r'.1, abs r'.2)) ≤
          ind (¬ Bad r.2) * mean (lawWith h' (k r.1) (abs r.2)) G := fun r hr => by
        by_cases hr' : Bad r.2
        · refine (mean_le _ fun r' hr'' => ?_).trans zero_le
          have := lawWith_inv (Inv := Bad) stays (k r.1) hr' r' hr''
          simp [ind, this]
        · simp only [ind, hr', not_false_eq_true, if_true, one_mul]; exact ih r.1 r.2 (keeps x s hs r hr)
      exact (mean_mono _ inner).trans (step x s hs hb fun y => mean (lawWith h' (k y.1) y.2) G)
end Freshet.Tools
