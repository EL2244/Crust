import Common.Tools.Law
import Common.Tools.Mean
/-! A host that answers from a hidden table, against a host that draws each answer as it goes. The log of answers fixes a test
on tables, and each step compares means over the tables that pass it. -/
noncomputable section
namespace SeedEngine.Proof.Hidden
open Common Function Classical
open scoped ENNReal
variable {Q α W L D Y : Type} {R : Q → Type}

theorem mean_fibres (μ : PMF W) (φ : W → Y) (f : Y → W → ℝ≥0∞) :
    mean μ (fun w => f (φ w) w) = ∑' y, mean μ fun w => ind (φ w = y) * f y w := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (φ w) fun y hy => by simp [ind_neg (Ne.symm hy)]]
  simp

/-- On the tables that pass the test `K`, the value `φ` has the distribution `ν`. -/
def Shows (μ : PMF W) (K : W → Prop) (φ : W → Y) (ν : PMF Y) : Prop :=
  ∀ g : Y → ℝ≥0∞, mean μ (fun w => ind (K w) * g (φ w)) = mean μ (fun w => ind (K w)) * mean ν g

theorem Shows.map {μ : PMF W} {K : W → Prop} {φ : W → D} {ν : PMF D} (h : Shows μ K φ ν) (f : D → Y) :
    Shows μ K (fun w => f (φ w)) (ν.map f) := fun g => by rw [mean_map]; exact h fun d => g (f d)

/-- A value that the test fixes. -/
theorem shows_const {μ : PMF W} {K : W → Prop} {φ : W → Y} {y : Y} (e : ∀ w, K w → φ w = y) : Shows μ K φ (.pure y) := fun g => by
  rw [mean_pure, ← mean_mul_const]
  refine mean_congr _ fun w _ => ?_
  by_cases k : K w
  · rw [e w k]
  · simp [ind_neg k]

/-- A value that translations of the table move freely, while they keep the test, is uniform. -/
theorem shows_shift [Fintype W] [AddGroup W] [Fintype D] [AddGroup D] {K : W → Prop} {φ : W → D} (d : D → W)
    (keeps : ∀ δ w, K (w + d δ) ↔ K w) (moves : ∀ δ w, φ (w + d δ) = φ w + δ) : Shows (unif W) K φ (unif D) := fun g => by
  have one (δ : D) : mean (unif W) (fun w => ind (K w) * g (φ w)) = mean (unif W) fun w => ind (K w) * g (φ w + δ) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    simp only [Equiv.coe_addRight, keeps, moves]
  rw [← mean_const (unif D) (mean (unif W) fun w => ind (K w) * g (φ w)), mean_congr (unif D) fun δ _ => one δ, mean_comm,
    ← mean_mul_const]
  refine mean_congr _ fun w _ => ?_
  rw [mean_mul]
  exact congrArg _ (mean_unif_equiv (Equiv.addLeft (φ w)) g)

variable {μ : PMF W} {h : (x : Q) → W × L → PMF (R x × W × L)} {ans : (x : Q) → W → L → R x × L}
  {sim : (x : Q) → L → PMF (R x × L)} {K : L → W → Prop}

/-- If the test of the next log adds the answer to the test of this log, and each answer has the simulated distribution on the
tables that pass, then so has the result of a whole run. -/
theorem run (hh : ∀ x w s, h x (w, s) = .pure ((ans x w s).1, w, (ans x w s).2))
    (next : ∀ x s w w', K s w → (K (ans x w s).2 w' ↔ K s w' ∧ ans x w' s = ans x w s))
    (step : ∀ x s, Shows μ (K s) (ans x · s) (sim x s)) (g : α → ℝ≥0∞) (p : Prog Q R α) (s : L) :
    mean μ (fun w => ind (K s w) * mean (lawWith h p (w, s)) fun r => g r.1) =
      mean μ (fun w => ind (K s w)) * mean (lawWith sim p s) fun r => g r.1 := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, mean_mul_const]
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_mul p, ← mean_congr p fun b _ => ih b s, mean_comm]
    simp only [mean_mul]
  | ask x k ih =>
    simp only [lawWith, mean_bind, hh, mean_pure]
    rw [← step x s fun y => mean (lawWith sim (k y.1) y.2) fun r => g r.1,
      mean_fibres μ (ans x · s) fun y w => ind (K s w) * mean (lawWith h (k y.1) (w, y.2)) fun r => g r.1,
      mean_fibres μ (ans x · s) fun y w => ind (K s w) * mean (lawWith sim (k y.1) y.2) fun r => g r.1]
    refine tsum_congr fun y => ?_
    simp only [← mul_assoc, ← ind_and]
    by_cases e : ∃ w, K s w ∧ ans x w s = y
    · obtain ⟨w, kw, rfl⟩ := e
      simp only [and_comm (b := K s _), ← next x s w _ kw, mean_mul_const]
      exact ih _ _
    · have z (w : W) : ind (ans x w s = y ∧ K s w) = 0 := ind_neg fun c => e ⟨w, c.2, c.1⟩
      simp only [z, zero_mul]

/-- The same for environments, from a first log that all tables pass. -/
theorem law_eq (hh : ∀ x w s, h x (w, s) = .pure ((ans x w s).1, w, (ans x w s).2))
    (next : ∀ x s w w', K s w → (K (ans x w s).2 w' ↔ K s w' ∧ ans x w' s = ans x w s))
    (step : ∀ x s, Shows μ (K s) (ans x · s) (sim x s)) {s₀ : L} (first : ∀ w, K s₀ w) (p : Prog Q R α) :
    (Env.mk (W × L) (μ.map (·, s₀)) h).law p = (Env.mk L (.pure s₀) sim).law p := ext_mean fun g => by
  simpa only [Env.mean_law, mean_map, mean_pure, first, ind_true, one_mul, mean_const] using run hh next step g p s₀

theorem ask_eq (hh : ∀ x w s, h x (w, s) = .pure ((ans x w s).1, w, (ans x w s).2)) (x : Q) (k : R x → Prog Q R α) (w : W) (s : L) :
    lawWith h (.ask x k) (w, s) = lawWith h (k (ans x w s).1) (w, (ans x w s).2) := by
  rw [lawWith, hh, PMF.pure_bind]

/-- A program whose result is a function of the table. -/
theorem law_table {s₀ : L} {p : Prog Q R α} {φ : W → α} (e : ∀ w, (lawWith h p (w, s₀)).map Prod.fst = .pure (φ w)) :
    (Env.mk (W × L) (μ.map (·, s₀)) h).law p = μ.map φ := ext_mean fun g => by
  simp only [Env.law, mean_bind, mean_map μ, e, mean_pure]

end SeedEngine.Proof.Hidden
