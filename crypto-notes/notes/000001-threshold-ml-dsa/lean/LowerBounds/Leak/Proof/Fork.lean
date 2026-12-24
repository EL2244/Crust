import LowerBounds.Leak.Proof.Engine
/-! # Two runs from one state

If one run strays from the most likely label with chance `V`, then two runs from the same state give different labels
with chance at least `V²`. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Common
open scoped ENNReal NNReal
variable {G O L α β : Type}

/-- 1 if the proposition holds, and else 0. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split_ifs <;> simp_all
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
theorem mean_le_one (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : mean p f ≤ 1 :=
  (mean_mono p fun a _ => h a).trans (mean_const p 1).le
theorem apply_true (p : PMF Prop) : p True = mean p ind := by
  unfold mean
  rw [tsum_eq_single True]
  · simp [ind]
  · intro P hP; have : ¬P := fun h => hP (eq_true h); simp [ind, this]

theorem sq_mean_le (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : mean p f ^ 2 ≤ mean p fun a => f a ^ 2 := by
  have hm : mean p f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one p h)
  have h1 : ∀ a, 2 * mean p f * f a ≤ mean p f ^ 2 + f a ^ 2 := fun a => by
    have ha : f a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h a)
    generalize mean p f = x at hm ⊢
    generalize f a = y at ha ⊢
    lift x to ℝ≥0 using hm
    lift y to ℝ≥0 using ha
    have : (2 * x * y : ℝ) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - y)]
    exact_mod_cast this
  have h2 := mean_mono p fun a _ => h1 a
  rw [mean_mul_left, mean_add, mean_const, mul_assoc, two_mul, ← sq] at h2
  exact (ENNReal.add_le_add_iff_left (ENNReal.pow_ne_top hm)).1 h2

theorem fork_one [Finite L] [Nonempty L] (p : PMF O) (ok : O → Prop) (lab : O → L) : ∃ f : L,
    mean p (fun o => ind (ok o ∧ lab o ≠ f)) ^ 2 ≤
      mean p fun o => mean p fun o' => ind (ok o ∧ ok o' ∧ lab o ≠ lab o') := by
  obtain ⟨f, hf⟩ := Finite.exists_max fun l : L => mean p fun o => ind (ok o ∧ lab o = l)
  refine ⟨f, ?_⟩
  have hs : ∀ l, mean p (fun o => ind (ok o ∧ lab o ≠ l)) + mean p (fun o => ind (ok o ∧ lab o = l)) =
      mean p fun o => ind (ok o) := fun l => by
    rw [← mean_add]; congr 1; funext o; by_cases a : ok o <;> by_cases b : lab o = l <;> simp [ind, a, b]
  have hN : ∀ l, mean p (fun o => ind (ok o ∧ lab o ≠ f)) ≤ mean p fun o => ind (ok o ∧ lab o ≠ l) := fun l =>
    (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one p fun _ => ind_le_one _))).1
      (((hs f).trans (hs l).symm).le.trans (add_le_add le_rfl (hf l)))
  rw [sq, ← mean_mul_right]
  refine mean_mono _ fun o _ => ?_
  by_cases a : ok o ∧ lab o ≠ f
  · rw [ind, if_pos a, one_mul]
    exact (hN (lab o)).trans (mean_mono _ fun o' _ => ind_mono fun x => ⟨a.1, x.1, x.2.symm⟩)
  · rw [ind, if_neg a, zero_mul]; exact zero_le

theorem fork [Finite L] [Nonempty L] (R : G → PMF O) (ok : G → O → Prop) (lab : G → O → L) : ∃ f : G → L, ∀ D : PMF G,
    mean D (fun g => mean (R g) fun o => ind (ok g o ∧ lab g o ≠ f g)) ^ 2 ≤
      mean D fun g => mean (R g) fun o => mean (R g) fun o' => ind (ok g o ∧ ok g o' ∧ lab g o ≠ lab g o') := by
  choose f hf using fun g => fork_one (R g) (ok g) (lab g)
  exact ⟨f, fun D => (sq_mean_le D fun g => mean_le_one _ fun _ => ind_le_one _).trans (mean_mono _ fun g _ => hf g)⟩

/-! ## Programs -/
variable {Q σ : Type} {R : Q → Type}

theorem lawWith_bind (h : (x : Q) → σ → PMF (R x × σ)) (f : α → Prog Q R β) : ∀ (p : Prog Q R α) (s : σ),
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2
  | .ret a, s => by change lawWith h (f a) s = _; simp [lawWith]
  | .draw p k, s => by
    change (p.bind fun b => lawWith h (k b >>= f) s) = _
    simp only [lawWith, PMF.bind_bind, lawWith_bind h f (k _)]
  | .ask x k, s => by
    change ((h x s).bind fun r => lawWith h (k r.1 >>= f) r.2) = _
    simp only [lawWith, PMF.bind_bind, lawWith_bind h f (k _)]
theorem lawWith_sample (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (s : σ) :
    lawWith h (sample p : Prog Q R α) s = p.bind fun b => .pure (b, s) := rfl
theorem lawWith_pure (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) :
    lawWith h (pure a : Prog Q R α) s = .pure (a, s) := rfl

/-- The distribution of the matrix and of the state before the challenge. -/
def before (W : World) (start : Rho × Mat → W.Prog G) : PMF ((Rho × Mat) × G) :=
  W.env.start.bind fun s => (lawWith W.env.answer W.matrix s).bind fun a =>
    (lawWith W.env.answer (start a.1) a.2).map fun g => (a.1, g.1)

theorem sq_toReal_le {a b c : ℝ≥0∞} (h : a ^ 2 ≤ b) (h' : b ≤ c) (hc : c ≤ 1) : a.toReal ^ 2 ≤ c.toReal := by
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hc) (h.trans h')

end LowerBounds.Leak
