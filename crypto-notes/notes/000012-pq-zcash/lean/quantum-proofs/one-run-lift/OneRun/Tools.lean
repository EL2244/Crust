import QuantumRewinding.OperatorTools
/-! Small facts about programs. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

variable {E F G α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The program p with its output passed through g. -/
def relabel (p : Prog E F α) (g : α → β) : Prog E F β := { H := p.H, out := fun h => g (p.out h), K := p.K }

@[simp] theorem ex_relabel (p : Prog E F α) (g : α → β) (f : β → F → ℝ) (ψ : E) :
    (relabel p g).ex f ψ = p.ex (fun a => f (g a)) ψ := rfl
theorem wt_relabel (p : Prog E F α) (g : α → β) (ψ : E) : (relabel p g).wt ψ = p.wt ψ := rfl

/-- The mean of f on the output, weighted by the squared norm of ψ. -/
def mean (p : Prog E F α) (f : α → ℝ) (ψ : E) : ℝ := p.ex (fun a x => ‖x‖ ^ 2 * f a) ψ

theorem pr_eq (p : Prog E F α) (P : α → Prop) (ψ : E) : p.pr P ψ = mean p (fun a => if P a then 1 else 0) ψ := by
  unfold Prog.pr mean; congr 1; ext a x; by_cases h : P a <;> simp [h]
theorem wt_eq (p : Prog E F α) (ψ : E) : p.wt ψ = mean p (fun _ => 1) ψ := by simp [Prog.wt, mean]
theorem mean_smul (p : Prog E F α) (f : α → ℝ) (c : ℝ) (ψ : E) : mean p f ((c : ℂ) • ψ) = c ^ 2 * mean p f ψ := by
  simp only [mean, Prog.ex, map_smul, Finset.mul_sum, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_assoc]
theorem mean_zero (p : Prog E F α) (f : α → ℝ) : mean p f 0 = 0 := by simp [mean, Prog.ex]
theorem mean_bind (p : Prog E F α) (g : α → Prog F G β) (f : β → ℝ) (ψ : E) :
    mean (p.bind g) f ψ = p.ex (fun a x => mean (g a) f x) ψ := Fintype.sum_sigma _
theorem mean_one (a : α) (f : α → ℝ) (ψ : E) : mean (Prog.one a (1 : E →ₗ[ℂ] E)) f ψ = ‖ψ‖ ^ 2 * f a :=
  Fintype.sum_unique (ι := Unit) (fun _ => ‖ψ‖ ^ 2 * f a)
theorem mean_relabel (p : Prog E F α) (g : α → β) (f : β → ℝ) (ψ : E) :
    mean (relabel p g) f ψ = mean p (fun a => f (g a)) ψ := rfl

end OneRun
