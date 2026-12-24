import MaskShift.Main
/-! The named programs as call trees with their counts; the product family keeps the bias. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MaskShift
open Law
/-- m is read by st only, r by law only, s by nothing -/
inductive Pg (St V J T : Type) | ret (b : Bool) | coin (k : Bool → Pg St V J T) | st (k : St → Pg St V J T) | law (c : Bool) (σ : St) (k : V → Pg St V J T)
  | name (σ : St) (v : V) (k : J × T → Pg St V J T) | fin (t : T) (b : Bool) (k : Bool → Pg St V J T)
variable {Mg S R St V J T : Type} [Fintype Mg] [Fintype S] [Fintype R] [Nonempty R] [Fintype St] [Fintype V] [Fintype J] [DecidableEq J] [Fintype T]
  (X : Late Mg S R St V J T) (m : Mg) (r : R)
def Pg.den : Pg St V J T → Law Bool
  | ret b => .pure b | coin k => (unif Bool).bind fun a => (k a).den | st k => (X.st m).bind fun a => (k a).den
  | law c σ k => (X.law c σ r).bind fun a => (k a).den | name σ v k => (X.name σ v).bind fun a => (k a).den | fin t b k => (X.fin t b).bind fun a => (k a).den
/-- at most a calls of st, b of a law, c of name, d of fin, on every path -/
def Pg.Le : Pg St V J T → ℕ → ℕ → ℕ → ℕ → Prop
  | ret _, _, _, _, _ => True | coin k, a, b, c, d => ∀ x, (k x).Le a b c d | st k, a, b, c, d => 0 < a ∧ ∀ x, (k x).Le (a - 1) b c d
  | law _ _ k, a, b, c, d => 0 < b ∧ ∀ x, (k x).Le a (b - 1) c d | name _ _ k, a, b, c, d => 0 < c ∧ ∀ x, (k x).Le a b (c - 1) d
  | fin _ _ k, a, b, c, d => 0 < d ∧ ∀ x, (k x).Le a b c (d - 1)
def pOne (c : Bool) : Pg St V J T := .st fun σ => .law c σ fun v => .name σ v fun y => .fin y.2 false .ret
def pStar (c : Bool) : Pg St V J T := .st fun σ => .law false σ fun v => .name σ v fun u => .law c σ fun v => .name σ v fun y => .fin y.2 (y.1 = u.1) .ret
def pHalf (σ : St) (k : J × Bool × Bool → Pg St V J T) : Pg St V J T :=
  .coin fun c => .law c σ fun v => .name σ v fun y => .fin y.2 true fun a => .fin y.2 false fun b => k (y.1, a != b, a == c)
def pTwo : Pg St V J T := .st fun σ => pHalf σ fun u => pHalf σ fun w => if u.1 = w.1 ∧ u.2.1 ∧ w.2.1 then .ret (u.2.2 == w.2.2) else .coin .ret
theorem counts (c) : (((pOne c).den X m r).p = (X.dOne c m r).p ∧ (pOne c : Pg St V J T).Le 1 1 1 1) ∧ (((pStar c).den X m r).p = (X.dStar c m r).p ∧ (pStar c : Pg St V J T).Le 1 2 2 1) ∧
    (pTwo.den X m r).p = (X.dTwo m r).p ∧ (pTwo : Pg St V J T).Le 1 2 2 4 := by
  refine ⟨⟨by simp [pOne, Pg.den, Late.dOne, Late.guess, Law.p], by simp [pOne, Pg.Le]⟩, ⟨by simp [pStar, Pg.den, Late.dStar, Late.play, Late.guess, Law.p], by simp [pStar, Pg.Le]⟩, ?_, ?_⟩
  · simp only [pTwo, pHalf, Pg.den, Late.dTwo, Late.half, Late.guess, Law.p, E_bind, E_map, apply_ite (Pg.den X m r), apply_ite (Law.E · fun b : Bool => (b.toNat : ℝ)), E_pure]
  · simp [pTwo, pHalf, Pg.Le, apply_ite (Pg.Le · 0 0 0 0)]
/-- tables i under one secret: any joint law of the r'_i whose marginals have bias l2 -/
theorem bias_pi {F ι G G' M : Type} [Field F] [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [Fintype G'] (n : ι → Need F G) (ρ : Law (ι → G'))
    (Lm : ι → G' → M →ₗ[F] G) {l2} (h : ∀ i, Bias (n i) (ρ.map (· i)) (Lm i) l2) :
    Bias ⟨fun i => (n i).f0, .pi .univ fun i => (n i).G0⟩ ρ (fun x => LinearMap.pi fun i => Lm i (x i) ∘ₗ .proj i) l2 := fun z nz k => by
  obtain ⟨i, e⟩ : ∃ i, z ∘ₗ LinearMap.single F (fun _ => G) i ≠ 0 := by by_contra! q; exact nz (LinearMap.pi_ext' fun i => by rw [q i]; rfl)
  refine le_trans ?_ (h i _ e fun g u => k _ fun j _ => by by_cases q : j = i; subst q; simpa using u; simp [q])
  rw [Pr, Pr, E_map]; refine E_mono _ fun x => ?_
  by_cases q : ∀ μ, z ((LinearMap.pi fun i => Lm i (x i) ∘ₗ .proj i) μ) = 0
  · rw [ind_pos q, ind_pos fun μ => by rw [← q (Pi.single i μ)]; exact congrArg z (funext fun j => by by_cases q : j = i; subst q; simp; simp [q])]
  · rw [ind_neg q]; exact ind_nn _
end MaskShift
#print axioms MaskShift.counts
#print axioms MaskShift.bias_pi
