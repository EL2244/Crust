import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Dual.Defs
/-! Laws on finite types, means, kernels (functions into Law); the laws of step3 and the bias. -/
open Finset
noncomputable section
namespace MaskShift
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  one : ∑ a, w a = 1
/-- indicator -/
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem sum_ind {α : Type} [Fintype α] (a : α) (f : α → ℝ) : ∑ b, ind (a = b) * f b = f a := by
  rw [sum_eq_single a (fun b _ h => by rw [ind_neg (Ne.symm h), zero_mul]) (by simp), ind_pos rfl, one_mul]
namespace Law
variable {α β : Type} [Fintype α] [Fintype β] (L : Law α) (f g : α → ℝ)
def E : ℝ := ∑ a, L.w a * f a
def Pr (p : α → Prop) : ℝ := L.E fun a => ind (p a)
def unif (α : Type) [Fintype α] [Nonempty α] : Law α := ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp⟩
def pure (a : α) : Law α := ⟨fun b => ind (a = b), fun _ => ind_nn _, by simpa using sum_ind a fun _ => 1⟩
def bind (k : α → Law β) : Law β := ⟨fun b => ∑ a, L.w a * (k a).w b, fun b => sum_nonneg fun a _ => mul_nonneg (L.nn a) ((k a).nn b), by
  rw [sum_comm]; simp only [← mul_sum, Law.one, mul_one]⟩
def map (h : α → β) : Law β := L.bind fun a => pure (h a)
theorem E_unif [Nonempty α] : (unif α).E f = (∑ a, f a) / Fintype.card α := by simp only [E, unif, ← mul_sum]; ring
@[simp] theorem E_pure (a : α) : (pure a).E f = f a := sum_ind a f
@[simp] theorem E_bind (k : α → Law β) (h : β → ℝ) : (L.bind k).E h = L.E fun a => (k a).E h := by
  simp only [E, bind, sum_mul, mul_sum, mul_assoc]; exact sum_comm
@[simp] theorem E_map (k : α → β) (h : β → ℝ) : (L.map k).E h = L.E fun a => h (k a) := by simp [map]
@[simp] theorem E_const (c : ℝ) : L.E (fun _ => c) = c := by simp only [E, ← sum_mul, L.one, one_mul]
theorem E_add : L.E (fun a => f a + g a) = L.E f + L.E g := by simp only [E, mul_add, sum_add_distrib]
theorem E_sub : L.E (fun a => f a - g a) = L.E f - L.E g := by simp only [E, mul_sub, sum_sub_distrib]
theorem E_mul (c : ℝ) : L.E (fun a => c * f a) = c * L.E f := by simp only [E, mul_sum, mul_left_comm]
theorem E_mul' (c : ℝ) : L.E (fun a => f a * c) = L.E f * c := by simp only [E, sum_mul, mul_assoc]
theorem E_sum {ι} (s : Finset ι) (h : ι → α → ℝ) : L.E (fun a => ∑ i ∈ s, h i a) = ∑ i ∈ s, L.E (h i) := by simp only [E, mul_sum]; exact sum_comm
theorem E_comm (M : Law β) (h : α → β → ℝ) : L.E (fun a => M.E (h a)) = M.E fun b => L.E (h · b) := by
  simp only [E, mul_sum, mul_left_comm (L.w _)]; exact sum_comm
variable {f g}
theorem E_mono (h : ∀ a, f a ≤ g a) : L.E f ≤ L.E g := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (L.nn a)
theorem E_le {c} (h : ∀ a, f a ≤ c) : L.E f ≤ c := (L.E_mono h).trans_eq (L.E_const c)
theorem le_E {c} (h : ∀ a, c ≤ f a) : c ≤ L.E f := (L.E_const c).symm.trans_le (L.E_mono h)
variable (f g)
/-- Cauchy-Schwarz -/
theorem E_cs : (L.E fun a => f a * g a) ^ 2 ≤ (L.E fun a => f a ^ 2) * L.E fun a => g a ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => mul_nonneg (L.nn a) (sq_nonneg _)) (fun a _ => mul_nonneg (L.nn a) (sq_nonneg _)) fun a _ => le_of_eq (by ring)
theorem E_sq : L.E f ^ 2 ≤ L.E fun a => f a ^ 2 := by simpa using L.E_cs f fun _ => 1
theorem unif_equiv [Nonempty α] (e : α ≃ α) : (unif α).E (fun a => f (e a)) = (unif α).E f := by rw [E_unif, E_unif, e.sum_comp]
end Law
open Law
variable (F : Type) [Field F] {G G' M : Type} [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [Fintype G] [Fintype G'] [Fintype M]
/-- a need: the queries f0 + G0 -/
structure Need (G : Type) [AddCommGroup G] [Module F G] where
  f0 : G
  G0 : Submodule F G
variable {F} (n : Need F G) (ρ : Law G') (Lm : G' → M →ₗ[F] G)
instance : Fintype n.G0 := Fintype.ofFinite _
/-- the law of (r', delta) given the mask r; rho: the law of r'; Lm r' mu = L_mu r' -/
def real (r : G) : Law (G' × G) := ρ.bind fun r' => (unif n.G0).bind fun f => (unif M).map fun μ => (r', n.f0 + f - r - Lm r' μ)
def ideal (G : Type) [AddCommGroup G] [Fintype G] : Law (G' × G) := ρ.bind fun r' => (unif G).map (r', ·)
/-- bias at most lambda, l2 = lambda^2 -/
def Bias (l2 : ℝ) : Prop := ∀ z : Module.Dual F G, z ≠ 0 → (∀ g ∈ n.G0, z g = 0) → ρ.Pr (fun r' => ∀ μ, z (Lm r' μ) = 0) ≤ l2
/-- the conclusion of small-bias masking -/
def Masks (l2 : ℝ) : Prop := ∀ φ : G' × G → ℝ, (unif G).E (fun r => ((real n ρ Lm r).E φ - (ideal ρ G).E φ) ^ 2) ≤ l2 * (ideal ρ G).E fun v => φ v ^ 2
end MaskShift
