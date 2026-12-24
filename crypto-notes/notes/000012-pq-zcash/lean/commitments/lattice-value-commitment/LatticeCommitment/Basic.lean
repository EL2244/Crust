import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Finite discrete probability: uniform random variables, laws, statistical distance. -/
open Finset BigOperators

namespace FiniteLaw

/-- f is uniformly distributed on V when ω is uniform on Ω (test-function form). -/
def IsUnif {Ω V : Type*} [Fintype Ω] [Fintype V] (f : Ω → V) : Prop :=
  ∀ g : V → ℝ, 𝔼 ω, g (f ω) = 𝔼 v, g v

/-- A probability vector on a finite type. -/
structure IsDist {X : Type*} [Fintype X] (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x, p x = 1

/-- Statistical (total variation) distance. -/
noncomputable def SD {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := (1/2) * ∑ x, |p x - q x|

/-- Push-forward of the weight μ along f. -/
noncomputable def law {Ω X : Type*} [Fintype Ω] [DecidableEq X] (μ : Ω → ℝ) (f : Ω → X) (x : X) : ℝ :=
  ∑ ω, if f ω = x then μ ω else 0

/-- Uniform weight. -/
noncomputable def unif (X : Type*) [Fintype X] : X → ℝ := fun _ => 1 / Fintype.card X

variable {Ω V W : Type*} [Fintype Ω] [Fintype V] [Fintype W]

theorem expect_eq (g : Ω → ℝ) : 𝔼 ω, g ω = (∑ ω, g ω) / Fintype.card Ω := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]

theorem unif_isDist [Nonempty V] : IsDist (unif V) := by
  refine ⟨fun _ => by unfold unif; positivity, ?_⟩
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [unif]

theorem sum_law_mul [DecidableEq V] (μ : Ω → ℝ) (f : Ω → V) (g : V → ℝ) :
    ∑ v, law μ f v * g v = ∑ ω, μ ω * g (f ω) := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

theorem law_isDist [DecidableEq V] {μ : Ω → ℝ} (h : IsDist μ) (f : Ω → V) : IsDist (law μ f) := by
  refine ⟨fun v => Finset.sum_nonneg fun ω _ => ?_, ?_⟩
  · split_ifs; exacts [h.nonneg ω, le_rfl]
  · have := sum_law_mul μ f (fun _ => 1)
    simpa [h.sum_one] using this

/-- The test-function definition is the usual one: the law of f is the uniform law. -/
theorem isUnif_iff_law [DecidableEq V] (f : Ω → V) :
    IsUnif f ↔ law (unif Ω) f = unif V := by
  constructor
  · intro h
    funext v
    have := h (fun x => if x = v then 1 else 0)
    rw [expect_eq, expect_eq] at this
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    simp only [law, unif]
    rw [← this, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  · intro h g
    have := sum_law_mul (unif Ω) f g
    rw [h] at this
    rw [expect_eq, expect_eq, Finset.sum_div, Finset.sum_div]
    simp only [unif] at this
    simpa [div_eq_inv_mul] using this.symm

theorem IsUnif.of_bijective {f : Ω → V} (hf : Function.Bijective f) : IsUnif f := fun _ =>
  Fintype.expect_bijective f hf _ _ (fun _ => rfl)

theorem IsUnif.comp {f : Ω → V} {e : V → W} (hf : IsUnif f) (he : IsUnif e) : IsUnif (e ∘ f) :=
  fun g => (hf (fun v => g (e v))).trans (he g)

theorem isUnif_fst [Nonempty W] : IsUnif (Prod.fst : V × W → V) := fun g => by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

theorem isUnif_snd [Nonempty V] : IsUnif (Prod.snd : V × W → W) := fun g => by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- A surjective homomorphism of finite additive groups maps uniform to uniform. -/
theorem IsUnif.of_surjective_hom {A B : Type*} [Fintype A] [Fintype B] [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f) : IsUnif f := by
  intro g
  choose s hs using hf
  have h1 : ∀ b : B, 𝔼 a, g (f a) = 𝔼 a, g (f a + b) := fun b =>
    (Fintype.expect_equiv (Equiv.addRight (s b)) _ _ (fun a => by simp [hs])).symm
  have h2 : ∀ a : A, 𝔼 b, g (f a + b) = 𝔼 b, g b := fun a =>
    Fintype.expect_equiv (Equiv.addLeft (f a)) _ _ (fun b => by simp)
  calc 𝔼 a, g (f a) = 𝔼 _b : B, 𝔼 a, g (f a) := by simp
    _ = 𝔼 b : B, 𝔼 a, g (f a + b) := Finset.expect_congr rfl fun b _ => h1 b
    _ = 𝔼 a, 𝔼 b : B, g (f a + b) := Finset.expect_comm _ _ _
    _ = 𝔼 _a : A, 𝔼 b, g b := Finset.expect_congr rfl fun a _ => h2 a
    _ = _ := by simp

theorem SD_nonneg (p q : V → ℝ) : 0 ≤ SD p q := by unfold SD; positivity

/-- SD bounds the advantage of every (randomised) distinguisher with acceptance probability g. -/
theorem advantage_le_SD {p q : V → ℝ} (hp : IsDist p) (hq : IsDist q) (g : V → ℝ)
    (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1) :
    ∑ v, p v * g v - ∑ v, q v * g v ≤ SD p q := by
  have : ∑ v, p v * g v - ∑ v, q v * g v = ∑ v, (p v - q v) * (g v - 1/2) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_one, hq.sum_one]
    ring
  rw [this, SD, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have := h0 v; have := h1 v
  rcases le_total 0 (p v - q v) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

#print axioms isUnif_iff_law
#print axioms IsUnif.of_surjective_hom
#print axioms advantage_le_SD
end FiniteLaw
