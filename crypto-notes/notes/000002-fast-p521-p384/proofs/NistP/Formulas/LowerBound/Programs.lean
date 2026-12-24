import NistP.Formulas.Slp
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Counting products: the model of computation

A program without division works in a commutative algebra over a field `K`. It starts from the
space `V₀` of values that are free (linear combinations of `1` and the inputs). A step multiplies
two known values; everything that is a linear combination, with arbitrary coefficients in `K`,
of known values is known. So additions and multiplications by constants are free, a square counts
as a product, and factors may be inhomogeneous and of any degree. This is the division-free
form of Ostrowski's non-scalar model (see Bürgisser, Clausen, Shokrollahi, *Algebraic Complexity Theory*, chapter 4).
-/
namespace NistP.LowerBound

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-- `Reach V₀ k V`: `V` is the space of values known after some program of `k` products
that starts from `V₀`. -/
inductive Reach (V₀ : Submodule K A) : ℕ → Submodule K A → Prop
  | base : Reach V₀ 0 V₀
  | step {k : ℕ} {V : Submodule K A} {f g : A} :
      Reach V₀ k V → f ∈ V → g ∈ V → Reach V₀ (k + 1) (V ⊔ Submodule.span K {f * g})

theorem mem_step {V : Submodule K A} {w x : A} :
    x ∈ V ⊔ Submodule.span K {w} ↔ ∃ c : K, ∃ v ∈ V, x = c • w + v := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨c, v, hv, add_comm _ _⟩
  · rintro ⟨c, v, hv, rfl⟩
    exact ⟨v, hv, c • w, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, add_comm _ _⟩

namespace Reach
variable {V₀ V : Submodule K A} {k : ℕ}

theorem base_le (h : Reach V₀ k V) : V₀ ≤ V := by
  induction h with
  | base => exact le_rfl
  | step _ _ _ ih => exact ih.trans le_sup_left

theorem zero_inv (h : Reach V₀ 0 V) : V = V₀ := by cases h; rfl

theorem succ_inv (h : Reach V₀ (k + 1) V) :
    ∃ W f g, Reach V₀ k W ∧ f ∈ W ∧ g ∈ W ∧ V = W ⊔ Submodule.span K {f * g} := by
  cases h with
  | step h hf hg => exact ⟨_, _, _, h, hf, hg, rfl⟩

/-- Useless products may be appended. -/
theorem pad (h : Reach V₀ k V) {j : ℕ} (hj : k ≤ j) : ∃ W, Reach V₀ j W ∧ V ≤ W := by
  induction hj with
  | refl => exact ⟨V, h, le_rfl⟩
  | step _ ih =>
    obtain ⟨W, hW, hle⟩ := ih
    exact ⟨_, hW.step W.zero_mem W.zero_mem, hle.trans le_sup_left⟩

/-- A program is carried along a ring homomorphism that takes scalars to scalars
(a substitution of the variables, or an extension of the field). -/
theorem map {K' B : Type*} [Field K'] [CommRing B] [Algebra K' B] (φ : A →+* B) (σ : K → K')
    (hφ : ∀ (c : K) (x : A), φ (c • x) = σ c • φ x) {W₀ : Submodule K' B}
    (h₀ : ∀ x ∈ V₀, φ x ∈ W₀) (h : Reach V₀ k V) :
    ∃ W, Reach W₀ k W ∧ ∀ x ∈ V, φ x ∈ W := by
  induction h with
  | base => exact ⟨W₀, .base, h₀⟩
  | step _ hf hg ih =>
    obtain ⟨W, hW, hle⟩ := ih
    refine ⟨_, hW.step (hle _ hf) (hle _ hg), fun x hx => ?_⟩
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hx
    exact mem_step.2 ⟨σ c, φ v, hle v hv, by rw [map_add, hφ, map_mul]⟩

end Reach

/-! ## Straight-line programs -/

/-- Whether an expression is a literal integer. -/
def isConst : Expr → Bool
  | .const _ => true
  | _ => false

/-- The number of multiplications and squarings in an expression; multiples by literal integers are free. -/
def products : Expr → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add a b => products a + products b
  | .sub a b => products a + products b
  | .neg a => products a
  | .smul _ a => products a
  | .mul a b => products a + products b + if isConst a || isConst b then 0 else 1
  | .sq a => products a + 1

/-- The number of multiplications and squarings in a straight-line program. -/
def slpProducts (s : Slp) : ℕ := (s.lines.map products).sum

theorem intCast_mul_mem {V : Submodule K A} (c : ℤ) {x : A} (hx : x ∈ V) : (c : A) * x ∈ V := by
  have : (c : A) * x = (c : K) • x := by rw [Algebra.smul_def, map_intCast]
  rw [this]; exact V.smul_mem _ hx

theorem getD_mem {V : Submodule K A} {env : List A} (h : ∀ x ∈ env, x ∈ V) (i : ℕ) :
    env.getD i ((0 : ℤ) : A) ∈ V := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : env[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

theorem Reach.expr {V₀ : Submodule K A} (h1 : (1 : A) ∈ V₀) {env : List A} (e : Expr) :
    ∀ {k : ℕ} {V : Submodule K A}, Reach V₀ k V → (∀ x ∈ env, x ∈ V) →
      ∃ W, Reach V₀ (k + products e) W ∧ V ≤ W ∧ e.eval env ∈ W := by
  have two : ∀ a b : Expr,
      (∀ {k : ℕ} {V : Submodule K A}, Reach V₀ k V → (∀ x ∈ env, x ∈ V) →
        ∃ W, Reach V₀ (k + products a) W ∧ V ≤ W ∧ a.eval env ∈ W) →
      (∀ {k : ℕ} {V : Submodule K A}, Reach V₀ k V → (∀ x ∈ env, x ∈ V) →
        ∃ W, Reach V₀ (k + products b) W ∧ V ≤ W ∧ b.eval env ∈ W) →
      ∀ {k : ℕ} {V : Submodule K A}, Reach V₀ k V → (∀ x ∈ env, x ∈ V) →
        ∃ W, Reach V₀ (k + (products a + products b)) W ∧ V ≤ W ∧ a.eval env ∈ W ∧
          b.eval env ∈ W := by
    intro a b iha ihb k V h henv
    obtain ⟨W₁, h₁, l₁, m₁⟩ := iha h henv
    obtain ⟨W₂, h₂, l₂, m₂⟩ := ihb h₁ fun x hx => l₁ (henv x hx)
    exact ⟨W₂, by rwa [← add_assoc], l₁.trans l₂, l₂ m₁, m₂⟩
  induction e with
  | var i => exact fun h henv => ⟨_, h, le_rfl, getD_mem henv i⟩
  | const c =>
    exact fun h _ => ⟨_, h, le_rfl, by simpa [Expr.eval] using intCast_mul_mem c (h.base_le h1)⟩
  | add a b iha ihb =>
    intro k V h henv
    obtain ⟨W, hW, l, ma, mb⟩ := two a b iha ihb h henv
    exact ⟨W, hW, l, W.add_mem ma mb⟩
  | sub a b iha ihb =>
    intro k V h henv
    obtain ⟨W, hW, l, ma, mb⟩ := two a b iha ihb h henv
    exact ⟨W, hW, l, W.sub_mem ma mb⟩
  | neg a iha =>
    intro k V h henv
    obtain ⟨W, hW, l, ma⟩ := iha h henv
    exact ⟨W, hW, l, W.neg_mem ma⟩
  | smul c a iha =>
    intro k V h henv
    obtain ⟨W, hW, l, ma⟩ := iha h henv
    exact ⟨W, hW, l, intCast_mul_mem c ma⟩
  | mul a b iha ihb =>
    intro k V h henv
    obtain ⟨W, hW, l, ma, mb⟩ := two a b iha ihb h henv
    by_cases hc : (isConst a || isConst b) = true
    · refine ⟨W, by simpa [products, hc] using hW, l, ?_⟩
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · cases a <;> simp [isConst] at hc
        exact intCast_mul_mem _ mb
      · cases b <;> simp [isConst] at hc
        simpa [Expr.eval, mul_comm] using intCast_mul_mem _ ma
    · refine ⟨W ⊔ Submodule.span K {a.eval env * b.eval env}, ?_, l.trans le_sup_left,
        mem_step.2 ⟨1, 0, W.zero_mem, by simp [Expr.eval]⟩⟩
      simpa [products, hc, add_assoc] using hW.step ma mb
  | sq a iha =>
    intro k V h henv
    obtain ⟨W, hW, l, ma⟩ := iha h henv
    exact ⟨_, hW.step ma ma, l.trans le_sup_left,
      mem_step.2 ⟨1, 0, W.zero_mem, by simp [Expr.eval]⟩⟩

theorem Reach.lines {V₀ : Submodule K A} (h1 : (1 : A) ∈ V₀) (es : List Expr) :
    ∀ {env : List A} {k : ℕ} {V : Submodule K A}, Reach V₀ k V → (∀ x ∈ env, x ∈ V) →
      ∃ W, Reach V₀ (k + (es.map products).sum) W ∧ ∀ x ∈ Slp.runLines env es, x ∈ W := by
  induction es with
  | nil => exact fun h henv => ⟨_, h, henv⟩
  | cons e es ih =>
    intro env k V h henv
    obtain ⟨W, hW, l, m⟩ := Reach.expr h1 e h henv
    obtain ⟨W', hW', m'⟩ := ih (env := env ++ [e.eval env]) hW (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact l (henv x hx)
      · rw [List.mem_singleton.1 hx]; exact m)
    exact ⟨W', by simpa [add_assoc] using hW', m'⟩

/-- The results of a straight-line program with `k` products and squares are known after a
program of `k` products in the sense of `Reach`. -/
theorem Reach.slp {V₀ : Submodule K A} (h1 : (1 : A) ∈ V₀) (s : Slp) {inp : List A}
    (h : ∀ x ∈ inp, x ∈ V₀) : ∃ W, Reach V₀ (slpProducts s) W ∧ ∀ x ∈ s.eval inp, x ∈ W := by
  obtain ⟨W, hW, m⟩ := Reach.lines h1 s.lines (Reach.base (V₀ := V₀)) h
  refine ⟨W, by simpa [slpProducts] using hW, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact getD_mem m i

end NistP.LowerBound
