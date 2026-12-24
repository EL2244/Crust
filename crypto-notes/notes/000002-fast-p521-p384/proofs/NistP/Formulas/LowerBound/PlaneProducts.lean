import NistP.Formulas.LowerBound.PlaneSix
import NistP.Formulas.LowerBound.TopCalculus
import NistP.Formulas.LowerBound.TopForms
import NistP.Formulas.LowerBound.TopFormsDescent
import NistP.Formulas.LowerBound.Seven

/-!
# The doubling of the slope plane needs seven products

The state `(σ, t, e)` of the slope plane goes to `(e³ σ, F², t² F - F² - e³ σ)` with `F = σ e - (e + t)²`
(`plane-dbl-4m4s` without its scale `η`). In the model of `NistP.Formulas.LowerBound.Programs`, from free `σ, t, e`, this
needs seven multiplications in characteristic not 2, whatever the number of rounds; the formula without `η` has seven. With `η`
free and `η' = η F` it needs eight, as the formula has (`eight_le_plane_any`).

**The proof.** Suppose six, the first not idle (`six_le_plane`), and take the grading by total degree. If some value has
degree above four, or a part of degree four outside the span `T` of the targets, the values below the top span only the
inputs, the first product, `T` and one more value `ρ`, and all factors lie there; then the parts of degree four of the
targets are multiples of the first product up to a multiple of one square, which `PlaneSix.not_shape` excludes. Otherwise
`T` is spanned by members that are each a product of two quadratic forms from a space `Q`, or of a linear form and a cubic
one from a space `Y`, where `Q` and `Y` have at most three dimensions together, `Q` holds the first product, and a single
cubic is a sum of multiples of members of `Q`; the list of such members of `T` (`FourSquares.classify` and `kind_of_mul`)
shows that they do not span `T` (`not_spanned`).

**Not covered.** Other scales, one curve, programs that are only right at points, further inputs, sums of products under one
reduction, several doublings at once, division, characteristic 2.
-/
set_option maxHeartbeats 1000000

namespace NistP.LowerBound.PlaneProducts

open MvPolynomial FourSquares

variable {K : Type*} [Field K]

local notation "σ" => (X 0 : A _)
local notation "t" => (X 1 : A _)
local notation "e" => (X 2 : A _)

attribute [local simp] ev_C ev_x ev_n ev_l

/-- The values `a, b, c, d` at four points of a cubic cofactor of the member `v` of the net, for the five kinds. -/
def Kind (v : Fin 3 → K) (a b c d : K) : Prop :=
  (v 0 = v 1 ∧ a = 2 * v 0 ∧ b = v 0 ∧ c = v 2 ∧ d = v 0) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ a = 0 ∧ b = 0 ∧ c = v 2 ∧ d = v 2) ∨
  (v 0 = v 1 ∧ v 2 = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = -v 0) ∨ (v 0 = 0 ∧ v 2 = 0 ∧ a = -v 1 ∧ b = -v 1 ∧ c = 0 ∧ d = 0) ∨
  (v 0 = 0 ∧ v 2 = -v 1 ∧ a = -v 1 ∧ b = -v 1 ∧ c = -v 1 ∧ d = 0)

/-- The kind of a cofactor `y`. -/
def KindOf (v : Fin 3 → K) (y : A K) : Prop := Kind v (ev 0 1 0 y) (ev 1 1 0 y) (ev 1 0 1 y) (ev 0 0 1 y)

theorem kind_of_mul (h2 : (2 : K) ≠ 0) {m y : A K} (hm : IsLin m) {v : Fin 3 → K} (h : m * y = net v) :
    ∃ k : K, KindOf v (k • y) := by
  by_cases hv : v = 0
  · exact ⟨0, .inl (by simp [hv])⟩
  obtain ⟨a, b, c, rfl⟩ := hm
  have fin : ∀ {k : K} {l z : A K}, l ≠ 0 → C a * σ + C b * t + C c * e = C k * l → net v = l * z → k • y = z :=
    fun {k l z} hl e₁ e₂ => mul_left_cancel₀ hl (by rw [← e₂, ← h, e₁, smul_eq_C_mul]; ring)
  have sub : ∀ f : Fin 3 → Polynomial K, Polynomial.C a * f 0 + Polynomial.C b * f 1 + Polynomial.C c * f 2 = 0 →
      Polynomial.C (v 0) * (f 0 * f 2 - (f 2 + f 1) ^ 2) ^ 2 + Polynomial.C (v 1) * (f 1 ^ 2 * (f 0 * f 2 - (f 2 + f 1) ^ 2))
        + Polynomial.C (v 2) * (f 2 ^ 3 * f 0) = 0 := fun f hf => by
    have := congrArg (aeval f) h
    simp only [net, F, planeF, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Polynomial.algebraMap_eq, hf,
      zero_mul] at this
    exact this.symm
  have v0 : v 0 = 0 → v 1 = 0 → v 2 = 0 → False := fun h₀ h₁ h₂ => hv (by ext i; fin_cases i <;> assumption)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have := congrArg (ev 0 1 0) h
      simp only [net, F, planeF, map_add, map_sub, map_mul, map_pow, ev_C, ev_x, ev_n, ev_l, ha, hb] at this
      have e₁ : v 0 = v 1 := by linear_combination -this
      refine ⟨c, ?_⟩
      rw [fin (l := e) (z := C (v 0) * (F * (σ - e - 2 * t)) + C (v 2) * (e ^ 2 * σ)) (X_ne_zero _) (by simp [ha, hb])
        (by simp only [net, F, planeF, ← e₁]; ring)]
      refine .inl ⟨e₁, ?_, ?_, ?_, ?_⟩ <;> simp [F, planeF, map_ofNat] <;> ring
    obtain ⟨r, hr⟩ : ∃ r, c = -(b * r) := ⟨-c / b, by field_simp⟩
    obtain ⟨k₀, k₁, k₂, -, -⟩ := TopForms.quartic_eq (a₀ := v 0 * (1 + r) ^ 4 - v 1 * r ^ 2 * (1 + r) ^ 2)
      (a₁ := -2 * v 0 * (1 + r) ^ 2 + v 1 * r ^ 2 + v 2) (a₂ := v 0) (a₃ := 0) (a₄ := 0) (b₀ := 0) (b₁ := 0) (b₂ := 0)
      (b₃ := 0) (b₄ := 0) (by
        have := sub ![Polynomial.X, Polynomial.C r, 1] (by simp [ha, hr])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero]
        linear_combination this)
    by_cases h0 : r = 0
    · have e₂ : v 2 = 0 := by grind
      refine ⟨b, ?_⟩
      rw [fin (l := t) (z := C (v 1) * (t * F)) (X_ne_zero _) (by simp [ha, hr, h0]) (by simp only [net, k₂, e₂]; simp; ring)]
      exact .inr (.inr (.inr (.inl (by simp [F, planeF, k₂, e₂]))))
    · have h1 : r = -1 := by grind
      have e₂ : v 2 = -v 1 := by grind
      refine ⟨b, ?_⟩
      rw [fin (l := e + t) (z := C (v 1) * (σ * e * (t - e) - t ^ 2 * (e + t)))
        (fun h => by simpa using congrArg (ev 0 1 0) h) (by simp [ha, hr, h1]; ring)
        (by simp only [net, F, planeF, k₂, e₂, map_neg, map_zero]; ring)]
      exact .inr (.inr (.inr (.inr (by simp [k₂, e₂]))))
  obtain ⟨p, hp⟩ : ∃ p, b = -(a * (p + 2)) := ⟨-b / a - 2, by field_simp; ring⟩
  obtain ⟨q, hq⟩ : ∃ q, c = -(a * (q + 1)) := ⟨-c / a - 1, by field_simp; ring⟩
  obtain ⟨k₀, k₁, k₂, k₃, k₄⟩ := TopForms.quartic_eq (a₀ := v 0 - v 1) (a₁ := -2 * p * v 0 + p * v 1)
    (a₂ := v 0 * (p ^ 2 - 2 * q) + v 1 * q) (a₃ := 2 * p * q * v 0 + v 2 * (p + 2)) (a₄ := q ^ 2 * v 0 + v 2 * (q + 1))
    (b₀ := 0) (b₁ := 0) (b₂ := 0) (b₃ := 0) (b₄ := 0) (by
      have := sub ![Polynomial.C (p + 2) + Polynomial.C (q + 1) * Polynomial.X, 1, Polynomial.X] (by simp [hp, hq]; ring)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero] at this ⊢
      linear_combination this)
  refine ⟨a, ?_⟩
  by_cases h0 : v 0 = 0
  · have e₁ : v 1 = 0 := by grind
    have p2 : p = -2 := by grind
    have q1 : q = -1 := by grind
    rw [fin (l := σ) (z := C (v 2) * e ^ 3) (X_ne_zero _) (by simp [hp, hq, p2, q1]) (by simp only [net, h0, e₁]; simp; ring)]
    exact .inr (.inl (by simp [h0, e₁]))
  · have e₁ : v 0 = v 1 := by grind
    have p0 : p = 0 := by grind
    have q0 : q = 0 := by grind
    have e₂ : v 2 = 0 := by grind
    rw [fin (l := σ - e - 2 * t) (z := C (v 0) * (e * F)) (fun h => by simpa using congrArg (ev 1 0 0) h)
      (by simp only [hp, hq, p0, q0, map_neg, map_mul, map_add, map_zero, map_one, map_ofNat]; ring)
      (by simp only [net, F, planeF, ← e₁, e₂, map_zero]; ring)]
    exact .inr (.inr (.inl (by simp [F, planeF, e₁, e₂])))

theorem quad_kind (h2 : (2 : K) ≠ 0) {Q : Submodule K (A K)} (hQ : Q ≤ quads K) {y y' : A K} (hy : y ∈ Q) (hy' : y' ∈ Q)
    {v : Fin 3 → K} (h : y * y' = net v) : (v 2 = 0 ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0 → F ∈ Q) ∧ (v 1 ≠ 0 → t ^ 2 ∈ Q)) ∨
      (v 0 = 0 ∧ v 1 = 0 ∧ e ^ 2 ∈ Q ∧ σ * e ∈ Q) := by
  obtain ⟨a, rfl⟩ := hQ hy
  obtain ⟨b, rfl⟩ := hQ hy'
  obtain ⟨k₁, -, k₃⟩ := factors_mem h2 (U := Q) hy hy' h
  have isF : ∀ {a b : Fin 6 → K}, quad a ∈ Q → quad a * quad b = net v → IsF a → v 0 ≠ 0 ∨ v 1 ≠ 0 → F ∈ Q :=
    fun {a b} ha h ⟨h0, h1, h3, h4, h5⟩ hv => by
      have ea : quad a = a 2 • F := by
        simp only [quad, F, planeF, h0, h1, h3, h4, h5, map_zero, map_neg, map_mul, map_ofNat, smul_eq_C_mul]; ring
      refine (Submodule.smul_mem_iff _ fun h0 => ?_).1 (ea ▸ ha)
      have : v = 0 := net_injective (by rw [← h, ea, h0]; simp [net])
      simp [this] at hv
  have zero : quad a * quad b = 0 → v = 0 := fun h0 => net_injective (by rw [← h]; exact h0.trans (by simp [net]))
  have tt : (v 0 ≠ 0 ∨ v 1 ≠ 0 → F ∈ Q) → v 1 ≠ 0 → t ^ 2 ∈ Q := fun hF h1 => by
    have := sub_mem k₁ (Q.smul_mem (v 0) (hF (.inr h1)))
    rwa [smul_eq_C_mul, add_sub_cancel_left, ← smul_eq_C_mul, Submodule.smul_mem_iff _ h1] at this
  rcases classify h2 (eqs_of_mul h) with rfl | rfl | ⟨hγ, hF | hF⟩ | ⟨hα, hβ, -⟩
  · exact .inl (by simp [zero (by simp [quad])])
  · exact .inl (by simp [zero (by simp [quad])])
  · exact .inl ⟨hγ, isF hy h hF, tt (isF hy h hF)⟩
  · exact .inl ⟨hγ, isF hy' (mul_comm (quad a) _ ▸ h) hF, tt (isF hy' (mul_comm (quad a) _ ▸ h) hF)⟩
  · by_cases h0 : v 2 = 0
    exacts [.inl ⟨h0, by simp [hα, hβ], by simp [hβ]⟩, .inr ⟨hα, hβ, k₃ h0⟩]

theorem exists_rel {U : Submodule K (A K)} [Module.Finite K U] {k : ℕ} (h : Module.finrank K U < k) (y : Fin k → A K)
    (hy : ∀ i, y i ∈ U) : ∃ c : Fin k → K, ∑ i, c i • y i = 0 ∧ ∃ i, c i ≠ 0 := by
  refine Fintype.not_linearIndependent_iff.1 fun li => ?_
  have li' : LinearIndependent K fun i => (⟨y i, hy i⟩ : U) := LinearIndependent.of_comp U.subtype li
  have := li'.fintype_card_le_finrank
  rw [Fintype.card_fin] at this; omega

section Kinds
variable (h2 : (2 : K) ≠ 0) {u v w : Fin 3 → K} {a b c d a' b' c' d' a'' b'' c'' d'' x y z : K}
include h2

theorem Kind.zero (k : Kind v 0 0 0 0) : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  rcases k with k | k | k | k | k <;> grind

set_option maxHeartbeats 2000000 in
theorem Kind.indep (k : Kind u a b c d) (k' : Kind w a' b' c' d') (hu : u 0 ≠ 0) (hw : w 0 ≠ w 1) (h₁ : x * a + y * a' = 0)
    (h₂ : x * b + y * b' = 0) (h₄ : x * d + y * d' = 0) : x = 0 ∧ y = 0 := by
  rcases k with k | k | k | k | k <;> rcases k' with k' | k' | k' | k' | k' <;> grind

set_option maxHeartbeats 2000000 in
theorem Kind.same (k : Kind v a b c d) (k' : Kind w a' b' c' d') (hv : v 1 ≠ 0) (hw : w 1 ≠ 0 ∨ w 2 ≠ 0) (h : x ≠ 0 ∨ y ≠ 0)
    (h₁ : x * a + y * a' = 0) (h₂ : x * b + y * b' = 0) (h₃ : x * c + y * c' = 0) (h₄ : x * d + y * d' = 0) :
    v 2 * w 1 = v 1 * w 2 := by
  rcases k with k | k | k | k | k <;> rcases k' with k' | k' | k' | k' | k' <;> grind

set_option maxHeartbeats 2000000 in
theorem Kind.cross (k : Kind u a b c d) (k' : Kind w a' b' c' d') (hu : u 0 ≠ 0) (hw : w 0 ≠ w 1) :
    ¬(u 1 * w 2 - u 2 * w 1 = 0 ∧ u 2 * w 0 - u 0 * w 2 = 0 ∧ u 0 * w 1 - u 1 * w 0 = 0) := by
  rcases k with k | k | k | k | k <;> rcases k' with k' | k' | k' | k' | k' <;> grind

set_option maxHeartbeats 2000000 in
theorem Kind.det (k : Kind u a b c d) (k' : Kind w a' b' c' d') (k'' : Kind v a'' b'' c'' d'') (hu : u 0 ≠ 0) (hw : w 0 ≠ w 1)
    (hz : z ≠ 0) (h₁ : x * a + y * a' + z * a'' = 0) (h₂ : x * b + y * b' + z * b'' = 0) (h₃ : x * c + y * c' + z * c'' = 0)
    (h₄ : x * d + y * d' + z * d'' = 0) :
    (u 1 * w 2 - u 2 * w 1) * v 0 + (u 2 * w 0 - u 0 * w 2) * v 1 + (u 0 * w 1 - u 1 * w 0) * v 2 = 0 := by
  rcases k with k | k | k | k | k <;> rcases k' with k' | k' | k' | k' | k' <;> (try (exfalso; grind)) <;>
    rcases k'' with k'' | k'' | k'' | k'' | k'' <;> grind

theorem not_split {c₀ c₁ : K} (h0 : c₀ ≠ 0) (v : ∀ x y z : K, c₀ * (x * z - (z + y) ^ 2)
    + c₁ * ((a * x + b * y + d * z) * (a' * x + b' * y + d' * z)) = 0) : False := by
  have := v 1 0 0; have := v 0 1 0; have := v 0 0 1; have := v 1 1 0; have := v 1 0 1
  grind

end Kinds

theorem ev_smul (a b c k : K) (y : A K) : ev a b c (k • y) = k * ev a b c y := by
  rw [smul_eq_C_mul, map_mul, ev_C]

theorem ev_F (a b c : K) : ev a b c (F : A K) = a * c - (c + b) ^ 2 := by simp [F, planeF]


set_option maxHeartbeats 4000000 in
/-- Members of the net that are products of two forms from `Q`, or of a linear form and one from `Y`, do not span it if `Q` and `Y`
have at most three dimensions together, `Q` holds a non-zero product of two linear forms, and, if `Y` has one dimension and
`Q` vanishes at `(σ, t, e) = (1, 0, 1)`, so does `Y`. -/
theorem not_spanned (h2 : (2 : K) ≠ 0) {Q Y : Submodule K (A K)} [Module.Finite K Q] [Module.Finite K Y]
    (hd : Module.finrank K Q + Module.finrank K Y ≤ 3) (hQ : Q ≤ quads K) {l₁ l₂ : A K} (h₁ : IsLin l₁) (h₂ : IsLin l₂)
    (hp : l₁ * l₂ ∈ Q) (p0 : l₁ * l₂ ≠ 0)
    (hY : Module.finrank K Y ≤ 1 → (∀ y ∈ Q, ev 1 0 1 y = 0) → ∀ y ∈ Y, ev 1 0 1 y = 0) {S : Set (Fin 3 → K)}
    (hS : ∀ v ∈ S, (∃ y ∈ Q, ∃ y' ∈ Q, y * y' = net v) ∨ ∃ m, IsLin m ∧ ∃ y ∈ Y, m * y = net v)
    (span : ∀ a b c : K, (∀ v ∈ S, a * v 0 + b * v 1 + c * v 2 = 0) → a = 0 ∧ b = 0 ∧ c = 0) : False := by
  have kind : ∀ v ∈ S, ((v 2 = 0 ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0 → F ∈ Q) ∧ (v 1 ≠ 0 → t ^ 2 ∈ Q)) ∨
      (v 0 = 0 ∧ v 1 = 0 ∧ e ^ 2 ∈ Q ∧ σ * e ∈ Q)) ∨ ∃ y ∈ Y, KindOf v y := by
    intro v hv
    rcases hS v hv with ⟨y, hy, y', hy', h⟩ | ⟨m, hm, y, hy, h⟩
    · exact .inl (quad_kind h2 hQ hy hy' h)
    · obtain ⟨k, hk⟩ := kind_of_mul h2 hm h
      exact .inr ⟨_, Y.smul_mem k hy, hk⟩
  have ex : ∀ a b c : K, ¬(a = 0 ∧ b = 0 ∧ c = 0) → ∃ v ∈ S, a * v 0 + b * v 1 + c * v 2 ≠ 0 := fun a b c h => by
    by_contra hn; push Not at hn; exact h (span a b c hn)
  have evs : ∀ {y : A K}, y = 0 → ev 0 1 0 y = 0 ∧ ev 1 1 0 y = 0 ∧ ev 1 0 1 y = 0 ∧ ev 0 0 1 y = 0 ∧ ev 1 1 1 y = 0 :=
    fun h => by rw [h]; simp only [map_zero, and_self]
  have q1 : 1 ≤ Module.finrank K Q := by
    have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 hp)
    rwa [finrank_span_singleton p0] at this
  have q3 : F ∈ Q → e ^ 2 ∈ Q → σ * e ∈ Q → 2 < Module.finrank K Q := fun a b c => by
    by_contra h
    obtain ⟨c, hc, i, hi⟩ := exists_rel (k := 3) (U := Q) (by omega) ![F, e ^ 2, σ * e] fun i => by fin_cases i <;> assumption
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := evs hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, ev_smul, ev_F,
      map_mul, map_pow, ev_x, ev_n, ev_l] at a₁ a₂ a₃ a₄ a₅
    have h3 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by grind
    exact hi (by fin_cases i; exacts [h3.1, h3.2.1, h3.2.2])
  obtain ⟨u, hu, u0⟩ := ex 1 0 0 (by simp)
  obtain ⟨w, hw, w0⟩ := ex 1 (-1) 0 (by simp)
  simp only [one_mul, zero_mul, add_zero, neg_one_mul] at u0 w0
  replace w0 : w 0 ≠ w 1 := fun h => w0 (by rw [h, ← sub_eq_add_neg, sub_self])
  have rel : ∀ {k : ℕ} (y : Fin k → A K), Module.finrank K Y < k → (∀ i, y i ∈ Y) → ∃ c : Fin k → K, (∃ i, c i ≠ 0) ∧
      ∑ i, c i * ev 0 1 0 (y i) = 0 ∧ ∑ i, c i * ev 1 1 0 (y i) = 0 ∧ ∑ i, c i * ev 1 0 1 (y i) = 0 ∧
      ∑ i, c i * ev 0 0 1 (y i) = 0 := fun y lt hy => by
    obtain ⟨c, hc, i, hi⟩ := exists_rel lt y hy
    obtain ⟨a₁, a₂, a₃, a₄, -⟩ := evs hc
    simp only [map_sum, ev_smul] at a₁ a₂ a₃ a₄
    exact ⟨c, ⟨i, hi⟩, a₁, a₂, a₃, a₄⟩
  rcases (by omega : Module.finrank K Y < 1 ∨ Module.finrank K Y = 1 ∨ Module.finrank K Y = 2) with b | b | b
  · have z : ∀ v ∈ S, ∀ y ∈ Y, KindOf v y → v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := fun v _ y hy k => by
      obtain ⟨c, ⟨i, hi⟩, r₁, r₂, r₃, r₄⟩ := rel ![y] b (by simpa using hy)
      fin_cases i
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.zero_eta] at r₁ r₂ r₃ r₄ hi
      have z₁ := (mul_eq_zero.1 r₁).resolve_left hi; have z₂ := (mul_eq_zero.1 r₂).resolve_left hi
      have z₃ := (mul_eq_zero.1 r₃).resolve_left hi; have z₄ := (mul_eq_zero.1 r₄).resolve_left hi
      simp only [KindOf] at k
      rw [z₁, z₂, z₃, z₄] at k
      exact Kind.zero h2 k
    obtain ⟨u', hu', u1⟩ := ex 0 1 0 (by simp)
    obtain ⟨u'', hu'', u2⟩ := ex 0 0 1 (by simp)
    simp only [one_mul, zero_mul, zero_add, add_zero] at u1 u2
    have hF : F ∈ Q := by
      rcases kind u hu with (H | H) | ⟨y, hy, k⟩
      exacts [H.2.1 (.inl u0), absurd H.1 u0, absurd (z u hu y hy k).1 u0]
    have ht : t ^ 2 ∈ Q := by
      rcases kind u' hu' with (H | H) | ⟨y, hy, k⟩
      exacts [H.2.2 u1, absurd H.2.1 u1, absurd (z u' hu' y hy k).2.1 u1]
    have he : e ^ 2 ∈ Q ∧ σ * e ∈ Q := by
      rcases kind u'' hu'' with (H | H) | ⟨y, hy, k⟩
      exacts [absurd H.1 u2, ⟨H.2.2.1, H.2.2.2⟩, absurd (z u'' hu'' y hy k).2.2 u2]
    have hte : t * e ∈ Q := by
      rw [← Submodule.smul_mem_iff _ h2]
      convert Q.sub_mem (Q.sub_mem (Q.sub_mem he.2 he.1) ht) hF using 1
      simp only [F, planeF, smul_eq_C_mul, map_ofNat]; ring
    have le : roundOne K ≤ Q := Submodule.span_le.2 (by rintro _ (rfl | rfl | rfl | rfl); exacts [he.1, he.2, hte, ht])
    have := (four_le_finrank_roundOne (K := K)).trans (Submodule.finrank_mono le)
    omega
  · have two : ∀ y ∈ Y, ∀ y' ∈ Y, ∃ x z : K, (x ≠ 0 ∨ z ≠ 0) ∧ x * ev 0 1 0 y + z * ev 0 1 0 y' = 0 ∧
        x * ev 1 1 0 y + z * ev 1 1 0 y' = 0 ∧ x * ev 1 0 1 y + z * ev 1 0 1 y' = 0 ∧
        x * ev 0 0 1 y + z * ev 0 0 1 y' = 0 := fun y hy y' hy' => by
      obtain ⟨c, ⟨i, hi⟩, r₁, r₂, r₃, r₄⟩ := rel ![y, y'] (by omega) fun i => by fin_cases i <;> assumption
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at r₁ r₂ r₃ r₄
      exact ⟨c 0, c 1, by by_contra hc; push Not at hc; exact hi (by fin_cases i; exacts [hc.1, hc.2]), r₁, r₂, r₃, r₄⟩
    by_cases hF : F ∈ Q
    swap
    · have lin : ∀ v ∈ S, v 0 ≠ 0 ∨ v 0 ≠ v 1 → ∃ y ∈ Y, KindOf v y := fun v hv h => by
        rcases kind v hv with (H | H) | H
        · exact absurd (H.2.1 (by rcases h with h | h; exacts [.inl h, by by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2])])) hF
        · exfalso; rcases h with h | h; exacts [h H.1, h (by rw [H.1, H.2.1])]
        · exact H
      obtain ⟨y, hy, k⟩ := lin u hu (.inl u0)
      obtain ⟨y', hy', k'⟩ := lin w hw (.inr w0)
      obtain ⟨x, z, hxz, r₁, r₂, -, r₄⟩ := two y hy y' hy'
      obtain ⟨rfl, rfl⟩ := Kind.indep h2 k k' u0 w0 r₁ r₂ r₄
      simp at hxz
    by_cases ht : t ^ 2 ∈ Q
    · have van : ∀ y ∈ Q, ev 1 0 1 y = 0 := fun y hy => by
        obtain ⟨c, hc, i, hi⟩ := exists_rel (k := 3) (U := Q) (by omega) ![F, t ^ 2, y] fun i => by
          fin_cases i <;> assumption
        obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := evs hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, ev_smul, ev_F,
          map_mul, map_pow, ev_x, ev_n, ev_l] at a₁ a₂ a₃ a₄ a₅
        by_contra hy0
        have h3 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by grind
        exact hi (by fin_cases i; exacts [h3.1, h3.2.1, h3.2.2])
      obtain ⟨v, hv, v2⟩ := ex 0 0 1 (by simp)
      simp only [zero_mul, zero_add, one_mul] at v2
      have : ev 1 0 1 (net v) = 0 := by
        rcases hS v hv with ⟨y, hy, y', -, h⟩ | ⟨m, -, y, hy, h⟩
        · rw [← h, map_mul, van y hy, zero_mul]
        · rw [← h, map_mul, hY b.le van y hy, mul_zero]
      simp only [net, map_add, map_mul, ev_C, ev_F, map_pow, ev_x, ev_n, ev_l] at this
      exact v2 (by linear_combination this)
    have lin : ∀ v ∈ S, v 1 ≠ 0 ∨ v 2 ≠ 0 → ∃ y ∈ Y, KindOf v y := fun v hv h => by
      rcases kind v hv with (H | H) | H
      · rcases h with h | h
        exacts [absurd (H.2.2 h) ht, absurd H.1 h]
      · rcases h with h | h
        exacts [absurd H.2.1 h, absurd (q3 hF H.2.2.1 H.2.2.2) (by omega)]
      · exact H
    obtain ⟨v, hv, v1⟩ := ex 0 1 0 (by simp)
    simp only [zero_mul, zero_add, one_mul, add_zero] at v1
    obtain ⟨v', hv', hne⟩ := ex 0 (v 2) (-v 1) (by simp [v1])
    have h' : v' 1 ≠ 0 ∨ v' 2 ≠ 0 := by by_contra hc; push Not at hc; simp [hc] at hne
    obtain ⟨y, hy, k⟩ := lin v hv (.inl v1)
    obtain ⟨y', hy', k'⟩ := lin v' hv' h'
    obtain ⟨x, z, hxz, r₁, r₂, r₃, r₄⟩ := two y hy y' hy'
    have := Kind.same h2 k k' v1 h' hxz r₁ r₂ r₃ r₄
    exact hne (by linear_combination this)
  have nF : F ∉ Q := fun hF => by
    obtain ⟨c, hc, i, hi⟩ := exists_rel (k := 2) (U := Q) (by omega) ![F, l₁ * l₂] fun i => by fin_cases i <;> assumption
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have c0 : c 0 ≠ 0 := fun h => by
      simp only [h, zero_smul, zero_add, smul_eq_zero] at hc
      exact hi (by fin_cases i; exacts [h, hc.resolve_right p0])
    obtain ⟨a, b, d, rfl⟩ := h₁
    obtain ⟨a', b', d', rfl⟩ := h₂
    refine not_split (a := a) (b := b) (d := d) (a' := a') (b' := b') (d' := d') h2 c0 (c₁ := c 1) fun x y z => ?_
    have := congrArg (ev x y z) hc
    simp only [F, planeF, smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_zero, ev_C, ev_x, ev_n, ev_l] at this
    linear_combination this
  have nE : ¬(e ^ 2 ∈ Q ∧ σ * e ∈ Q) := fun h => by
    obtain ⟨c, hc, i, hi⟩ := exists_rel (k := 2) (U := Q) (by omega) ![e ^ 2, σ * e] fun i => by
      fin_cases i; exacts [h.1, h.2]
    obtain ⟨-, -, a₃, a₄, -⟩ := evs hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, ev_smul, map_mul, map_pow, ev_x,
      ev_n, ev_l] at a₃ a₄
    have h3 : c 0 = 0 ∧ c 1 = 0 := ⟨by linear_combination a₄, by linear_combination a₃ - a₄⟩
    exact hi (by fin_cases i; exacts [h3.1, h3.2])
  have lin : ∀ v ∈ S, v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 → ∃ y ∈ Y, KindOf v y := fun v hv h => by
    rcases kind v hv with (H | H) | H
    · exact absurd (H.2.1 (by rcases h with h | h | h; exacts [.inl h, .inr h, absurd H.1 h])) nF
    · exact absurd ⟨H.2.2.1, H.2.2.2⟩ nE
    · exact H
  obtain ⟨y, hy, k⟩ := lin u hu (.inl u0)
  obtain ⟨y', hy', k'⟩ := lin w hw (by by_contra hc; push Not at hc; exact w0 (by rw [hc.1, hc.2.1]))
  obtain ⟨v, hv, hne⟩ := ex (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0) (Kind.cross h2 k k' u0 w0)
  obtain ⟨y'', hy'', k''⟩ := lin v hv (by by_contra hc; push Not at hc; simp [hc] at hne)
  obtain ⟨c, ⟨i, hi⟩, r₁, r₂, r₃, r₄⟩ := rel ![y, y', y''] (by omega) fun i => by fin_cases i <;> assumption
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r₁ r₂ r₃ r₄
  have c2 : c 2 ≠ 0 := fun h0 => by
    simp only [h0, zero_mul, add_zero] at r₁ r₂ r₄
    obtain ⟨a0, a1⟩ := Kind.indep h2 k k' u0 w0 r₁ r₂ r₄
    exact hi (by fin_cases i; exacts [a0, a1, h0])
  exact hne (by linear_combination Kind.det h2 k k' k'' u0 w0 c2 r₁ r₂ r₃ r₄)

/-! ## Degrees -/

open Tops

/-- All variables of weight one. -/
def one : Fin 3 → ℕ := ![1, 1, 1]

theorem one_ne : ∀ i, one i ≠ 0 := by decide

/-- The net, as a space. -/
noncomputable def T (K : Type*) [Field K] : Submodule K (A K) := LinearMap.range (netMap (K := K))

theorem gw_one (f : A K) : gw one f = gr f := by
  have : (gw one : A K →ₐ[K] Polynomial (A K)).toRingHom = gr := by
    refine ringHom_ext (fun c => by simp [gw, gr]) fun i => ?_
    fin_cases i <;> simp [gw_X, one, gr]
  exact RingHom.congr_fun this f

theorem form_net (v : Fin 3 → K) : Form one (net v) 4 := by
  rw [Form, gw_one]; simp only [net, F, planeF, map_add, map_sub, map_mul, map_pow, gr_X, gr_C]; ring

theorem mem_T {y : A K} : y ∈ T K ↔ ∃ v, net v = y := Iff.rfl

theorem form_T {y : A K} (h : y ∈ T K) : Form one y 4 := by obtain ⟨v, rfl⟩ := h; exact form_net v

theorem co_two_mem (f : A K) : co one 2 f ∈ quads K ∧ IsLin (co one 1 f) ∧ ∃ c, co one 0 f = C c := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨by rw [co_apply, gw_one]; simp [zero_mem], by rw [co_apply, gw_one]; simpa using IsLin.zero,
      c, by rw [co_apply, gw_one]; simp⟩
  | add f g hf hg =>
    obtain ⟨a, b, c, hc⟩ := hf; obtain ⟨a', b', c', hc'⟩ := hg
    exact ⟨by rw [map_add]; exact add_mem a a', by rw [map_add]; exact b.add b', c + c', by rw [map_add, hc, hc', map_add]⟩
  | mul_X f i hf =>
    obtain ⟨a, b, c, hc⟩ := hf
    have k : ∀ d, co one (d + 1) (f * X i) = co one d f * X i := fun d => by
      rw [co_apply, co_apply, gw_one, gw_one, map_mul, gr_X, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C]
    refine ⟨by rw [k 1]; exact mul_mem_quads b (IsLin.X i), by rw [k 0, hc]; exact (IsLin.X i).C_mul c, 0, ?_⟩
    rw [co_apply, gw_one, map_mul, gr_X, ← mul_assoc, Polynomial.coeff_mul_X_zero]; simp

theorem co_four_mul {f g : A K} (hf : dg one f ≠ 0) (hg : dg one g ≠ 0) (h : dg one (f * g) ≤ 4) :
    co one 4 (f * g) = co one 1 f * co one 3 g + co one 2 f * co one 2 g + co one 3 f * co one 1 g := by
  by_cases z : f = 0 ∨ g = 0
  · rcases z with rfl | rfl <;> simp [dg] at *
  push Not at z
  rw [dg_mul z.1 z.2] at h
  rw [co_apply, map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply,
    co_of_lt (f := f) (show dg one f < 4 by omega), co_of_lt (f := g) (show dg one g < 4 by omega)]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  try ring

theorem finrank_upTo (W : Submodule K (A K)) [Module.Finite K W] (d : ℕ) :
    Module.finrank K (W ⊓ upTo one K (d + 1) : Submodule K (A K)) =
      Module.finrank K (W ⊓ upTo one K d : Submodule K (A K)) + Module.finrank K (tops one W (d + 1)) := by
  have := LinearMap.finrank_range_add_finrank_ker ((co one (d + 1)).domRestrict (W ⊓ upTo one K (d + 1)))
  rw [LinearMap.range_domRestrict] at this
  have ker : Module.finrank K (LinearMap.ker ((co one (d + 1)).domRestrict (W ⊓ upTo one K (d + 1)))) =
      Module.finrank K (W ⊓ upTo one K d : Submodule K (A K)) := by
    have le : W ⊓ upTo one K d ≤ W ⊓ upTo one K (d + 1) := inf_le_inf_left _ fun y (hy : dg one y ≤ d) =>
      (show dg one y ≤ d + 1 by omega)
    have ek : LinearMap.ker ((co one (d + 1)).domRestrict (W ⊓ upTo one K (d + 1))) =
        (W ⊓ upTo one K d).comap (W ⊓ upTo one K (d + 1)).subtype := by
      ext ⟨y, hy⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_inf]
      exact ⟨fun h => ⟨hy.1, Nat.le_of_lt_succ (dg_lt hy.2 h (by omega))⟩, fun h => co_of_lt (Nat.lt_succ_of_le h.2)⟩
    rw [ek, (Submodule.comapSubtypeEquivOfLe le).finrank_eq]
  unfold tops
  omega

theorem net_ne {v : Fin 3 → K} (h : v ≠ 0) : net v ≠ 0 := fun h0 => h (net_injective (by rw [h0]; simp [net]))

theorem finrank_T : Module.finrank K (T K) = 3 := by
  rw [T, LinearMap.finrank_range_of_inj net_injective]; simp

theorem inputs_le : inputs K (Fin 3) ≤ Submodule.span K (Set.range ![(1 : A K), σ, t, e]) :=
  Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · fin_cases i
      exacts [Submodule.subset_span ⟨1, rfl⟩, Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩])

theorem finrank_inputs : Module.finrank K (inputs K (Fin 3)) ≤ 4 := by
  have := FiniteDimensional.span_of_finite K (Set.finite_range ![(1 : A K), σ, t, e])
  exact (Submodule.finrank_mono inputs_le).trans ((finrank_range_le_card _).trans (by simp))

theorem four_le_inputs : 4 ≤ Module.finrank K (inputs K (Fin 3)) := by
  have li : LinearIndependent K ![(1 : A K), σ, t, e] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have v := fun a b d : K => congrArg (ev a b d) hc
    simp [Fin.sum_univ_four, smul_eq_C_mul] at v
    have c0 : c 0 = 0 := by simpa using v 0 0 0
    have c1 : c 1 = 0 := by have := v 1 0 0; simp [c0] at this; exact this
    have c2 : c 2 = 0 := by have := v 0 1 0; simp [c0] at this; exact this
    have c3 : c 3 = 0 := by have := v 0 0 1; simp [c0] at this; exact this
    intro i; fin_cases i <;> assumption
  have le : Submodule.span K (Set.range ![(1 : A K), σ, t, e]) ≤ inputs K (Fin 3) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; fin_cases i
    exacts [one_mem_inputs, X_mem_inputs 0, X_mem_inputs 1, X_mem_inputs 2])
  have := FiniteDimensional.span_of_finite K (Set.finite_range ![(1 : A K), σ, t, e])
  have : Module.Finite K (inputs K (Fin 3)) := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.toFinite _))
  have h₁ := finrank_span_eq_card li
  have h₂ := Submodule.finrank_mono le
  simp only [Fintype.card_fin] at h₁
  rw [h₁] at h₂; exact h₂

theorem IsLin.mem_inputs {l : A K} (h : IsLin l) : l ∈ inputs K (Fin 3) := by
  obtain ⟨a, b, c, rfl⟩ := h
  simp only [← smul_eq_C_mul]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (X_mem_inputs 0)) (Submodule.smul_mem _ _ (X_mem_inputs 1)))
    (Submodule.smul_mem _ _ (X_mem_inputs 2))

/-- The value at zero. -/
noncomputable def cz : A K →ₗ[K] K := (aeval fun _ => (0 : K)).toLinearMap

theorem cz_apply (f : A K) : cz f = constantCoeff f := by
  simp only [cz, AlgHom.toLinearMap_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp

theorem co_zero (f : A K) : co one 0 f = C (cz f) := by
  obtain ⟨-, -, c, hc⟩ := co_two_mem f
  rw [hc]; congr 1
  have e' := congrArg (aeval fun _ => (0 : K)) hc
  rw [co_apply] at e'
  have k : ∀ g : A K, aeval (fun _ => (0 : K)) ((gw one g).coeff 0) = aeval (fun _ => (0 : K)) g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => simp [gw]
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | mul_X f i hf => rw [gw_one, map_mul, gr_X, ← mul_assoc, Polynomial.coeff_mul_X_zero]; simp
  rw [k] at e'; simpa [cz] using e'.symm

theorem co_four_low {f g : A K} (hf : cz f = 0) (hg : cz g = 0) :
    co one 4 (f * g) = co one 1 f * co one 3 g + co one 2 f * co one 2 g + co one 3 f * co one 1 g := by
  rw [co_apply, map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply,
    co_zero f, co_zero g, hf, hg]
  simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add]

theorem le_span_normalized {V₀ W H U : Submodule K (A K)} {k : ℕ} (h1 : (1 : A K) ∈ V₀) (hH1 : (1 : A K) ∈ H)
    (h : Reach V₀ k U) (hU : U ≤ W) (fac : ∀ f ∈ W, ∀ g ∈ W, f * g ∈ W → dg one f ≠ 0 → dg one g ≠ 0 → f ∈ H ∧ g ∈ H) :
    U ≤ V₀ ⊔ Submodule.span K {y | ∃ f ∈ H, ∃ g ∈ H, cz f = 0 ∧ cz g = 0 ∧ y = f * g} := by
  induction h with
  | base => exact le_sup_left
  | @step k U f g h hf hg ih =>
    have ih := ih (le_sup_left.trans hU)
    have o := h.base_le h1
    refine sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    by_cases c : dg one f = 0 ∨ dg one g = 0
    · rcases c with c | c
      · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ a (ih hg)
      · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
        rw [mul_comm, ← smul_eq_C_mul]; exact Submodule.smul_mem _ a (ih hf)
    push Not at c
    obtain ⟨fH, gH⟩ := fac f (hU (Submodule.mem_sup_left hf)) g (hU (Submodule.mem_sup_left hg)) (hU (new_mem _ _)) c.1 c.2
    have hfg : f * g = (cz f * cz g) • 1 + cz f • (g - cz g • 1) + cz g • (f - cz f • 1) + (f - cz f • 1) * (g - cz g • 1) := by
      simp only [smul_eq_C_mul, mul_one, map_mul]; ring
    rw [hfg]
    refine add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (ih o)) (Submodule.smul_mem _ _ (ih (sub_mem hg
      (U.smul_mem _ o))))) (Submodule.smul_mem _ _ (ih (sub_mem hf (U.smul_mem _ o))))) (Submodule.mem_sup_right
      (Submodule.subset_span ⟨_, sub_mem fH (H.smul_mem _ hH1), _, sub_mem gH (H.smul_mem _ hH1), ?_, ?_, rfl⟩))
    all_goals simp [cz, map_sub, map_smul]

theorem co_low_mul {f g : A K} (hf : cz f = 0) (hg : cz g = 0) :
    co one 1 (f * g) = 0 ∧ co one 2 (f * g) = co one 1 f * co one 1 g ∧
      co one 3 (f * g) = co one 1 f * co one 2 g + co one 2 f * co one 1 g := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [co_apply, map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp only [← co_apply, co_zero f, co_zero g, hf, hg, map_zero, mul_zero, zero_mul, add_zero, zero_add]

theorem le_span_products {V₀ W U : Submodule K (A K)} {k : ℕ} (h : Reach V₀ k U) (hU : U ≤ W) :
    U ≤ V₀ ⊔ Submodule.span K {y | ∃ f ∈ W, ∃ g ∈ W, f * g ∈ W ∧ dg one f ≠ 0 ∧ dg one g ≠ 0 ∧ y = f * g} := by
  induction h with
  | base => exact le_sup_left
  | @step k U f g h hf hg ih =>
    have ih := ih (le_sup_left.trans hU)
    refine sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    by_cases c : dg one f = 0 ∨ dg one g = 0
    · rcases c with c | c
      · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ a (ih hg)
      · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
        rw [mul_comm, ← smul_eq_C_mul]; exact Submodule.smul_mem _ a (ih hf)
    · push Not at c
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨f, hU (Submodule.mem_sup_left hf), g,
        hU (Submodule.mem_sup_left hg), hU (new_mem _ _), c.1, c.2, rfl⟩)

theorem case_two (h2 : (2 : K) ≠ 0) {W : Submodule K (A K)} (r : Reach (inputs K (Fin 3)) 6 W) (hT : T K ≤ W)
    {l₁ l₂ : A K} (h₁ : IsLin l₁) (h₂ : IsLin l₂) (hp : l₁ * l₂ ∈ tops one W 2) (p0 : l₁ * l₂ ≠ 0)
    (c2 : ∀ y ∈ W, dg one y ≤ 4 ∧ co one 4 y ∈ T K) : False := by
  obtain ⟨fgW, dW⟩ := r.finrank_le (Submodule.fg_span (Set.toFinite _))
  have := Module.Finite.iff_fg.2 fgW
  have fin := finrank_inputs (K := K)
  have f4 : ∀ {y}, y ∈ W → co one 4 (co one 4 y) = co one 4 y := fun hy => by rw [(form_T (c2 _ hy).2).co, if_pos rfl]
  have low : ∀ {y}, y ∈ W → y - co one 4 y ∈ W ∧ dg one (y - co one 4 y) ≤ 3 := fun {y} hy =>
    ⟨sub_mem hy (hT (c2 y hy).2), Nat.le_of_lt_succ (dg_lt (dg_sub_le (c2 y hy).1 (form_T (c2 y hy).2).dg_le)
      (by rw [map_sub, f4 hy, sub_self]) (by omega))⟩
  obtain ⟨Ul, hU⟩ : ∃ Ul, Ul = W ⊓ upTo one K 3 := ⟨_, rfl⟩
  have le : W ≤ Ul ⊔ T K := fun y hy => by
    rw [← sub_add_cancel y (co one 4 y)]
    exact Submodule.add_mem_sup (hU ▸ ⟨(low hy).1, (low hy).2⟩) (c2 y hy).2
  have dis : Ul ⊓ T K = ⊥ := eq_bot_iff.2 fun y ⟨hu, ht⟩ => by
    have := (form_T ht).co 4
    rw [if_pos rfl, co_of_lt (show dg one y < 4 from Nat.lt_succ_of_le (hU ▸ hu).2)] at this
    exact this.symm
  have uW : Ul ≤ W := hU ▸ inf_le_left
  have : FiniteDimensional K (T K) := LinearMap.finiteDimensional_range _
  have := Submodule.finiteDimensional_of_le uW
  have e₁ := Submodule.finrank_sup_add_finrank_inf_eq Ul (T K)
  rw [dis, finrank_bot, finrank_T] at e₁
  have e₂ := Submodule.finrank_mono (sup_le uW hT)
  have u1 : Module.finrank K (W ⊓ upTo one K 2 : Submodule K (A K)) = Module.finrank K (W ⊓ upTo one K 1 : Submodule K (A K))
      + Module.finrank K (tops one W 2) := finrank_upTo W 1
  have u2 : Module.finrank K Ul = Module.finrank K (W ⊓ upTo one K 2 : Submodule K (A K))
      + Module.finrank K (tops one W 3) := hU ▸ finrank_upTo W 2
  have w10 : Module.finrank K ↥(Ul ⊔ T K) ≤ 10 := e₂.trans (dW.trans (Nat.add_le_add_right fin 6))
  have i1 : inputs K (Fin 3) ≤ W ⊓ upTo one K 1 := le_inf r.base_le (Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · change dg one (1 : A K) ≤ 1; simp [dg, gw]
    · change dg one (X i) ≤ 1; rw [dg, gw_X]; fin_cases i <;> simp [one]))
  have i2 : 4 ≤ Module.finrank K (W ⊓ upTo one K 1 : Submodule K (A K)) :=
    (four_le_inputs (K := K)).trans (Submodule.finrank_mono i1)
  have hd : Module.finrank K (tops one W 2) + Module.finrank K (tops one W 3) ≤ 3 := by omega
  have : Module.Finite K (W ⊓ upTo one K 2 : Submodule K (A K)) := Submodule.finiteDimensional_of_le inf_le_left
  have : Module.Finite K (W ⊓ upTo one K 3 : Submodule K (A K)) := Submodule.finiteDimensional_of_le inf_le_left
  have : Module.Finite K (tops one W 2) := Module.Finite.map _ _
  have : Module.Finite K (tops one W 3) := Module.Finite.map _ _
  have mQ : ∀ {f}, f ∈ W → dg one f ≤ 2 → co one 2 f ∈ tops one W 2 := fun hf d => mem_tops.2 ⟨_, hf, d, rfl⟩
  have mQ' : ∀ {f}, f ∈ W → co one 3 f = 0 → co one 2 f ∈ tops one W 2 := fun {f} hf h => by
    have := mQ (low hf).1 (Nat.le_of_lt_succ (dg_lt (low hf).2 (by rw [map_sub, h, (form_T (c2 f hf).2).co]; simp) (by omega)))
    rwa [map_sub, (form_T (c2 f hf).2).co, if_neg (by omega), sub_zero] at this
  refine not_spanned h2 hd (fun q hq => ?_) h₁ h₂ hp p0 (fun hY hQ Cc hC => ?_) (S := {v | ∃ f ∈ W, ∃ g ∈ W,
    f * g ∈ W ∧ dg one f ≠ 0 ∧ dg one g ≠ 0 ∧ co one 4 (f * g) = net v}) (fun v ⟨f, hf, g, hg, m, f0, g0, hev⟩ => ?_)
    (fun a b c H => ?_)
  · obtain ⟨y, -, -, rfl⟩ := mem_tops.1 hq; exact (co_two_mem y).1
  · by_cases h0 : Cc = 0
    · simp [h0]
    obtain ⟨y₀, hy₀, d₀, rfl⟩ := mem_tops.1 hC
    obtain ⟨U', hU'⟩ : ∃ U', U' = W ⊓ LinearMap.ker (co one 3) := ⟨_, rfl⟩
    have leW : W ≤ U' ⊔ Submodule.span K {y₀} := fun y hy => by
      have := exists_rel (k := 2) (U := tops one W 3) (by omega) ![co one 3 y, co one 3 y₀]
        fun i => by fin_cases i; exacts [mem_tops.2 ⟨_, (low hy).1, (low hy).2, by rw [map_sub, (form_T (c2 y hy).2).co, if_neg (by omega), sub_zero]; rfl⟩, hC]
      obtain ⟨c, hc, i, hi⟩ := this
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have c0 : c 0 ≠ 0 := fun h => by fin_cases i <;> simp_all
      have e1 := congrArg (fun z => (c 0)⁻¹ • z) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ c0, one_smul, smul_zero] at e1
      refine mem_step.2 ⟨-((c 0)⁻¹ * c 1), y + ((c 0)⁻¹ * c 1) • y₀, hU' ▸ ⟨add_mem hy (W.smul_mem _ hy₀), ?_⟩, by
        rw [neg_smul]; abel⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul]; exact e1
    obtain ⟨f, hf, g, hg, m⟩ := r.exists_exit (hU' ▸ le_inf r.base_le fun y hy => by
      have := (Submodule.span_le (p := upTo one K 1)).2 (by
        rintro _ (rfl | ⟨i, rfl⟩)
        · change dg one (1 : A K) ≤ 1; simp [dg, gw]
        · change dg one (X i) ≤ 1; rw [dg, gw_X]; fin_cases i <;> simp [one]) hy
      exact co_of_lt (show dg one y < 3 by change dg one y ≤ 1 at this; omega)) leW fun h =>
        h0 (by have := (show y₀ ∈ W ⊓ LinearMap.ker (co one 3) from hU' ▸ h hy₀).2; simpa using this)
    obtain ⟨c, v, hv, hev⟩ := mem_step.1 m
    rw [hU'] at hf hg hv
    have k := congrArg (co one 3) hev
    rw [map_add, map_smul, hv.2, add_zero] at k
    have c3 : co one 3 (f * g) = co one 1 f * co one 2 g + co one 2 f * co one 1 g := by
      rw [co_apply, map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, ← co_apply, hf.2, hg.2]
      obtain ⟨-, -, a, ea⟩ := co_two_mem f; obtain ⟨-, -, b, eb⟩ := co_two_mem g
      simp only [mul_zero, zero_mul, add_zero, zero_add]; try ring
    rw [k, smul_eq_C_mul, c3, map_mul, map_add, map_mul, map_mul, hQ _ (mQ' hf.1 hf.2), hQ _ (mQ' hg.1 hg.2)]
    simp
  · obtain ⟨-, lf, -⟩ := co_two_mem f; obtain ⟨-, lg, -⟩ := co_two_mem g
    have dm := (c2 _ m).1
    have z : f ≠ 0 ∧ g ≠ 0 := ⟨fun h => f0 (by simp [h, dg]), fun h => g0 (by simp [h, dg])⟩
    rw [dg_mul z.1 z.2] at dm
    rw [co_four_mul f0 g0 ((c2 _ m).1)] at hev
    have t₁ : ∀ {y : A K} {d}, d < 4 → dg one y ≤ d → ∀ j, d < j → co one j y = 0 := fun _ h j hj =>
      co_of_lt (by omega)
    rcases (by omega : dg one f = 1 ∧ dg one g ≤ 3 ∨ dg one g = 1 ∧ dg one f ≤ 3 ∨ dg one f = 2 ∧ dg one g = 2) with
      H | H | H
    · rw [t₁ (y := f) (by omega) H.1.le 2 (by omega), t₁ (y := f) (by omega) H.1.le 3 (by omega), zero_mul, zero_mul,
        add_zero, add_zero] at hev
      exact .inr ⟨_, lf, _, mem_tops.2 ⟨g, hg, H.2, rfl⟩, hev⟩
    · rw [t₁ (y := g) (by omega) H.1.le 2 (by omega), t₁ (y := g) (by omega) H.1.le 3 (by omega), mul_zero, mul_zero,
        zero_add, zero_add] at hev
      exact .inr ⟨_, lg, _, mem_tops.2 ⟨f, hf, H.2, rfl⟩, by rw [mul_comm]; exact hev⟩
    · rw [t₁ (y := f) (by omega) H.1.le 3 (by omega), t₁ (y := g) (by omega) H.2.le 3 (by omega), mul_zero, zero_mul,
        zero_add, add_zero] at hev
      exact .inl ⟨_, mQ hf H.1.le, _, mQ hg H.2.le, hev⟩
  · let ψ : (Fin 3 → K) →ₗ[K] K := a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2
    have key : (inputs K (Fin 3) ⊔ Submodule.span K {y | ∃ f ∈ W, ∃ g ∈ W, f * g ∈ W ∧ dg one f ≠ 0 ∧ dg one g ≠ 0 ∧
        y = f * g}).map (co one 4) ≤ (LinearMap.ker ψ).map netMap := by
      rw [Submodule.map_sup, Submodule.map_span]
      refine sup_le (fun z ⟨y, hy, hz⟩ => ?_) (Submodule.span_le.2 ?_)
      · have := (Submodule.span_le (p := upTo one K 1)).2 (by
          rintro _ (rfl | ⟨i, rfl⟩)
          · change dg one (1 : A K) ≤ 1; simp [dg, gw]
          · change dg one (X i) ≤ 1; rw [dg, gw_X]; fin_cases i <;> simp [one]) hy
        rw [← hz, co_of_lt (show dg one y < 4 by change dg one y ≤ 1 at this; omega)]; exact zero_mem _
      · rintro _ ⟨_, ⟨f, hf, g, hg, m, f0, g0, rfl⟩, rfl⟩
        obtain ⟨v, hv⟩ := (c2 _ m).2
        exact ⟨v, H v ⟨f, hf, g, hg, m, f0, g0, hv.symm⟩, hv⟩
    have one' : ∀ j : Fin 3, ψ (Pi.single j 1) = 0 := fun j => by
      have hm : net (Pi.single j 1) ∈ (LinearMap.ker ψ).map netMap := by
        have := key ⟨_, le_span_products r le_rfl (hT ⟨Pi.single j 1, rfl⟩), rfl⟩
        change co one 4 (net (Pi.single j 1)) ∈ _ at this
        rwa [(form_net _).co, if_pos rfl] at this
      obtain ⟨u, hu, hu'⟩ := hm
      rw [← net_injective hu']; exact hu
    have := one' 0; have := one' 1; have := one' 2
    simp_all [ψ]

/-- The multiples of `p` and of `w²`. -/
noncomputable def shapeSpace (p w : A K) : Submodule K (A K) := (Ideal.span {p}).restrictScalars K ⊔ Submodule.span K {w ^ 2}

theorem mem_shapeSpace {p w z : A K} : z ∈ shapeSpace p w ↔ ∃ (y : A K) (c : K), z = p * y + C c * w ^ 2 := by
  rw [shapeSpace, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨y, c, by rw [smul_eq_C_mul, mul_comm y]⟩
  · rintro ⟨y, c, rfl⟩
    exact ⟨p * y, Ideal.mem_span_singleton'.2 ⟨y, mul_comm _ _⟩, C c * w ^ 2, by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _), rfl⟩

theorem form_lin {l : A K} (h : IsLin l) : Form one l 1 := by
  obtain ⟨a, b, c, rfl⟩ := h
  rw [Form, gw_one]; simp only [map_add, map_mul, gr_C, gr_X]; ring

theorem co_inputs {v : A K} (hv : v ∈ inputs K (Fin 3)) : ∀ d, 2 ≤ d → co one d v = 0 := fun d hd => by
  obtain ⟨c, r, -, hr⟩ := gr_inputs hv
  rw [co_apply, gw_one, hr]
  simp [Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X, show d ≠ 0 by omega, show 1 ≠ d by omega]

theorem co_low_B {l₁ l₂ b : A K} (h₁ : IsLin l₁) (h₂ : IsLin l₂)
    (hb : b ∈ inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂} ⊔ T K) :
    IsLin (co one 1 b) ∧ (∃ α : K, co one 2 b = C α * (l₁ * l₂)) ∧ co one 3 b = 0 := by
  obtain ⟨u, hu, G, hG, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hu
  have fp : Form one (l₁ * l₂) 2 := by
    have := form_lin h₁; have := form_lin h₂
    rw [Form, map_mul] at *; rw [‹gw one l₁ = _›, ‹gw one l₂ = _›]; simp only [map_mul]; ring
  have fG := form_T hG
  refine ⟨?_, ⟨c, ?_⟩, ?_⟩ <;> simp only [map_add, map_smul, fp.co, fG.co, co_inputs hv 2 le_rfl, co_inputs hv 3 (by omega)]
  · simpa using (co_two_mem v).2.1
  · simp [smul_eq_C_mul]
  · simp

theorem case_one (h2 : (2 : K) ≠ 0) {W : Submodule K (A K)} (r : Reach (inputs K (Fin 3)) 6 W) (hT : T K ≤ W)
    {l₁ l₂ : A K} (h₁ : IsLin l₁) (h₂ : IsLin l₂) (p0 : l₁ * l₂ ≠ 0)
    (r₁ : Reach (inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂}) 5 W)
    (c1 : ¬∀ y ∈ W, dg one y ≤ 4 ∧ co one 4 y ∈ T K) : False := by
  classical
  obtain ⟨fgW, dW⟩ := r.finrank_le (Submodule.fg_span (Set.toFinite _))
  have := Module.Finite.iff_fg.2 fgW
  have fin := finrank_inputs (K := K)
  have bd : ∃ M, ∀ y ∈ W, dg one y ≤ M := by
    obtain ⟨s, hs⟩ := fgW
    refine ⟨s.sup (dg one), fun y hy => ?_⟩
    rw [← hs] at hy
    exact (Submodule.span_le (p := upTo one K (s.sup (dg one)))).2 (fun z hz => Finset.le_sup (f := dg one) hz) hy
  have hM : ∀ y ∈ W, dg one y ≤ Nat.find bd := Nat.find_spec bd
  obtain ⟨Bs, hB⟩ : ∃ Bs, Bs = inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂} ⊔ T K := ⟨_, rfl⟩
  have W₁ := r₁.base_le
  have BW : Bs ≤ W := hB ▸ sup_le W₁ hT
  have fp : Form one (l₁ * l₂) 2 := by
    have := form_lin h₁; have := form_lin h₂
    rw [Form, map_mul] at *; rw [‹gw one l₁ = _›, ‹gw one l₂ = _›]; simp only [map_mul]; ring
  have dB : ∀ y ∈ Bs, dg one y ≤ 4 := fun y hy => by
    refine (show Bs ≤ upTo one K 4 from hB ▸ sup_le (sup_le ?_ ?_) ?_) hy
    · exact Submodule.span_le.2 (by
        rintro _ (rfl | ⟨i, rfl⟩)
        · change dg one (1 : A K) ≤ 4; simp [dg, gw]
        · change dg one (X i) ≤ 4; rw [dg, gw_X]; fin_cases i <;> simp [one])
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (fp.dg_le.trans (by norm_num))
    · exact fun y hy => (form_T hy).dg_le
  have c4B : ∀ y ∈ Bs, co one 4 y ∈ T K := fun y hy => by
    obtain ⟨u, hu, G, hG, rfl⟩ := Submodule.mem_sup.1 (hB ▸ hy)
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hu
    rw [map_add, map_add, map_smul, fp.co, co_inputs hv 4 (by omega), (form_T hG).co]; simpa using hG
  obtain ⟨H, HW, BH, nH, fac, oH⟩ : ∃ H : Submodule K (A K), H ≤ W ∧ Bs ≤ H ∧ ¬W ≤ H ∧
      (∀ f ∈ W, ∀ g ∈ W, f * g ∈ W → dg one f ≠ 0 → dg one g ≠ 0 → f ∈ H ∧ g ∈ H) ∧ (1 : A K) ∈ H := by
    have o : (1 : A K) ∈ W := r.base_le one_mem_inputs
    have dm : ∀ {f g : A K}, dg one f ≠ 0 → dg one g ≠ 0 → dg one (f * g) = dg one f + dg one g := fun hf hg =>
      dg_mul (fun h => hf (by simp [h, dg])) (fun h => hg (by simp [h, dg]))
    by_cases M5 : 5 ≤ Nat.find bd
    · refine ⟨W ⊓ upTo one K (Nat.find bd - 1), inf_le_left, le_inf BW fun y hy => (dB y hy).trans (by omega),
        fun h => ?_, fun f hf g hg m f0 g0 => ?_, ⟨o, by change dg one (1 : A K) ≤ _; simp [dg, gw]⟩⟩
      · have := Nat.find_min bd (show Nat.find bd - 1 < Nat.find bd by omega)
        push Not at this
        obtain ⟨y, hy, dy⟩ := this
        exact absurd (h hy).2 (by change ¬dg one y ≤ _; omega)
      · have := hM _ m; rw [dm f0 g0] at this
        exact ⟨⟨hf, show dg one f ≤ _ by omega⟩, ⟨hg, show dg one g ≤ _ by omega⟩⟩
    · refine ⟨W ⊓ (upTo one K 4 ⊓ (T K).comap (co one 4)), inf_le_left, le_inf BW (le_inf (fun y hy => dB y hy) c4B),
        fun h => c1 fun y hy => ⟨(h hy).2.1, (h hy).2.2⟩, fun f hf g hg m f0 g0 => ?_, ⟨o, by
          change dg one (1 : A K) ≤ 4; simp [dg, gw], by
          change co one 4 (1 : A K) ∈ T K; rw [co_apply, gw_one]; simp [Polynomial.coeff_one, zero_mem]⟩⟩
      have := hM _ m; rw [dm f0 g0] at this
      exact ⟨⟨hf, show dg one f ≤ 4 by omega, by change co one 4 f ∈ T K; rw [co_of_lt (by omega)]; exact zero_mem _⟩,
        ⟨hg, show dg one g ≤ 4 by omega, by change co one 4 g ∈ T K; rw [co_of_lt (by omega)]; exact zero_mem _⟩⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Bs ⊓ LinearMap.ker (cz (K := K)) := ⟨_, rfl⟩
  have oB : (1 : A K) ∈ Bs := hB ▸ Submodule.mem_sup_left (Submodule.mem_sup_left one_mem_inputs)
  have split : ∀ {f : A K}, f ∈ Bs → f - cz f • 1 ∈ E := fun hf => hE ▸ ⟨sub_mem hf (Bs.smul_mem _ oB), by
    simp [LinearMap.mem_ker, map_sub, map_smul, cz]⟩
  have prodB : ∀ {f g : A K}, f ∈ Bs → g ∈ Bs → f * g ∈ Bs ⊔ E * E := fun {f g} hf hg => by
    have hfg : f * g = (cz f * cz g) • 1 + cz f • (g - cz g • 1) + cz g • (f - cz f • 1) + (f - cz f • 1) * (g - cz g • 1) := by
      simp only [smul_eq_C_mul, mul_one, map_mul]; ring
    rw [hfg]
    exact add_mem (add_mem (add_mem (Submodule.mem_sup_left (Bs.smul_mem _ oB)) (Submodule.mem_sup_left (Bs.smul_mem _
      (sub_mem hg (Bs.smul_mem _ oB))))) (Submodule.mem_sup_left (Bs.smul_mem _ (sub_mem hf (Bs.smul_mem _ oB)))))
      (Submodule.mem_sup_right (Submodule.mul_mem_mul (split hf) (split hg)))
  have chain : ∀ {n U}, Reach (inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂}) n U → U ≤ W →
      (U ≤ Bs ⊔ E * E ∧ U ⊓ H ≤ Bs) ∨ ∃ ρ ∈ E * E, ρ ∈ H ∧ ρ ∉ Bs := by
    intro n U h hU
    induction h with
    | base => exact .inl ⟨le_sup_of_le_left (hB ▸ le_sup_left), inf_le_left.trans (hB ▸ le_sup_left)⟩
    | @step k U f g h hf hg ih =>
      rcases ih (le_sup_left.trans hU) with ⟨le, leH⟩ | H'
      swap; · exact .inr H'
      have fgU : f * g ∈ Bs ⊔ E * E := by
        by_cases c : dg one f = 0 ∨ dg one g = 0
        · rcases c with c | c
          · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
            rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ a (le hg)
          · obtain ⟨a, rfl⟩ := eq_C_of_dg one_ne c
            rw [mul_comm f, ← smul_eq_C_mul]; exact Submodule.smul_mem _ a (le hf)
        push Not at c
        obtain ⟨fH, gH⟩ := fac f (hU (Submodule.mem_sup_left hf)) g (hU (Submodule.mem_sup_left hg)) (hU (new_mem _ _)) c.1 c.2
        exact prodB (leH ⟨hf, fH⟩) (leH ⟨hg, gH⟩)
      have le' : U ⊔ Submodule.span K {f * g} ≤ Bs ⊔ E * E := sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 fgU)
      by_cases h' : (U ⊔ Submodule.span K {f * g}) ⊓ H ≤ Bs
      · exact .inl ⟨le', h'⟩
      · obtain ⟨y, ⟨hy, yH⟩, yB⟩ := SetLike.not_le_iff_exists.1 h'
        obtain ⟨b, hb, ρ, hρ, rfl⟩ := Submodule.mem_sup.1 (le' hy)
        exact .inr ⟨ρ, hρ, by simpa using sub_mem yH (BH hb), fun h => yB (add_mem hb h)⟩
  have czE : ∀ {ρ}, ρ ∈ E * E → cz ρ = 0 := fun h => Submodule.mul_induction_on h (fun a ha b hb => by
      rw [hE] at ha hb; rw [cz_apply, map_mul, ← cz_apply, ← cz_apply, ha.2, zero_mul])
    fun _ _ h h' => by rw [map_add, h, h', add_zero]
  obtain ⟨ρ, hρ, Hle⟩ : ∃ ρ ∈ E * E, H ≤ Bs ⊔ Submodule.span K {ρ} := by
    rcases chain r₁ le_rfl with ⟨-, le⟩ | ⟨ρ, hρ, ρH, ρBs⟩
    · exact ⟨0, zero_mem _, by simpa [inf_eq_right.2 HW] using le⟩
    refine ⟨ρ, hρ, ?_⟩
    have : FiniteDimensional K H := Submodule.finiteDimensional_of_le HW
    have : FiniteDimensional K (T K) := LinearMap.finiteDimensional_range _
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne HW fun h => nH (h ▸ le_rfl))
    have : FiniteDimensional K Bs := Submodule.finiteDimensional_of_le BW
    have fB : 8 ≤ Module.finrank K Bs := by
      have : Module.Finite K (inputs K (Fin 3)) := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.toFinite _))
      have pn : l₁ * l₂ ∉ inputs K (Fin 3) := fun h => by
        have := co_inputs h 2 le_rfl; rw [fp.co, if_pos rfl] at this; exact p0 this
      have e₁ := Submodule.finrank_sup_add_finrank_inf_eq (inputs K (Fin 3)) (Submodule.span K {l₁ * l₂})
      have d₁ : inputs K (Fin 3) ⊓ Submodule.span K {l₁ * l₂} = ⊥ := by
        rw [eq_bot_iff]; intro y ⟨hy, hy'⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy'
        by_contra h0
        exact pn ((Submodule.smul_mem_iff _ fun hc => h0 (by simp [hc])).1 hy)
      rw [d₁, finrank_bot, finrank_span_singleton p0] at e₁
      have e₂ := Submodule.finrank_sup_add_finrank_inf_eq (inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂}) (T K)
      have d₂ : (inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂}) ⊓ T K = ⊥ := by
        rw [eq_bot_iff]; rintro y ⟨hy, hy'⟩
        obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
        have := (form_T hy').co 4
        rw [if_pos rfl, map_add, map_smul, fp.co, co_inputs hv 4 (by omega)] at this
        simpa using this.symm
      rw [d₂, finrank_bot, finrank_T] at e₂
      have := four_le_inputs (K := K)
      rw [hB]; omega
    have e₃ := Submodule.finrank_sup_add_finrank_inf_eq Bs (Submodule.span K {ρ})
    have d₃ : Bs ⊓ Submodule.span K {ρ} = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨hy, hy'⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy'
      by_contra h0
      exact ρBs ((Submodule.smul_mem_iff _ fun hc => h0 (by simp [hc])).1 hy)
    have ρ0 : ρ ≠ 0 := fun h => ρBs (h ▸ zero_mem _)
    rw [d₃, finrank_bot, finrank_span_singleton ρ0] at e₃
    have hle : Bs ⊔ Submodule.span K {ρ} ≤ H := sup_le BH ((Submodule.span_singleton_le_iff_mem _ _).2 ρH)
    have w : Module.finrank K W ≤ 10 := dW.trans (Nat.add_le_add_right fin 6)
    have w' : 10 ≤ Module.finrank K ↥(Bs ⊔ Submodule.span K {ρ}) + 1 := by omega
    exact (Submodule.eq_of_le_of_finrank_le hle (Nat.le_of_lt_succ (lt.trans_le (w.trans w')))).ge
  -- the parts of the products
  have coρ : co one 1 ρ = 0 ∧ ∃ lam : A K, co one 3 ρ = l₁ * l₂ * lam := by
    refine Submodule.mul_induction_on hρ (fun a ha b hb => ?_) fun x y ⟨h₁', m₁, e₁'⟩ ⟨h₂', m₂, e₂'⟩ =>
      ⟨by rw [map_add, h₁', h₂', add_zero], m₁ + m₂, by rw [map_add, e₁', e₂']; ring⟩
    rw [hE] at ha hb
    obtain ⟨-, ⟨α, eα⟩, -⟩ := co_low_B h₁ h₂ (hB ▸ ha.1)
    obtain ⟨-, ⟨β, eβ⟩, -⟩ := co_low_B h₁ h₂ (hB ▸ hb.1)
    have c1 := co_low_mul (LinearMap.mem_ker.1 ha.2) (LinearMap.mem_ker.1 hb.2)
    refine ⟨c1.1, C α * co one 1 b + C β * co one 1 a, ?_⟩
    rw [c1.2.2, eα, eβ]; ring
  obtain ⟨lam, elam⟩ := coρ.2
  have shapeH : ∀ f ∈ H, cz f = 0 → ∃ α γ : K, co one 2 f = C α * (l₁ * l₂) + C γ * co one 2 ρ ∧
      (∃ μ, co one 3 f = l₁ * l₂ * μ) := fun f hf _ => by
    obtain ⟨c, b, hb, rfl⟩ := mem_step.1 (Hle hf)
    obtain ⟨-, ⟨α, eα⟩, e3⟩ := co_low_B h₁ h₂ (hB ▸ hb)
    refine ⟨α, c, ?_, C c * lam, ?_⟩
    · rw [map_add, map_smul, eα, smul_eq_C_mul]; ring
    · rw [map_add, map_smul, e3, elam, smul_eq_C_mul]; ring
  have inS : T K ≤ shapeSpace (l₁ * l₂) (co one 2 ρ) := fun G hG => by
    have m := le_span_normalized one_mem_inputs oH r le_rfl fac (hT hG)
    have := (Submodule.map_mono (f := co one 4) (show inputs K (Fin 3) ⊔ Submodule.span K {y | ∃ f ∈ H, ∃ g ∈ H,
      cz f = 0 ∧ cz g = 0 ∧ y = f * g} ≤ (shapeSpace (l₁ * l₂) (co one 2 ρ)).comap (co one 4) from sup_le (fun v hv => by
        rw [Submodule.mem_comap, co_inputs hv 4 (by omega)]; exact zero_mem _) (Submodule.span_le.2 ?_))) ⟨G, m, rfl⟩
    · obtain ⟨y, hy, hy'⟩ := this
      rw [SetLike.mem_coe, Submodule.mem_comap] at hy
      have e4 := (form_T hG).co 4
      rw [if_pos rfl] at e4
      rw [← e4, ← hy']; exact hy
    · rintro _ ⟨f, hf, g, hg, f0, g0, rfl⟩
      obtain ⟨α, γ, e2, μ, e3⟩ := shapeH f hf f0
      obtain ⟨α', γ', e2', μ', e3'⟩ := shapeH g hg g0
      rw [SetLike.mem_coe, Submodule.mem_comap, co_four_low f0 g0, e2, e2', e3, e3', mem_shapeSpace]
      exact ⟨co one 1 f * μ' + μ * co one 1 g + C α * (C α' * (l₁ * l₂) + C γ' * co one 2 ρ) + C γ * C α' * co one 2 ρ,
        γ * γ', by simp only [map_mul]; ring⟩
  refine PlaneSix.not_shape h2 h₁ h₂ (w := co one 2 ρ) fun G hG => mem_shapeSpace.1 (inS ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl
  · exact ⟨![1, 0, 0], show net _ = _ by simp [net, F]⟩
  · exact ⟨![0, 1, 0], show net _ = _ by simp [net, F]⟩
  · exact ⟨![0, 0, 1], show net _ = _ by simp [net, F]⟩

open PlaneSix in
/-- STATUS: Over any field of characteristic not 2, a division-free program from free `σ, t, e` to the double
`(e³ σ, F², t² F - F² - e³ σ)`, `F = σ e - (e + t)²`, of a state of the slope plane has at least seven multiplications. -/
theorem seven_le_plane_any (h2 : (2 : K) ≠ 0) {k : ℕ} {W : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) k W)
    (hE : t ^ 2 * F - F ^ 2 - e ^ 3 * σ ∈ W) (hF : F ^ 2 ∈ W) (hS : e ^ 3 * σ ∈ W) : 7 ≤ k := by
  by_contra hk
  obtain ⟨W, r, le⟩ := h.pad (j := 6) (by omega)
  have hT : T K ≤ W := by
    rintro _ ⟨v, rfl⟩
    have a := le hF; have b := le hS
    have c : t ^ 2 * F ∈ W := by convert add_mem (add_mem (le hE) a) b using 1; ring
    change C (v 0) * F ^ 2 + C (v 1) * (t ^ 2 * F) + C (v 2) * (e ^ 3 * σ) ∈ W
    simp only [← smul_eq_C_mul]
    exact add_mem (add_mem (W.smul_mem _ a) (W.smul_mem _ c)) (W.smul_mem _ b)
  obtain ⟨W₁, r₁, r'⟩ := Reach.split (i := 1) (k := 5) r
  obtain ⟨W₀, f₁, g₁, r₀, hf₁, hg₁, rfl⟩ := r₁.succ_inv
  obtain rfl := r₀.zero_inv
  obtain ⟨c₁, l₁, hl₁, e₁⟩ := gr_inputs hf₁
  obtain ⟨c₂, l₂, hl₂, e₂⟩ := gr_inputs hg₁
  have fl₁ := form_lin hl₁; have fl₂ := form_lin hl₂
  have ef : ∀ {f : A K} {c l}, gr f = Polynomial.C (C c) + Polynomial.C l * Polynomial.X → f = C c + l := fun {f c l} hg => by
    rw [← eval_one_gr f, hg]; simp
  have eW₁ : inputs K (Fin 3) ⊔ Submodule.span K {f₁ * g₁} = inputs K (Fin 3) ⊔ Submodule.span K {l₁ * l₂} := by
    have d : f₁ * g₁ - l₁ * l₂ ∈ inputs K (Fin 3) := by
      rw [ef e₁, ef e₂]
      have m₁ := IsLin.mem_inputs hl₁
      have m₂ := IsLin.mem_inputs hl₂
      have : C c₁ * C c₂ + C c₁ * l₂ + C c₂ * l₁ ∈ inputs K (Fin 3) := by
        refine add_mem (add_mem ?_ ?_) ?_
        · rw [← map_mul, ← mul_one (C _), ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ one_mem_inputs
        · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ m₂
        · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ m₁
      convert this using 1; ring
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
    · rw [← sub_add_cancel (f₁ * g₁) (l₁ * l₂)]; exact add_mem (Submodule.mem_sup_left d) (new_mem _ _)
    · rw [← sub_sub_cancel (f₁ * g₁) (l₁ * l₂)]; exact sub_mem (new_mem _ _) (Submodule.mem_sup_left d)
  rw [eW₁] at r'
  by_cases p0 : l₁ * l₂ = 0
  · rw [p0, Submodule.span_singleton_eq_bot.2 rfl, sup_bot_eq] at r'
    exact absurd (six_le_plane h2 r' (le hE) (le hF) (le hS)) (by omega)
  by_cases c2 : ∀ y ∈ W, dg one y ≤ 4 ∧ co one 4 y ∈ T K
  · have pW : l₁ * l₂ ∈ W := r'.base_le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have fp : Form one (l₁ * l₂) 2 := by rw [Form, map_mul, fl₁, fl₂]; simp only [map_mul]; ring
    exact case_two h2 r hT hl₁ hl₂ (fp.mem_tops pW) p0 c2
  · exact case_one h2 r hT hl₁ hl₂ p0 r' c2

/-- STATUS: Over any field of characteristic not 2, seven is the least number of multiplications of a division-free program from free
`σ, t, e` to `e³ σ, F², t² F - F² - e³ σ` (the slope plane without `η`, at a constant scale). -/
theorem isLeast_seven_plane (h2 : (2 : K) ≠ 0) : IsLeast {k | ∃ W : Submodule K (A K), Reach (inputs K (Fin 3)) k W ∧
    t ^ 2 * F - F ^ 2 - e ^ 3 * σ ∈ W ∧ F ^ 2 ∈ W ∧ e ^ 3 * σ ∈ W} 7 := by
  refine ⟨?_, fun k ⟨W, h, a, b, c⟩ => seven_le_plane_any h2 h a b c⟩
  obtain ⟨W, hW, a, b, c⟩ := exists_plane_seven (K := K)
  exact ⟨W, hW, by simpa [F] using a, by simpa [F] using b, by simpa [F] using c⟩

/-- STATUS: Over any field of characteristic not 2, a division-free program from free `σ, t, e, η` to the double
`(e³ σ, F², t² F - F² - e³ σ, η F)` of the slope plane with its scale `η` has at least eight multiplications. -/
theorem eight_le_plane_any (h2 : (2 : K) ≠ 0) {k : ℕ} {W : Submodule K (B K)} (h : Reach (inputs K (Fin 4)) k W)
    (hS : incl (e ^ 3 * σ) ∈ W) (hF : incl (F ^ 2) ∈ W) (hE : incl (t ^ 2 * F - F ^ 2 - e ^ 3 * σ) ∈ W)
    (hη : X 3 * incl F ∈ W) : 8 ≤ k := by
  rcases remove_Z h with ⟨V, -, hV⟩ | ⟨p, c, j, hc, rfl, hV⟩
  · exfalso
    obtain ⟨v, -, a, ha⟩ := hV _ hη
    have e0 := congrArg (substZ 0) ha
    have e1 := congrArg (substZ 1) ha
    simp only [map_mul, map_add, map_smul, substZ_incl, substZ_z, mul_zero, zero_mul, smul_zero, add_zero] at e0
    simp only [map_mul, map_add, map_smul, substZ_incl, substZ_z, one_mul, smul_eq_C_mul, mul_one] at e1
    rw [← e0, zero_add] at e1
    have k₁ := congrArg (ev 1 0 0) e1
    have k₂ := congrArg (ev 0 1 0) e1
    simp [F, planeF] at k₁ k₂
    grind
  · obtain ⟨V, hVr, hm⟩ := hV 0
    have := seven_le_plane_any h2 hVr (by simpa [substZ_incl] using hm _ hE) (by simpa [substZ_incl] using hm _ hF)
      (by simpa [substZ_incl] using hm _ hS)
    omega

end NistP.LowerBound.PlaneProducts
