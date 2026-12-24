import NistP.Formulas.LowerBound.Sums
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Counting squares: the model, degrees and leading forms

The results are in `NistP.Formulas.LowerBound.Squares`.
-/
namespace NistP.LowerBound

section Model
variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- `SqReach V₀ m s V`: `V` is the space of values known after a program of `m` products and `s` squares from `V₀`. -/
inductive SqReach (V₀ : Submodule K R) : ℕ → ℕ → Submodule K R → Prop
  | base : SqReach V₀ 0 0 V₀
  | sq {m s : ℕ} {V : Submodule K R} {f : R} :
      SqReach V₀ m s V → f ∈ V → SqReach V₀ m (s + 1) (V ⊔ Submodule.span K {f * f})
  | mul {m s : ℕ} {V : Submodule K R} {f g : R} :
      SqReach V₀ m s V → f ∈ V → g ∈ V → SqReach V₀ (m + 1) s (V ⊔ Submodule.span K {f * g})

variable {V₀ V : Submodule K R} {m s k : ℕ}

theorem SqReach.reach (h : SqReach V₀ m s V) : Reach V₀ (m + s) V := by
  induction h with
  | base => exact .base
  | sq _ hf ih => exact ih.step hf hf
  | mul _ hf hg ih => exact Nat.add_right_comm .. ▸ ih.step hf hg

theorem SqReach.map {K' S : Type*} [Field K'] [CommRing S] [Algebra K' S] (φ : R →+* S) (σ : K → K')
    (hφ : ∀ (c : K) (y : R), φ (c • y) = σ c • φ y) {W₀ : Submodule K' S} (h₀ : ∀ y ∈ V₀, φ y ∈ W₀)
    (h : SqReach V₀ m s V) : ∃ W, SqReach W₀ m s W ∧ ∀ y ∈ V, φ y ∈ W := by
  induction h with
  | base => exact ⟨W₀, .base, h₀⟩
  | sq _ hf ih =>
    obtain ⟨W, hW, le⟩ := ih
    refine ⟨_, hW.sq (le _ hf), fun y hy => ?_⟩
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    exact mem_step.2 ⟨σ c, φ v, le v hv, by rw [map_add, hφ, map_mul]⟩
  | mul _ hf hg ih =>
    obtain ⟨W, hW, le⟩ := ih
    refine ⟨_, hW.mul (le _ hf) (le _ hg), fun y hy => ?_⟩
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    exact mem_step.2 ⟨σ c, φ v, le v hv, by rw [map_add, hφ, map_mul]⟩

theorem finrank_step [FiniteDimensional K V] (w : R) : FiniteDimensional K ↥(V ⊔ Submodule.span K {w}) ∧
    Module.finrank K ↥(V ⊔ Submodule.span K {w}) ≤ Module.finrank K V + 1 := by
  have : FiniteDimensional K (Submodule.span K {w}) := FiniteDimensional.span_singleton K w
  exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left ((finrank_span_le_card {w}).trans (by simp)) _)⟩

/-- A space `U` of at most `k` more dimensions than `V₀` that products `f g` with `r f g` build from `V₀`. -/
structure Built (r : R → R → Prop) (V₀ : Submodule K R) (k : ℕ) (U : Submodule K R) : Prop where
  le : V₀ ≤ U
  fin : FiniteDimensional K U
  rank : Module.finrank K U ≤ Module.finrank K V₀ + k
  gen : ∀ W, V₀ ≤ W → (∀ f ∈ W, ∀ g ∈ W, r f g → f ∈ U → g ∈ U → f * g ∈ U → f * g ∈ W) → U ≤ W

theorem Built.base {r : R → R → Prop} [FiniteDimensional K V₀] : Built r V₀ 0 V₀ :=
  ⟨le_rfl, inferInstance, le_rfl, fun _ h _ => h⟩

theorem Built.step {r : R → R → Prop} {U : Submodule K R} (h : Built r V₀ k U) {f g : R} (hr : r f g) (hf : f ∈ U)
    (hg : g ∈ U) : Built r V₀ (k + 1) (U ⊔ Submodule.span K {f * g}) := by
  have := h.fin
  refine ⟨h.le.trans le_sup_left, (finrank_step _).1, (finrank_step _).2.trans (Nat.succ_le_succ h.rank),
    fun W h₀ hW => ?_⟩
  have old : ∀ {v}, v ∈ U → v ∈ U ⊔ Submodule.span K {f * g} := fun h => Submodule.mem_sup_left h
  have le := h.gen W h₀ fun a ha b hb hr ma mb mab => hW a ha b hb hr (old ma) (old mb) (old mab)
  exact sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2
    (hW f (le hf) g (le hg) hr (old hf) (old hg) (new_mem _ _)))

theorem Reach.built [FiniteDimensional K V₀] (h : Reach V₀ k V) : Built (fun _ _ => True) V₀ k V := by
  induction h with
  | base => exact .base
  | step _ hf hg ih => exact ih.step trivial hf hg

/-- A product is a difference of two squares. -/
theorem SqReach.built [FiniteDimensional K V₀] (h2 : (2 : K) ≠ 0) (h : SqReach V₀ m s V) :
    ∃ U, Built Eq V₀ (2 * m + s) U ∧ V ≤ U := by
  induction h with
  | base => exact ⟨_, .base, le_rfl⟩
  | sq _ hf ih =>
    obtain ⟨U, hU, le⟩ := ih
    exact ⟨_, hU.step rfl (le hf) (le hf), sup_le_sup_right le _⟩
  | @mul m s V f g _ hf hg ih =>
    obtain ⟨U, hU, le⟩ := ih
    have h₁ := hU.step rfl (add_mem (le hf) (le hg)) (add_mem (le hf) (le hg))
    have m₂ : f - g ∈ U ⊔ Submodule.span K {(f + g) * (f + g)} := Submodule.mem_sup_left (sub_mem (le hf) (le hg))
    refine ⟨_, (show 2 * m + s + 1 + 1 = 2 * (m + 1) + s by omega) ▸ h₁.step rfl m₂ m₂,
      sup_le (le.trans (le_sup_left.trans le_sup_left)) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩
    rw [← Submodule.smul_mem_iff _ (mul_ne_zero h2 h2)]
    convert sub_mem (Submodule.mem_sup_left (new_mem U _)) (new_mem _ ((f - g) * (f - g))) using 1
    rw [Algebra.smul_def, map_mul, map_ofNat]; ring

end Model

open MvPolynomial Module

variable {K : Type*} [Field K]

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)
local notation "T" => (Polynomial.X : Polynomial (A _))
local notation "κ" => Polynomial.C

/-- What is known at the start of a period: `1, X, N, L` and `g = N²`. -/
noncomputable def period (K : Type*) [Field K] : Submodule K (A K) := inputs K (Fin 3) ⊔ Submodule.span K {n ^ 2}

instance : FiniteDimensional K (period K) := by
  have : FiniteDimensional K (inputs K (Fin 3)) :=
    FiniteDimensional.span_of_finite K ((Set.finite_range _).insert _)
  exact (finrank_step _).1

/-- The results of a period, `X', N', L'` and `g' = N'²`, are known. -/
def EndsPeriod (V : Submodule K (A K)) : Prop :=
  dblX x n l ∈ V ∧ dblN x n l ∈ V ∧ dblL x n l ∈ V ∧ dblN x n l ^ 2 ∈ V

namespace Squares

/-! ## Degrees and leading forms -/

/-- The degrees of `X, N, L`. -/
def wt : Fin 3 → ℕ := ![2, 1, 2]

noncomputable def φ : A K →ₐ[K] Polynomial (A K) := aeval fun i => κ (X i) * T ^ wt i

/-- The part of degree `d`. -/
noncomputable def co (d : ℕ) : A K →ₗ[K] A K where
  toFun u := (φ u).coeff d
  map_add' u v := by simp
  map_smul' c u := by simp

/-- Polynomials of degree at most `d`. -/
def Le (d : ℕ) : Submodule K (A K) where
  carrier := {u | ∀ e, d < e → co e u = 0}
  add_mem' hu hv e he := by rw [map_add, hu e he, hv e he, add_zero]
  zero_mem' e _ := map_zero _
  smul_mem' c u hu e he := by rw [map_smul, hu e he, smul_zero]

/-- Forms of degree `d`. -/
def Hom (d : ℕ) (t : A K) : Prop := φ t = κ t * T ^ d

variable {d e : ℕ} {u v t s p : A K}

theorem φ_C (c : K) : φ (C c : A K) = κ (C c) := by simp [φ, Polynomial.algebraMap_apply]

theorem eval_φ (u : A K) : (φ u).eval 1 = u := by
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => rw [map_mul, Polynomial.eval_mul, hf]; simp [φ]

theorem mem_Le : u ∈ Le d ↔ (φ u).natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.symm

theorem Le_mono (h : d ≤ e) : (Le d : Submodule K (A K)) ≤ Le e := fun _ hu i hi => hu i (by omega)

theorem Le_mul (hu : u ∈ Le d) (hv : v ∈ Le e) : u * v ∈ Le (d + e) := by
  rw [mem_Le] at *
  rw [map_mul]
  exact Polynomial.natDegree_mul_le.trans (add_le_add hu hv)

theorem co_mul (hu : u ∈ Le d) (hv : v ∈ Le e) : co (d + e) (u * v) = co d u * co e v := by
  change (φ (u * v)).coeff _ = _
  rw [map_mul]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le (mem_Le.1 hu) (mem_Le.1 hv)

theorem co_mul_sum (d : ℕ) (u v : A K) : co d (u * v) = ∑ i ∈ Finset.range (d + 1), co i u * co (d - i) v := by
  change (φ (u * v)).coeff d = _
  rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem down (hu : u ∈ Le (d + 1)) (h : co (d + 1) u = 0) : u ∈ Le d := fun i hi => by
  rcases (show d + 1 = i ∨ d + 1 < i by omega) with rfl | hi
  exacts [h, hu i hi]

theorem Hom.co (h : Hom d t) (e : ℕ) : co e t = if e = d then t else 0 := by
  change (φ t).coeff e = _
  rw [h, Polynomial.coeff_C_mul_X_pow]

theorem Hom.le (h : Hom d t) : t ∈ Le d := fun i hi => by rw [h.co, ite_eq_right (by omega)]
theorem Hom.zero : Hom d (0 : A K) := by simp [Hom]
theorem Hom.C (c : K) : Hom 0 (C c : A K) := by simp [Hom]
theorem Hom.X (i : Fin 3) : Hom (wt i) (X i : A K) := by simp [Hom, φ]
theorem Hom.add (h : Hom d t) (h' : Hom d s) : Hom d (t + s) := by
  rw [Hom, map_add, h, h', map_add]; ring
theorem Hom.sub (h : Hom d t) (h' : Hom d s) : Hom d (t - s) := by
  rw [Hom, map_sub, h, h', map_sub]; ring
theorem Hom.mul (h : Hom d t) (h' : Hom e s) : Hom (d + e) (t * s) := by
  rw [Hom, map_mul, h, h', map_mul]; ring
theorem Hom.C_mul (h : Hom d t) (c : K) : Hom d (MvPolynomial.C c * t) := by
  simpa using (Hom.C c).mul h

theorem Hom.eq (h : Hom d t) : φ t = κ t * T ^ d := h
theorem hom_x : Hom 2 (x : A K) := Hom.X 0
theorem hom_n : Hom 1 (n : A K) := Hom.X 1
theorem hom_l : Hom 2 (l : A K) := Hom.X 2

attribute [irreducible] Hom

theorem co_C (c : K) : co d (C c : A K) = if d = 0 then C c else 0 := (Hom.C c).co d

theorem co_mul_X (u : A K) (i : Fin 3) : co d (u * X i) = if wt i ≤ d then co (d - wt i) u * X i else 0 := by
  change (φ (u * X i)).coeff d = _
  rw [map_mul, (Hom.X i).eq, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  rfl

theorem hom_co (d : ℕ) (u : A K) : Hom d (co d u) := by
  induction u using MvPolynomial.induction_on generalizing d with
  | C c => rw [co_C]; split_ifs with h; exacts [h ▸ Hom.C c, .zero]
  | add f g hf hg => rw [map_add]; exact (hf d).add (hg d)
  | mul_X f i hf =>
    rw [co_mul_X]
    split_ifs with h
    · simpa [Nat.sub_add_cancel h] using (hf (d - wt i)).mul (Hom.X i)
    · exact .zero

theorem co_low (u : A K) : (∃ c, co 0 u = C c) ∧ (∃ c, co 1 u = C c * n) ∧
    ∃ a b c, co 2 u = C a * x + C b * l + C c * n ^ 2 := by
  induction u using MvPolynomial.induction_on with
  | C c => exact ⟨⟨c, by simp [co_C]⟩, ⟨0, by simp [co_C]⟩, 0, 0, 0, by simp [co_C]⟩
  | add f g hf hg =>
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, a₁, a₂, a₃, ha⟩ := hf
    obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩, b₁, b₂, b₃, hb⟩ := hg
    exact ⟨⟨c + c', by simp [hc, hc']⟩, ⟨d + d', by simp [hd, hd', add_mul]⟩, a₁ + b₁, a₂ + b₂, a₃ + b₃, by
      simp only [map_add, ha, hb]; ring⟩
  | mul_X f i hf =>
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, -⟩ := hf
    simp only [co_mul_X]
    fin_cases i
    · exact ⟨⟨0, by simp [wt]⟩, ⟨0, by simp [wt]⟩, c, 0, 0, by simp [wt, hc]⟩
    · exact ⟨⟨0, by simp [wt]⟩, ⟨c, by simp [wt, hc]⟩, 0, 0, d, by simp [wt, hd, pow_two, mul_assoc]⟩
    · exact ⟨⟨0, by simp [wt]⟩, ⟨0, by simp [wt]⟩, 0, c, 0, by simp [wt, hc]⟩

theorem eq_C (hu : u ∈ Le 0) : ∃ c, u = C c := by
  obtain ⟨⟨c, hc⟩, -⟩ := co_low u
  exact ⟨c, by rw [← eval_φ u, Polynomial.eq_C_of_natDegree_le_zero (mem_Le.1 hu), Polynomial.eval_C]; exact hc⟩

theorem sub_co (hu : u ∈ Le (d + 1)) : u - co (d + 1) u ∈ Le d :=
  down (sub_mem hu (hom_co _ u).le) (by rw [map_sub, (hom_co _ u).co, ite_eq_left rfl, sub_self])

theorem period_eq : period K = Le 2 := by
  have hx : Hom 2 (x : A K) := hom_x
  have hn : Hom 1 (n : A K) := Hom.X 1
  have hl : Hom 2 (l : A K) := Hom.X 2
  refine le_antisymm (sup_le (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (pow_two (n : A K) ▸ (hn.mul hn).le))) fun u hu => ?_
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact Le_mono (by norm_num) (Hom.C 1).le
    · fin_cases i
      exacts [hx.le, Le_mono one_le_two hn.le, hl.le]
  · have h₁ := sub_co hu
    obtain ⟨c, hc⟩ := eq_C (sub_co h₁)
    obtain ⟨-, -, a₁, a₂, a₃, h₂⟩ := co_low u
    obtain ⟨-, ⟨b, hb⟩, -⟩ := co_low (u - co 2 u)
    have m : ∀ i, X i ∈ period K := fun i => Submodule.mem_sup_left (X_mem_inputs i)
    have : u = C c + b • n + (a₁ • x + a₂ • l + a₃ • n ^ 2) := by
      simp only [smul_eq_C_mul]
      rw [← h₂, ← hb, ← hc]; ring
    rw [this]
    exact add_mem (add_mem (Submodule.mem_sup_left (C_mem_inputs c)) (Submodule.smul_mem _ _ (m 1)))
      (add_mem (add_mem (Submodule.smul_mem _ _ (m 0)) (Submodule.smul_mem _ _ (m 2)))
        (Submodule.smul_mem _ _ (new_mem _ _)))

theorem cofactor (ht : Hom d t) (hp : Hom e p) (p0 : p ≠ 0) (h : t = p * s) (t0 : t ≠ 0) :
    e ≤ d ∧ s = co (d - e) s := by
  have e₁ : t = (κ p * φ s * T ^ e).coeff d := by
    have := ht.co d
    rw [ite_eq_left rfl] at this
    rw [← this]
    change (φ t).coeff d = _
    rw [h, map_mul, hp.eq, mul_right_comm]
  rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul] at e₁
  split_ifs at e₁ with hle
  · exact ⟨hle, mul_left_cancel₀ p0 (h.symm.trans e₁)⟩
  · exact absurd e₁ t0

/-! ## The primes `L² - c N² X` -/

/-- `X'`, `D` and `E` are `P 2`, `P 3` and `P 1`. -/
noncomputable def P (c : K) : A K := l ^ 2 - C c * n ^ 2 * x

theorem hom_P (c : K) : Hom 4 (P c) := by
  have hx : Hom 2 (x : A K) := hom_x
  have hn : Hom 1 (n : A K) := Hom.X 1
  have hl : Hom 2 (l : A K) := Hom.X 2
  rw [P, pow_two, pow_two]
  exact (hl.mul hl).sub (((hn.mul hn).C_mul c).mul hx)

theorem ev_P (c a b e : K) : ev a b e (P c) = e ^ 2 - c * b ^ 2 * a := by
  simp only [P, map_sub, map_mul, map_pow, ev_C, ev_x, ev_n, ev_l]

theorem prime_P {c : K} (hc : c ≠ 0) : Prime (P c) := by
  have h : P c = C (-c) * n ^ 2 * x + l ^ 2 := by simp only [P, map_neg]; ring
  have s : ∀ {f : A K}, f ∈ supported K ({0}ᶜ : Set (Fin 3)) → (0 : Fin 3) ∉ f.vars := fun hf hi =>
    mem_supported.1 hf hi rfl
  refine UniqueFactorizationMonoid.irreducible_iff_prime.1 (h ▸ irreducible_mul_X_add _ _ 0 (by simp [hc])
    (s (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (X_mem_supported.2 (by simp)) 2)))
    (s (pow_mem (X_mem_supported.2 (by simp)) 2))
    (((neg_ne_zero.2 hc).isUnit.map C).isRelPrime_left.mul_left (IsRelPrime.pow_left ?_)))
  refine X_prime.irreducible.isRelPrime_iff_not_dvd.2 ?_
  rintro ⟨r, hr⟩
  simpa [ev_n, ev_l] using congrArg (ev 0 0 1) hr

theorem P_ne (c : K) : P c ≠ 0 := fun h => by simpa [ev_P] using congrArg (ev 0 0 1) h

theorem not_dvd (c : K) (ht : Hom d t) (hd : d < 4) (t0 : t ≠ 0) : ¬P c ∣ t := fun ⟨_, h⟩ => by
  have := (cofactor ht (hom_P c) (P_ne c) h t0).1
  omega

theorem eq_of_dvd {c : K} (ht : Hom 4 t) (h : P c ∣ t) : ∃ a, t = C a * P c := by
  obtain ⟨s, h⟩ := h
  by_cases t0 : t = 0
  · exact ⟨0, by simp [t0]⟩
  obtain ⟨⟨a, ha⟩, -⟩ := co_low s
  exact ⟨a, by rw [h, (cofactor ht (hom_P c) (P_ne c) h t0).2, Nat.sub_self, ha, mul_comm]⟩

theorem P_indep {a b c c' : K} (hc : c ≠ c') (h : C a * P c + C b * P c' = 0) : a = 0 ∧ b = 0 := by
  have h₁ := congrArg (ev 0 0 1) h
  have h₂ := congrArg (ev 1 1 0) h
  simp only [map_add, map_mul, ev_C, ev_P, map_zero] at h₁ h₂
  have : a = 0 := mul_left_cancel₀ (sub_ne_zero.2 hc) (by linear_combination -h₂ - c' * h₁)
  exact ⟨this, by linear_combination h₁ - this⟩

theorem P_not_dvd {c c' : K} (hc : c ≠ c') : ¬P c ∣ P c' := fun h => by
  obtain ⟨a, ha⟩ := eq_of_dvd (hom_P c') h
  exact one_ne_zero (P_indep (a := -a) (b := 1) hc (by rw [ha]; simp)).2

theorem parts_N : dblN x n l = C 2 * (l * P 3) + (n ^ 4 : A K) := by
  simp only [dblN, P, map_ofNat]; ring

theorem parts_L : dblL x n l = C 3 * (P 3 * P 1) + (l * n ^ 4 : A K) := by
  simp only [dblL, dblN, P, map_ofNat, map_one]; ring

theorem hom_n4 : Hom 4 (n ^ 4 : A K) := by
  have hn : Hom 1 (n : A K) := Hom.X 1
  simpa [pow_succ] using ((hn.mul hn).mul hn).mul hn

theorem hom_lD : Hom 6 (l * P 3 : A K) := hom_l.mul (hom_P 3)
theorem hom_DE : Hom 8 (P 3 * P 1 : A K) := (hom_P 3).mul (hom_P 1)
theorem hom_ln4 : Hom 6 (l * n ^ 4 : A K) := hom_l.mul hom_n4

theorem N_le : (dblN x n l : A K) ∈ Le 6 :=
  parts_N (K := K) ▸ add_mem (hom_lD.C_mul 2).le (Le_mono (by norm_num) hom_n4.le)
theorem co_N (d : ℕ) : co d (dblN x n l : A K) = (if d = 6 then C 2 * (l * P 3) else 0) + if d = 4 then n ^ 4 else 0 := by
  rw [parts_N, map_add, (hom_lD.C_mul 2).co, hom_n4.co]
theorem L_le : (dblL x n l : A K) ∈ Le 8 :=
  parts_L (K := K) ▸ add_mem (hom_DE.C_mul 3).le (Le_mono (by norm_num) hom_ln4.le)
theorem co_L (d : ℕ) :
    co d (dblL x n l : A K) = (if d = 8 then C 3 * (P 3 * P 1) else 0) + if d = 6 then l * n ^ 4 else 0 := by
  rw [parts_L, map_add, (hom_DE.C_mul 3).co, hom_ln4.co]

/-! ## The spaces of leading forms -/

/-- The parts of degree `d` of the members of `U` of degree at most `d`. -/
noncomputable def Top (U : Submodule K (A K)) (d : ℕ) : Submodule K (A K) := (U ⊓ Le d).map (co d)

/-- Its dimension. -/
noncomputable def τ (U : Submodule K (A K)) (d : ℕ) : ℕ := finrank K (Top U d)

variable {U : Submodule K (A K)}

theorem top_mem (hU : u ∈ U) (hu : u ∈ Le d) : co d u ∈ Top U d := ⟨u, ⟨hU, hu⟩, rfl⟩

theorem mul_top (hu : u ∈ Le d) (hv : v ∈ Le e) (h : u * v ∈ U) : co d u * co e v ∈ Top U (d + e) :=
  co_mul hu hv ▸ top_mem h (Le_mul hu hv)

theorem Top.hom (h : t ∈ Top U d) : Hom d t := by
  obtain ⟨u, -, rfl⟩ := h
  exact hom_co d u

section Rank
variable [FiniteDimensional K U]

instance : FiniteDimensional K ↥(U ⊓ Le d) := Submodule.finiteDimensional_inf_left _ _
instance : FiniteDimensional K (Top U d) := by unfold Top; infer_instance

theorem finrank_succ : finrank K ↥(U ⊓ Le (d + 1)) = τ U (d + 1) + finrank K ↥(U ⊓ Le d) := by
  have h := ((co (d + 1)).domRestrict (U ⊓ Le (d + 1))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  have e : U ⊓ Le (d + 1) ⊓ LinearMap.ker (co (d + 1)) = U ⊓ Le d := by
    ext u
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, down b c⟩, fun ⟨a, b⟩ => ⟨⟨a, Le_mono (by omega) b⟩, b _ (by omega)⟩⟩
  rw [e] at h
  exact h.symm

theorem sum_τ (h : Le 2 ≤ U) (N : ℕ) : finrank K (Le 2 : Submodule K (A K)) + ∑ d ∈ Finset.range N, τ U (d + 3)
    ≤ finrank K U := by
  refine le_trans (le_of_eq ?_) (Submodule.finrank_mono (inf_le_left : U ⊓ Le (N + 2) ≤ U))
  induction N with
  | zero => rw [Nat.zero_add, inf_eq_right.2 h]; simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih, add_comm]; exact finrank_succ.symm

theorem indep_le {ι : Type} [Fintype ι] {w : ι → A K} (li : LinearIndependent K w) (hw : ∀ i, w i ∈ Top U d) :
    Fintype.card ι ≤ τ U d ∧ (τ U d ≤ Fintype.card ι → ∀ t ∈ Top U d, ∃ c : ι → K, ∑ i, c i • w i = t) := by
  have le : Submodule.span K (Set.range w) ≤ Top U d := Submodule.span_le.2 (Set.range_subset_iff.2 hw)
  have e := finrank_span_eq_card li
  refine ⟨e ▸ Submodule.finrank_mono le, fun h t ht => (Submodule.mem_span_range_iff_exists_fun K).1 ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_le le (e ▸ h)]

theorem top_zero (h : τ U d = 0) (ht : t ∈ Top U d) : t = 0 := by
  rwa [Submodule.finrank_eq_zero.1 h] at ht

theorem top_pos (ht : t ∈ Top U d) (t0 : t ≠ 0) : 1 ≤ τ U d :=
  Nat.pos_of_ne_zero fun h => t0 (top_zero h ht)

theorem top_one (h : τ U d ≤ 1) (hs : s ∈ Top U d) (s0 : s ≠ 0) (ht : t ∈ Top U d) : ∃ c, t = C c * s := by
  obtain ⟨c, hc⟩ := (indep_le (w := fun _ : Fin 1 => s) (linearIndependent_unique_iff.2 s0) fun _ => hs).2 h t ht
  exact ⟨c 0, by simpa [smul_eq_C_mul] using hc.symm⟩

theorem top_two (hs : s ∈ Top U d) (s0 : s ≠ 0) (ht : t ∈ Top U d) (h : ¬s ∣ t) :
    2 ≤ τ U d ∧ (τ U d ≤ 2 → ∀ r ∈ Top U d, ∃ a b, r = C a * s + C b * t) := by
  have li : LinearIndependent K ![s, t] := by
    rw [LinearIndependent.pair_iff' s0]
    rintro a rfl
    exact h (Dvd.intro_left (C a) (smul_eq_C_mul ..).symm)
  obtain ⟨h₁, h₂⟩ := indep_le li (fun i => by fin_cases i <;> assumption)
  refine ⟨h₁, fun h r hr => ?_⟩
  obtain ⟨c, hc⟩ := h₂ h r hr
  exact ⟨c 0, c 1, by simpa [smul_eq_C_mul] using hc.symm⟩

end Rank

attribute [irreducible] co φ Top τ

end Squares

end NistP.LowerBound
