import NistP.Formulas.LowerBound.Seven
import NistP.Formulas.LowerBound.Sums
import Mathlib.RingTheory.AdjoinRoot

/-!
# A fixed coefficient `a`: programs that do not use the relation between `L` and `Z⁴`

The bound of `NistP.Formulas.LowerBound.Seven` is for programs that are right for all `a` and `b`.
Let now `a ≠ 0` be fixed and known to the program (`a = -3`, say), and `b` free. Then `X, N, Z` are
free variables and `L = 3 X² + a Z⁴`. The ring `K[X, N, Z]` is free over `K[X, N, L]` with basis
`1, Z, Z², Z³`: every `f` is `f₀ + f₁ Z + f₂ Z² + f₃ Z³` in one way (`existsUnique_parts`), and

  `(f g)₀ = f₀ g₀ + (f₁ g₃ + f₂ g₂ + f₃ g₁) (L - 3 X²) / a`.

Seven multiplications are needed (`NistP.Formulas.LowerBound.FixedASeven` at scale 1, `NistP.Formulas.LowerBound.CurveSevenScales` at
any scale). This file treats programs whose results have a scale `u` that is a polynomial in `X, N, L` and that do not
use the relation between `L` and `Z⁴`: no product has `f₁ g₃ + f₂ g₂ + f₃ g₁ ≠ 0`.
Then `f ↦ f₀` carries them to programs in `X, N, L`, in which `N Z` is free.

**What is not covered.** Scales with parts at `Z, Z², Z³` (such as `u = Z`), a fixed `b` (one curve),
further inputs such as `Z²`, division.
-/
namespace NistP.LowerBound

section Program
variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- `Reach` with the list of the factors of all products, the last product first. -/
inductive Program (V₀ : Submodule K R) : List (R × R) → Submodule K R → Prop
  | nil : Program V₀ [] V₀
  | cons {ps : List (R × R)} {V : Submodule K R} {f g : R} :
      Program V₀ ps V → f ∈ V → g ∈ V → Program V₀ ((f, g) :: ps) (V ⊔ Submodule.span K {f * g})

theorem reach_iff_program {V₀ V : Submodule K R} {k : ℕ} :
    Reach V₀ k V ↔ ∃ ps, ps.length = k ∧ Program V₀ ps V := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨[], rfl, .nil⟩
    | step _ hf hg ih =>
      obtain ⟨ps, rfl, h⟩ := ih
      exact ⟨_, rfl, h.cons hf hg⟩
  · rintro ⟨ps, rfl, h⟩
    induction h with
    | nil => exact .base
    | cons _ hf hg ih => exact ih.step hf hg

end Program

open MvPolynomial

variable {K : Type*} [Field K] (a : Kˣ)

/-- Polynomials in `X, N, Z`. -/
abbrev XNZ (K : Type*) [Field K] := MvPolynomial (Fin 3) K

local notation "x" => (X 0 : XNZ _)
local notation "n" => (X 1 : XNZ _)
local notation "z" => (X 2 : XNZ _)

/-- The tangent's numerator `L = 3 X² + a Z⁴`. -/
noncomputable def tangentL : XNZ K := 3 * x ^ 2 + C (a : K) * z ^ 4

/-- A polynomial in `X, N, L` as one in `X, N, Z`. -/
noncomputable def ofXNL : A K →ₐ[K] XNZ K := aeval ![x, n, tangentL a]

/-- `Z⁴ = (L - 3 X²) / a`. -/
noncomputable def zFour : A K := C ((a⁻¹ : Kˣ) : K) * (X 2 - 3 * X 0 ^ 2)

theorem ofXNL_zFour : ofXNL a (zFour a) = z ^ 4 := by
  have : (C ((a⁻¹ : Kˣ) : K) : XNZ K) * C (a : K) = 1 := by rw [← map_mul]; simp
  simp only [zFour, ofXNL, tangentL, map_mul, map_sub, map_pow, map_ofNat, aeval_C, aeval_X,
    algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val]
  linear_combination z ^ 4 * this

/-- `c₀ + c₁ Z + c₂ Z² + c₃ Z³`. -/
noncomputable def ofParts (c : Fin 4 → A K) : XNZ K :=
  ofXNL a (c 0) + ofXNL a (c 1) * z + ofXNL a (c 2) * z ^ 2 + ofXNL a (c 3) * z ^ 3

theorem ofParts_add (c d : Fin 4 → A K) : ofParts a (c + d) = ofParts a c + ofParts a d := by
  simp only [ofParts, Pi.add_apply, map_add]; ring

theorem ofParts_smul (s : K) (c : Fin 4 → A K) : ofParts a (s • c) = s • ofParts a c := by
  simp only [ofParts, Pi.smul_apply, map_smul, smul_add, smul_mul_assoc]

theorem ofParts_mul (c d : Fin 4 → A K) : ofParts a c * ofParts a d = ofParts a
    ![c 0 * d 0 + (c 1 * d 3 + c 2 * d 2 + c 3 * d 1) * zFour a,
      c 0 * d 1 + c 1 * d 0 + (c 2 * d 3 + c 3 * d 2) * zFour a,
      c 0 * d 2 + c 1 * d 1 + c 2 * d 0 + c 3 * d 3 * zFour a,
      c 0 * d 3 + c 1 * d 2 + c 2 * d 1 + c 3 * d 0] := by
  simp only [ofParts, map_add, map_mul, ofXNL_zFour, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem ofParts_surjective : Function.Surjective (ofParts a) := fun f => by
  induction f using MvPolynomial.induction_on with
  | C s => exact ⟨![C s, 0, 0, 0], by simp [ofParts, ofXNL]⟩
  | add f g hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨d, rfl⟩ := hg
    exact ⟨_, ofParts_add a c d⟩
  | mul_X f i hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨d, hd⟩ : ∃ d, ofParts a d = X i := by
      fin_cases i
      · exact ⟨![X 0, 0, 0, 0], by simp [ofParts, ofXNL]⟩
      · exact ⟨![X 1, 0, 0, 0], by simp [ofParts, ofXNL]⟩
      · exact ⟨![0, 1, 0, 0], by simp [ofParts, ofXNL]⟩
    rw [← hd]
    exact ⟨_, (ofParts_mul a c d).symm⟩

theorem ofParts_eq_zero {c : Fin 4 → A K} (h : ofParts a c = 0) : c = 0 := by
  -- send `Z` to a fourth root of `(L - 3 X²) / a`
  let m : Polynomial (A K) := Polynomial.X ^ 4 - Polynomial.C (zFour a)
  have hm : m.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hd : m.natDegree = 4 := Polynomial.natDegree_X_pow_sub_C
  let ι : A K →ₐ[K] AdjoinRoot m := IsScalarTower.toAlgHom K (A K) (AdjoinRoot m)
  have hι : ∀ p, ι p = AdjoinRoot.mk m (Polynomial.C p) := fun _ => rfl
  let ψ : XNZ K →ₐ[K] AdjoinRoot m := aeval ![ι (X 0), ι (X 1), AdjoinRoot.root m]
  have hr : AdjoinRoot.root m ^ 4 = ι (zFour a) := by
    have := AdjoinRoot.mk_self (f := m)
    rw [hι, ← sub_eq_zero, ← this, ← AdjoinRoot.mk_X, ← map_pow, ← map_sub]
  have hψ : ψ.comp (ofXNL a) = ι := by
    ext1 i
    fin_cases i
    · simp [ψ, ofXNL]
    · simp [ψ, ofXNL]
    · have e : (X 2 : A K) = 3 * X 0 ^ 2 + (a : K) • zFour a := by
        have : (C (a : K) : A K) * C ((a⁻¹ : Kˣ) : K) = 1 := by rw [← map_mul]; simp
        rw [zFour, smul_eq_C_mul]
        linear_combination (3 * X 0 ^ 2 - X 2) * this
      have e' : ψ (tangentL a) = 3 * ι (X 0) ^ 2 + (a : K) • ι (zFour a) := by
        rw [tangentL, ← smul_eq_C_mul, map_add, map_smul, map_mul, map_pow, map_pow, map_ofNat,
          ← hr]
        simp [ψ]
      have e'' : ψ (tangentL a) = ι (X 2) := by
        rw [e', e]
        simp only [map_add, map_smul, map_mul, map_pow, map_ofNat]
      simpa [ofXNL] using e''
  have hψ' : ∀ p, ψ (ofXNL a p) = AdjoinRoot.mk m (Polynomial.C p) := fun p =>
    (DFunLike.congr_fun hψ p).trans (hι p)
  have hz : ψ z = AdjoinRoot.mk m Polynomial.X := by simp [ψ]
  have e : AdjoinRoot.mk m (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X
      + Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3) = 0 := by
    have := congrArg ψ h
    simp only [ofParts, map_add, map_mul, map_pow, map_zero, hψ', hz] at this
    simpa only [map_add, map_mul, map_pow] using this
  have e0 : Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X
      + Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3 = 0 := by
    by_contra h0
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hm h0 ?_ e
    rw [hd, Nat.lt_succ_iff]
    compute_degree
  have := fun i => congrArg (fun p => p.coeff i) e0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero] at this
  funext i
  fin_cases i
  exacts [by simpa using this 0, by simpa using this 1, by simpa using this 2,
    by simpa using this 3]

theorem ofParts_injective : Function.Injective (ofParts a) := fun c d h => by
  refine sub_eq_zero.1 (ofParts_eq_zero a ?_)
  rw [sub_eq_add_neg, ← neg_one_smul K d, ofParts_add, ofParts_smul, h, neg_one_smul,
    add_neg_cancel]

/-- STATUS: For `a ≠ 0` and `L = 3 X² + a Z⁴` every polynomial in `X, N, Z` is
`f₀ + f₁ Z + f₂ Z² + f₃ Z³` with polynomials `fᵢ` in `X, N, L`, in exactly one way. -/
theorem existsUnique_parts (f : XNZ K) : ∃! c, ofParts a c = f :=
  (Function.Bijective.existsUnique ⟨ofParts_injective a, ofParts_surjective a⟩) f

/-- The polynomials `f₀, f₁, f₂, f₃` in `X, N, L` with `f = f₀ + f₁ Z + f₂ Z² + f₃ Z³`. -/
noncomputable def parts (f : XNZ K) : Fin 4 → A K := (ofParts_surjective a f).choose

theorem ofParts_parts (f : XNZ K) : ofParts a (parts a f) = f :=
  (ofParts_surjective a f).choose_spec

theorem parts_ofParts (c : Fin 4 → A K) : parts a (ofParts a c) = c :=
  ofParts_injective a (ofParts_parts a _)

/-- The coefficient of `Z⁴` in the product `f g`. -/
noncomputable def wrap (f g : XNZ K) : A K :=
  parts a f 1 * parts a g 3 + parts a f 2 * parts a g 2 + parts a f 3 * parts a g 1

theorem parts_smul_add (s : K) (f g : XNZ K) :
    parts a (s • f + g) = s • parts a f + parts a g :=
  ofParts_injective a (by simp only [ofParts_add, ofParts_smul, ofParts_parts])

theorem parts_mul (f g : XNZ K) :
    parts a (f * g) 0 = parts a f 0 * parts a g 0 + wrap a f g * zFour a ∧
    parts a (f * g) 3 = parts a f 0 * parts a g 3 + parts a f 1 * parts a g 2
      + parts a f 2 * parts a g 1 + parts a f 3 * parts a g 0 := by
  have := ofParts_mul a (parts a f) (parts a g)
  rw [ofParts_parts, ofParts_parts] at this
  rw [this, parts_ofParts]
  exact ⟨rfl, rfl⟩

theorem parts_ofXNL (p : A K) : parts a (ofXNL a p) = ![p, 0, 0, 0] :=
  ofParts_injective a (by rw [ofParts_parts]; simp [ofParts])

theorem parts_ofXNL_mul_z (p : A K) : parts a (ofXNL a p * z) = ![0, p, 0, 0] :=
  ofParts_injective a (by rw [ofParts_parts]; simp [ofParts])

/-- The square of `Z²` uses the relation. -/
example : wrap a (z ^ 2) (z ^ 2) = 1 := by
  have : parts a (z ^ 2) = ![0, 0, 1, 0] :=
    ofParts_injective a (by rw [ofParts_parts]; simp [ofParts])
  simp [wrap, this]

/-- The squares of `N + Z` and of `Z` do not. -/
example : wrap a (n + z) (n + z) = 0 ∧ wrap a z z = 0 := by
  have h₁ : parts a (n + z) = ![X 1, 1, 0, 0] :=
    ofParts_injective a (by rw [ofParts_parts]; simp [ofParts, ofXNL])
  have h₂ : parts a z = ![0, 1, 0, 0] :=
    ofParts_injective a (by rw [ofParts_parts]; simp [ofParts])
  simp [wrap, h₁, h₂]

/-- What is free: linear combinations of `1, X, N, L, Z`. -/
noncomputable def fixedInputs : Submodule K (XNZ K) := Submodule.span K {1, x, n, tangentL a, z}

theorem parts_inputs {f : XNZ K} (h : f ∈ fixedInputs a) : parts a f 0 ∈ inputs K (Fin 3) ∧
    (∃ c, parts a f 1 = C c) ∧ parts a f 2 = 0 ∧ parts a f 3 = 0 := by
  have base : ∀ p ∈ inputs K (Fin 3), parts a (ofXNL a p) 0 ∈ inputs K (Fin 3) ∧
      (∃ c, parts a (ofXNL a p) 1 = C c) ∧ parts a (ofXNL a p) 2 = 0 ∧ parts a (ofXNL a p) 3 = 0 :=
    fun p hp => by rw [parts_ofXNL]; exact ⟨hp, ⟨0, by simp⟩, rfl, rfl⟩
  have lin : ∀ (s : K) (f g : XNZ K), (parts a f 0 ∈ inputs K (Fin 3) ∧
      (∃ c, parts a f 1 = C c) ∧ parts a f 2 = 0 ∧ parts a f 3 = 0) →
      (parts a g 0 ∈ inputs K (Fin 3) ∧ (∃ c, parts a g 1 = C c) ∧ parts a g 2 = 0 ∧
        parts a g 3 = 0) → parts a (s • f + g) 0 ∈ inputs K (Fin 3) ∧
      (∃ c, parts a (s • f + g) 1 = C c) ∧ parts a (s • f + g) 2 = 0 ∧
        parts a (s • f + g) 3 = 0 := by
    rintro s f g ⟨f0, ⟨c, f1⟩, f2, f3⟩ ⟨g0, ⟨d, g1⟩, g2, g3⟩
    simp only [parts_smul_add, Pi.add_apply, Pi.smul_apply, f1, f2, f3, g1, g2, g3]
    exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ f0) g0,
      ⟨s * c + d, by simp [smul_eq_C_mul]⟩, by simp, by simp⟩
  have zero := base 0 (Submodule.zero_mem _)
  rw [map_zero] at zero
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simpa only [map_one] using base 1 one_mem_inputs
    · simpa [ofXNL] using base _ (X_mem_inputs 0)
    · simpa [ofXNL] using base _ (X_mem_inputs 1)
    · simpa [ofXNL] using base _ (X_mem_inputs 2)
    · have := parts_ofXNL_mul_z a 1
      rw [map_one, one_mul] at this
      rw [this]
      exact ⟨Submodule.zero_mem _, ⟨1, rfl⟩, rfl, rfl⟩
  | zero => exact zero
  | add f g _ _ hf hg => simpa only [one_smul] using lin 1 f g hf hg
  | smul s f _ hf => simpa only [add_zero] using lin s f 0 hf zero

variable {a} {ps : List (XNZ K × XNZ K)} {W : Submodule K (XNZ K)}

/-- Without such a product `f ↦ f₀` gives a program in `X, N, L`. -/
theorem Program.project (h : Program (fixedInputs a) ps W) (hw : ∀ p ∈ ps, wrap a p.1 p.2 = 0) :
    ∃ V, Reach (inputs K (Fin 3)) ps.length V ∧ ∀ f ∈ W, parts a f 0 ∈ V := by
  induction h with
  | nil => exact ⟨_, .base, fun f hf => (parts_inputs a hf).1⟩
  | @cons ps W f g _ hf hg ih =>
    obtain ⟨V, hV, hm⟩ := ih fun p hp => hw p (List.mem_cons_of_mem _ hp)
    refine ⟨_, hV.step (hm f hf) (hm g hg), fun y hy => ?_⟩
    obtain ⟨s, v, hv, rfl⟩ := mem_step.1 hy
    refine mem_step.2 ⟨s, _, hm v hv, ?_⟩
    rw [parts_smul_add, Pi.add_apply, Pi.smul_apply, (parts_mul a f g).1,
      hw (f, g) List.mem_cons_self, zero_mul, add_zero]

/-- The product that brings in a value with `y₀ = 0` is not needed in `X, N, L`. -/
theorem Program.project_save (h : Program (fixedInputs a) ps W)
    (hw : ∀ p ∈ ps, wrap a p.1 p.2 = 0) {y : XNZ K} (hy : y ∈ W) (hn : y ∉ fixedInputs a)
    (h0 : parts a y 0 = 0) :
    ∃ j V, ps.length = j + 1 ∧ Reach (inputs K (Fin 3)) j V ∧ ∀ f ∈ W, parts a f 0 ∈ V := by
  induction h with
  | nil => exact absurd hy hn
  | @cons ps W f g h hf hg ih =>
    have hw' : ∀ p ∈ ps, wrap a p.1 p.2 = 0 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    by_cases hW : y ∈ W
    · obtain ⟨j, V, hj, hV, hm⟩ := ih hw' hW
      refine ⟨j + 1, _, by simp [hj], hV.step (hm f hf) (hm g hg), fun y hy => ?_⟩
      obtain ⟨s, v, hv, rfl⟩ := mem_step.1 hy
      refine mem_step.2 ⟨s, _, hm v hv, ?_⟩
      rw [parts_smul_add, Pi.add_apply, Pi.smul_apply, (parts_mul a f g).1,
        hw (f, g) List.mem_cons_self, zero_mul, add_zero]
    · obtain ⟨V, hV, hm⟩ := h.project hw'
      refine ⟨_, V, rfl, hV, fun v hv => ?_⟩
      obtain ⟨s, v', hv', rfl⟩ := mem_step.1 (step_le hy hW hv)
      rw [parts_smul_add, Pi.add_apply, Pi.smul_apply, h0, smul_zero, zero_add]
      exact hm v' hv'

theorem ofXNL_targets (u : A K) :
    ofXNL a u ^ 2 * dblX x n (tangentL a) = ofXNL a (u ^ 2 * dblX (X 0) (X 1) (X 2)) ∧
    ofXNL a u ^ 3 * dblN x n (tangentL a) = ofXNL a (u ^ 3 * dblN (X 0) (X 1) (X 2)) ∧
    ofXNL a u ^ 4 * dblL x n (tangentL a) = ofXNL a (u ^ 4 * dblL (X 0) (X 1) (X 2)) ∧
    ofXNL a u * n = ofXNL a (u * X 1) := by
  simp [dblX, dblN, dblL, ofXNL, map_ofNat]

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : A K} (hu : u ≠ 0)
include h2 h3 hu

/-- STATUS: Let `a ≠ 0` be fixed and `u ≠ 0` a polynomial in `X, N, L`. A division-free program in which
no product has `f₁ g₃ + f₂ g₂ + f₃ g₁ ≠ 0` needs six multiplications for `u² X', u³ N', u N Z` and seven with
`u⁴ L'`. This covers programs that use `Z` only to form `Z'`, also as `(N + Z)² - N² - Z²`. -/
theorem Program.fixed_bounds (h : Program (fixedInputs a) ps W)
    (hw : ∀ p ∈ ps, wrap a p.1 p.2 = 0) (hX : ofXNL a u ^ 2 * dblX x n (tangentL a) ∈ W)
    (hN : ofXNL a u ^ 3 * dblN x n (tangentL a) ∈ W) (hZ : ofXNL a u * n * z ∈ W) :
    6 ≤ ps.length ∧ (ofXNL a u ^ 4 * dblL x n (tangentL a) ∈ W → 7 ≤ ps.length) := by
  obtain ⟨eX, eN, eL, eZ⟩ := ofXNL_targets (a := a) u
  rw [eZ] at hZ
  obtain ⟨j, V, hj, hV, hm⟩ := h.project_save hw hZ (fun h₀ => by
    obtain ⟨-, ⟨c, hc⟩, -⟩ := parts_inputs a h₀
    rw [parts_ofXNL_mul_z] at hc
    have hc' : u * X 1 = C c := hc
    have : c = 0 := by simpa using (congrArg constantCoeff hc').symm
    rw [this, map_zero] at hc'
    exact mul_ne_zero hu (X_ne_zero _) hc') (by rw [parts_ofXNL_mul_z]; rfl)
  have mem : ∀ p, ofXNL a p ∈ W → p ∈ V := fun p hp => by
    simpa [parts_ofXNL] using hm _ hp
  rw [hj]
  exact ⟨Nat.succ_le_succ (five_le h2 h3 hu hV (mem _ (eX ▸ hX)) (mem _ (eN ▸ hN))), fun hL =>
    Nat.succ_le_succ (six_le h2 h3 hu hV (mem _ (eX ▸ hX)) (mem _ (eN ▸ hN)) (mem _ (eL ▸ hL)))⟩

/-- STATUS: For fixed `a ≠ 0` and a polynomial `u ≠ 0` in `X, N, L`, characteristic not 2 or 3, a division-free program of at most five multiplications that computes
`u² X', u³ N', u N Z` contains a product with `f₁ g₃ + f₂ g₂ + f₃ g₁ ≠ 0`. -/
theorem exists_wrap_of_five (h : Program (fixedInputs a) ps W) (hk : ps.length ≤ 5)
    (hX : ofXNL a u ^ 2 * dblX x n (tangentL a) ∈ W)
    (hN : ofXNL a u ^ 3 * dblN x n (tangentL a) ∈ W) (hZ : ofXNL a u * n * z ∈ W) :
    ∃ p ∈ ps, wrap a p.1 p.2 ≠ 0 := by
  by_contra hw
  push Not at hw
  have := (h.fixed_bounds h2 h3 hu hw hX hN hZ).1
  omega

/-- STATUS: For fixed `a ≠ 0`, at a scale that is a polynomial in `X, N, L`, seven multiplications are still
needed if every product has a factor that is a polynomial in `X, N, L`, as in a program that uses `Z`
only in the product `N Z`. -/
theorem seven_le_of_factor (h : Program (fixedInputs a) ps W)
    (hp : ∀ p ∈ ps, p.1 ∈ (ofXNL a).range ∨ p.2 ∈ (ofXNL a).range)
    (hX : ofXNL a u ^ 2 * dblX x n (tangentL a) ∈ W)
    (hN : ofXNL a u ^ 3 * dblN x n (tangentL a) ∈ W)
    (hL : ofXNL a u ^ 4 * dblL x n (tangentL a) ∈ W) (hZ : ofXNL a u * n * z ∈ W) :
    7 ≤ ps.length := by
  refine (h.fixed_bounds h2 h3 hu (fun p hp' => ?_) hX hN hZ).2 hL
  rcases hp p hp' with ⟨q, e⟩ | ⟨q, e⟩
  · have e' : ofXNL a q = p.1 := e
    simp [wrap, ← e', parts_ofXNL]
  · have e' : ofXNL a q = p.2 := e
    simp [wrap, ← e', parts_ofXNL]

omit h2 h3 hu in
theorem Program.no_wrap (h : Program (fixedInputs a) ps W)
    (hp : ∀ p ∈ ps, parts a (p.1 * p.2) 2 = 0) :
    (∀ f ∈ W, parts a f 2 = 0 ∧ parts a f 3 = 0) ∧ ∀ p ∈ ps, wrap a p.1 p.2 = 0 := by
  induction h with
  | nil => exact ⟨fun f hf => (parts_inputs a hf).2.2, by simp⟩
  | @cons ps W f g _ hf hg ih =>
    obtain ⟨h₁, h₂⟩ := ih fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    refine ⟨fun y hy => ?_, List.forall_mem_cons.2 ⟨by simp [wrap, h₁ f hf, h₁ g hg], h₂⟩⟩
    obtain ⟨s, v, hv, rfl⟩ := mem_step.1 hy
    have := hp (f, g) List.mem_cons_self
    simp [parts_smul_add, (parts_mul a f g).2, this, h₁ f hf, h₁ g hg, h₁ v hv]

/-- STATUS: For fixed `a ≠ 0`, at a scale that is a polynomial in `X, N, L`, seven multiplications are still
needed if no product has a part at `Z²`. -/
theorem seven_le_of_no_Z_sq (h : Program (fixedInputs a) ps W)
    (hp : ∀ p ∈ ps, parts a (p.1 * p.2) 2 = 0)
    (hX : ofXNL a u ^ 2 * dblX x n (tangentL a) ∈ W)
    (hN : ofXNL a u ^ 3 * dblN x n (tangentL a) ∈ W)
    (hL : ofXNL a u ^ 4 * dblL x n (tangentL a) ∈ W) (hZ : ofXNL a u * n * z ∈ W) :
    7 ≤ ps.length :=
  (h.fixed_bounds h2 h3 hu (h.no_wrap hp).2 hX hN hZ).2 hL

omit h2 h3 hu in
/-- A program in `X, N, L` is one for fixed `a`. -/
theorem Reach.program_fixed {k : ℕ} {V : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) k V) :
    ∃ ps W, ps.length = k ∧ Program (fixedInputs a) ps W ∧ (∀ p ∈ ps, p.1 ∈ (ofXNL a).range) ∧
      ∀ v ∈ V, ofXNL a v ∈ W := by
  induction h with
  | base =>
    refine ⟨[], _, rfl, .nil, by simp, fun v hv => ?_⟩
    refine (Submodule.span_le (p := (fixedInputs a).comap (ofXNL a).toLinearMap)).2 ?_ hv
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Submodule.subset_span (by simp)
    · fin_cases i <;> exact Submodule.subset_span (by simp [ofXNL])
  | step _ hf hg ih =>
    obtain ⟨ps, W, rfl, hW, hp, hm⟩ := ih
    refine ⟨_, _, rfl, hW.cons (hm _ hf) (hm _ hg), List.forall_mem_cons.2 ⟨⟨_, rfl⟩, hp⟩,
      fun v hv => ?_⟩
    obtain ⟨s, v', hv', rfl⟩ := mem_step.1 hv
    exact mem_step.2 ⟨s, _, hm v' hv', by rw [map_add, map_smul, map_mul]⟩

omit hu in
/-- STATUS: The hypotheses of the last bounds are met by a program of seven multiplications, each with a
factor that is a polynomial in `X, N, L`. -/
theorem exists_seven_fixed : ∃ ps W, ps.length = 7 ∧ Program (fixedInputs a) ps W ∧
    (∀ p ∈ ps, p.1 ∈ (ofXNL a).range) ∧ dblX x n (tangentL a) ∈ W ∧ dblN x n (tangentL a) ∈ W ∧
    dblL x n (tangentL a) ∈ W ∧ n * z ∈ W := by
  obtain ⟨W₀, h₀, m₀⟩ := (isLeast_six_without_Z h2 h3).1
  obtain ⟨V, hV, m₁⟩ := h₀.map (substZ 0).toRingHom id (fun c y => by simp)
    (W₀ := inputs K (Fin 3)) fun f hf => by
      refine (Submodule.span_le (p := (inputs K (Fin 3)).comap (substZ 0).toLinearMap)).2 ?_ hf
      rintro _ (rfl | ⟨i, rfl⟩)
      · simpa using one_mem_inputs
      · fin_cases i <;> simp [substZ, X_mem_inputs]
  obtain ⟨ps, W, hk, hW, hp, hm⟩ := hV.program_fixed (a := a)
  obtain ⟨eX, eN, eL⟩ := substZ_targets (0 : A K) 1
  obtain ⟨fX, fN, fL, -⟩ := ofXNL_targets (a := a) 1
  simp only [map_one, one_pow, one_mul] at eX eN eL fX fN fL
  have le := (reach_iff_program.2 ⟨_, rfl, hW⟩).base_le
  refine ⟨_, _, by simp [hk], hW.cons (f := n) (g := z) (le (Submodule.subset_span (by simp)))
    (le (Submodule.subset_span (by simp))),
    List.forall_mem_cons.2 ⟨⟨X 1, by simp [ofXNL]⟩, hp⟩, ?_, ?_, ?_, new_mem _ _⟩
  · exact Submodule.mem_sup_left (fX ▸ hm _ (eX ▸ m₁ _ (m₀ _ (by simp))))
  · exact Submodule.mem_sup_left (fN ▸ hm _ (eN ▸ m₁ _ (m₀ _ (by simp))))
  · exact Submodule.mem_sup_left (fL ▸ hm _ (eL ▸ m₁ _ (m₀ _ (by simp))))

end NistP.LowerBound
