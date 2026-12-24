import NistP.Formulas.LowerBound.Grades
import NistP.Formulas.LowerBound.Sums
import NistP.Formulas.Addition.ChainAdd7m2s

/-!
# The results of `chain-add-7m2s`: nine multiplications for programs homogeneous in two ways

The step goes from the state `X, F, ZZ, ZZZ, yl` and an affine point `(x, y)` to `X', F', ZZ', ZZZ'` of the sum. The state stands
for the point `(X / ZZ, Y / ZZZ)` with `Y = F - yl ZZZ`, where `yl` is the y-coordinate added last, and `Y' = F' - y ZZZ'`. The variables
`x, y, yl, X, F, Z` are independent; the program is given `ZZ = Z²` and `ZZZ = Z³` but not `Z`. Two scalings act,
`(X, F, Z) ↦ (t² X, t³ F, t Z)` and `(x, y, yl, X, F) ↦ (c² x, c³ y, c³ yl, c² X, c³ F)`, and give each variable a grade of two
weights. If each factor has one grade (`GReach`), nine multiplications are the least. In characteristic 2 or 3 this is a statement
on the polynomials only. In the code `X, F, Z` are `s, f, z`.

**The proof.** At `y = yl = 0` one product vanishes. With `h = x ZZ - X` the targets are then `X' = F² - h² (h + 2 X)`, `F D` with
`D = F² - h² (2 h + 3 X)`, `Z² h²` and `Z³ h³`, of four different grades. The first two grades hold four products, since the
only products in the span of `X'` and `D` are the multiples of `X' - D`. `Z³ h³` takes one. `Z² h²` takes three: one of its own grade
and two of lower grades, or two and one. With the product that vanished, `4 + 1 + 3 + 1 = 9`.

**Not covered.** Factors of mixed grade, other denominators, another `Y'` than `F' - y ZZZ'`, inputs tied by a fixed `a` or `b`,
division, other states and further inputs (`Z`, the last x-coordinate, more table columns, values kept from the step before),
and steps that add several points: `chain-pairs-9m4s2d` takes seventeen for two.
-/
namespace NistP.LowerBound

open MvPolynomial Module

variable {K : Type*} [Field K]

/-- The grades (weight for the scaling of `Z`, weight for the scaling of the curve) of `x, y, yl, X, F, Z`. -/
def runGrade : Fin 6 → ℕ × ℕ := ![(0, 2), (0, 3), (0, 3), (2, 2), (3, 3), (1, 0)]

/-- The values that cost nothing are the combinations of `1, x, y, yl, X, F, Z², Z³`. -/
noncomputable def runFree (K : Type*) [Field K] : Fin 8 → MvPolynomial (Fin 6) K :=
  ![1, X 0, X 1, X 2, X 3, X 4, X 5 ^ 2, X 5 ^ 3]

/-- The results of `chain-add-7m2s` on `X, F, Z², Z³, yl, x, y`. -/
noncomputable def runTargets (K : Type*) [Field K] : List (MvPolynomial (Fin 6) K) :=
  Formulas.chain_add_7m2s.prog.eval [X 3, X 4, X 5 ^ 2, X 5 ^ 3, X 2, X 0, X 1]

section Four

local notation "x" => (X 0 : B _)
local notation "s" => (X 1 : B _)
local notation "f" => (X 2 : B _)
local notation "z" => (X 3 : B _)

private def gr4 : Fin 4 → ℕ × ℕ := ![(0, 2), (2, 2), (3, 3), (1, 0)]
private def γ : Fin 6 → ℕ × ℕ := ![(0, 0), (0, 2), (2, 0), (3, 0), (2, 2), (3, 3)]

private theorem pure_f {t : B K} {d : ℕ × ℕ} (h : IsWeightedHomogeneous gr4 t d) :
    (eval ![0, 0, 1, 0] t ≠ 0 → d.1 = d.2 ∧ d.1 % 3 = 0) ∧ (d = (3, 3) → ∃ c : K, t = c • f) := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨by simp, fun _ => ⟨0, by simp⟩⟩
  | add p q _ _ hp hq =>
    refine ⟨fun h => ?_, fun e => ?_⟩
    · by_cases h0 : eval ![0, 0, 1, 0] p = 0
      · exact hq.1 (by simpa [h0] using h)
      · exact hp.1 h0
    · obtain ⟨a, rfl⟩ := hp.2 e
      obtain ⟨b, rfl⟩ := hq.2 e
      exact ⟨a + b, (add_smul ..).symm⟩
  | monomial m c hm =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hm
    have h₁ := congrArg Prod.fst hm
    have h₂ := congrArg Prod.snd hm
    simp [gr4] at h₁ h₂
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    refine ⟨fun h => ?_, fun e => ⟨c, ?_⟩⟩
    · simp at h
      omega
    · subst e
      rw [show m 0 = 0 by omega, show m 1 = 0 by omega, show m 2 = 1 by omega, show m 3 = 0 by omega, smul_eq_C_mul]
      simp

private theorem eight_le {k : ℕ} {I W : ℕ × ℕ → Submodule K (B K)} (G : Grades I W k)
    (hom : ∀ {d t}, t ∈ W d → IsWeightedHomogeneous gr4 t d) (hI : ∀ d, (∀ i, γ i ≠ d) → I d = ⊥)
    (hI' : ∀ d, ∀ t ∈ I d, eval (fun _ => 1) t = 0 → t = 0) {h : B K} (eh : h = x * z ^ 2 - s)
    (mX : f ^ 2 - h ^ 2 * (h + 2 * s) ∈ W (6, 6)) (mF : f * (f ^ 2 - h ^ 2 * (2 * h + 3 * s)) ∈ W (9, 9))
    (mZ : z ^ 2 * h ^ 2 ∈ W (6, 4)) (mZ' : z ^ 3 * h ^ 3 ∈ W (9, 6)) : 8 ≤ k := by
  have h0 : h ≠ 0 := fun e => by simpa [eh] using congrArg (eval ![0, 1, 0, 0]) e
  have pencil : ∀ a b : K, IsProd W (6, 6) (a • (f ^ 2 - h ^ 2 * (h + 2 * s)) + b • (f ^ 2 - h ^ 2 * (2 * h + 3 * s)))
      → a + b = 0 := by
    rintro a b ⟨i, j, hi, hj, e, p, hp, q, hq, e'⟩
    by_contra hc
    have e₁ := congrArg (eval ![0, 0, 1, 0]) e'
    simp only [map_mul (eval _) p] at e₁
    have e₂ : eval ![0, 0, 1, 0] p * eval ![0, 0, 1, 0] q ≠ 0 := by
      rw [← e₁]; simpa [eh] using hc
    have hi' := (pure_f (hom hp)).1 (left_ne_zero_of_mul e₂)
    have hj' := (pure_f (hom hq)).1 (right_ne_zero_of_mul e₂)
    simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hi hj e
    obtain ⟨c, rfl⟩ := (pure_f (hom hp)).2 (Prod.ext (by omega) (by omega))
    have e₃ := congrArg (eval ![0, 1, 0, 0]) e'
    simp [eh] at e₃
    exact hc (by linear_combination -e₃)
  have X0 : f ^ 2 - h ^ 2 * (h + 2 * s) ≠ 0 := fun e => by simpa [eh] using congrArg (eval ![0, 0, 1, 0]) e
  have F0 : f * (f ^ 2 - h ^ 2 * (2 * h + 3 * s)) ≠ 0 := fun e => by
    simpa [eh] using congrArg (eval ![0, 0, 1, 0]) e
  have Z0 : z ^ 2 * h ^ 2 ≠ 0 := by simp [h0]
  have g₁ : 2 ≤ gain I W (6, 6) := by
    by_contra hc
    simpa using pencil 1 0 (by simpa using G.isProd_of_gain (hI _ (by decide)) (by omega) mX X0)
  have g₂ := G.gain_pos (hI _ (by decide)) mF F0
  have g₃ := G.gain_pos (hI _ (by decide)) mZ Z0
  have g₄ := G.gain_pos (hI _ (by decide)) mZ' (by simp [h0])
  have four : 4 ≤ gain I W (6, 6) + gain I W (9, 9) := by
    by_contra hc
    obtain ⟨i, j, hi, hj, e, p, hp, q, hq, e'⟩ := G.isProd_of_gain (hI _ (by decide)) (by omega) mF F0
    have e₁ := congrArg (eval ![0, 0, 1, 0]) e'
    simp only [map_mul (eval _) p] at e₁
    have e₂ : eval ![0, 0, 1, 0] p * eval ![0, 0, 1, 0] q ≠ 0 := by
      rw [← e₁]; simp [eh]
    have mD : f ^ 2 - h ^ 2 * (2 * h + 3 * s) ∈ W (6, 6) := by
      wlog h3 : i = (3, 3) generalizing i j p q
      · have hi' := (pure_f (hom hp)).1 (left_ne_zero_of_mul e₂)
        have hj' := (pure_f (hom hq)).1 (right_ne_zero_of_mul e₂)
        refine this j i hj hi (by rw [add_comm, e]) q hq p hp (by rw [e', mul_comm]) (by rw [e₁, mul_comm])
          (by rwa [mul_comm]) ?_
        simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hi hj e h3 ⊢
        omega
      subst h3
      obtain rfl : j = (6, 6) := add_left_cancel (a := (3, 3)) e
      obtain ⟨c, rfl⟩ := (pure_f (hom hp)).2 rfl
      rw [smul_mul_assoc, ← mul_smul_comm] at e'
      exact mul_left_cancel₀ (X_ne_zero _) e' ▸ (W _).smul_mem c hq
    have le := G.le_of (d := (6, 6)) (J := LinearMap.ker (aeval ![(0 : K), 0, 1, 0]).toLinearMap)
      ((hI (6, 6) (by decide)).le.trans bot_le) fun i j hi hj e p hp q hq hm => by
        obtain ⟨a, b, e'⟩ := G.exists_pair (hI _ (by decide)) (by omega) mX mD X0 (fun c e => by
          have e₁ := congrArg (eval ![0, 0, 1, 0]) e
          have e₂ := congrArg (eval ![1, 0, 0, 1]) e
          simp [eh] at e₁ e₂
          rw [e₁] at e₂
          exact one_ne_zero (by linear_combination -e₂ : (1 : K) = 0)) hm
        have := pencil a b (e' ▸ ⟨i, j, hi, hj, e, p, hp, q, hq, rfl⟩)
        rw [← e']
        simpa [eh] using this
    simpa [eh] using le mX
  -- the grades below `(6, 4)`
  have sum : ∀ {d d' : ℕ × ℕ}, d.1 ≤ 6 → d.2 ≤ 4 → d ≠ (6, 4) → d'.1 ≤ 6 → d'.2 ≤ 4 → d' ≠ (6, 4) → d ≠ d' →
      gain I W d + gain I W d' + gain I W (6, 4) + 5 ≤ k := fun {d d'} h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    have := G.count {d, d', (6, 4), (6, 6), (9, 9), (9, 6)}
    rw [Finset.sum_insert (by simp [Prod.ext_iff] at h₃ h₇ ⊢; omega),
      Finset.sum_insert (by simp [Prod.ext_iff] at h₆ ⊢; omega), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at this
    omega
  have free : ∀ {d t}, gain I W d = 0 → t ∈ W d → t ≠ 0 → t ∈ I d ∧ ∃ i, γ i = d := fun {d t} h0 ht t0 => by
    rw [G.eq_of_gain h0] at ht
    refine ⟨ht, ?_⟩
    by_contra hc
    exact t0 (by simpa [hI d (not_exists.1 hc)] using ht)
  by_contra hk
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ : ∃ d : ℕ × ℕ, d.1 ≤ 6 ∧ d.2 ≤ 4 ∧ d ≠ (6, 4) ∧ gain I W d ≠ 0 := by
    by_contra hc
    push Not at hc
    refine Z0 (G.le_of (J := ⊥) (hI _ (by decide)).le (fun i j hi hj e p hp q hq _ => ?_) mZ)
    by_contra h0
    have e' := e
    simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hi hj e' hc
    obtain ⟨-, a, rfl⟩ := free (hc i (by omega) (by omega) (by omega)) hp (left_ne_zero_of_mul h0)
    obtain ⟨-, b, rfl⟩ := free (hc j (by omega) (by omega) (by omega)) hq (right_ne_zero_of_mul h0)
    exact (by decide : ∀ a b, γ a + γ b ≠ (6, 4)) a b e
  have other : ∀ {d' : ℕ × ℕ}, d'.1 ≤ 6 → d'.2 ≤ 4 → d' ≠ (6, 4) → d' ≠ d → gain I W d' = 0 :=
    fun a b c e => by have := sum a b c h₁ h₂ h₃ e; omega
  have d0 : d ≠ (0, 0) ∨ d ≠ (0, 1) := by
    simp only [Prod.ext_iff, ne_eq]; omega
  have small : gain I W d + gain I W (6, 4) ≤ 2 := by
    rcases d0 with h | h <;> have := sum h₁ h₂ h₃ (by omega) (by omega) (by decide) h <;> omega
  obtain ⟨i, j, hi, hj, e, p, hp, q, hq, e'⟩ := G.isProd_of_gain (hI _ (by decide)) (by omega) mZ Z0
  have e₁ : eval (fun _ => 1) p * eval (fun _ => 1) q = 0 := by
    rw [← map_mul, ← e']; simp [eh]
  wlog hp' : eval (fun _ => 1) p = 0 generalizing i j p q
  · exact this j i hj hi (by rw [add_comm, e]) q hq p hp (by rw [e', mul_comm]) (by rwa [mul_comm])
      ((mul_eq_zero.1 e₁).resolve_left hp')
  have p0 : p ≠ 0 := left_ne_zero_of_mul (e' ▸ Z0)
  have q0 : q ≠ 0 := right_ne_zero_of_mul (e' ▸ Z0)
  have e₂ := e
  simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hi hj e₂
  have ne : ∀ {a : ℕ × ℕ}, a.1 + a.2 < 10 → a ≠ (6, 4) := fun h e => by simp [e] at h
  obtain rfl : i = d := by
    by_contra hc
    exact p0 (hI' _ _ (free (other (by omega) (by omega) (ne (by omega)) hc) hp p0).1 hp')
  have low : ∀ {a b t}, a ≠ 0 → a + b = i → t ∈ W b → t ≠ 0 → t ∈ I b ∧ ∃ c, γ c = b := fun {a b t} ha e ht t0 => by
    simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at ha e
    exact free (other (by omega) (by omega) (ne (by omega)) (by simp only [Prod.ext_iff, ne_eq]; omega)) ht t0
  by_cases hc : ∃ c, γ c = i
  · obtain ⟨c, rfl⟩ := hc
    have : γ c = (2, 2) := by
      by_contra h2
      have : W (γ c) = I (γ c) := le_antisymm (G.le_of le_rfl fun a b ha hb e u hu v hv _ => by
        by_cases h0 : u * v = 0
        · simp [h0]
        obtain ⟨-, a, rfl⟩ := low hb ((add_comm ..).trans e) hu (left_ne_zero_of_mul h0)
        obtain ⟨-, b, rfl⟩ := low ha e hv (right_ne_zero_of_mul h0)
        exact absurd e ((by decide : ∀ a b c, γ a ≠ 0 → γ b ≠ 0 → γ c ≠ (2, 2) → γ a + γ b ≠ γ c) a b c ha hb h2))
        (G.le _)
      exact h₄ (by rw [gain, this, Nat.sub_self])
    rw [this] at e other
    obtain rfl : j = (4, 2) := add_left_cancel (a := (2, 2)) e
    obtain ⟨-, a, ha⟩ := free (other (by omega) (by omega) (by decide) (by decide)) hq q0
    exact (by decide : ∀ a, γ a ≠ (4, 2)) a ha
  · obtain ⟨a, b, ha, hb, e, u, hu, v, hv, rfl⟩ := G.isProd_of_gain (hI _ (not_exists.1 hc)) (by omega) hp p0
    rcases mul_eq_zero.1 ((map_mul ..).symm.trans hp') with h0 | h0
    · exact left_ne_zero_of_mul p0 (hI' _ _ (low hb ((add_comm ..).trans e) hu (left_ne_zero_of_mul p0)).1 h0)
    · exact right_ne_zero_of_mul p0 (hI' _ _ (low ha e hv (right_ne_zero_of_mul p0)).1 h0)

end Four

local notation "x" => (X 0 : MvPolynomial (Fin 6) _)
local notation "y" => (X 1 : MvPolynomial (Fin 6) _)
local notation "yl" => (X 2 : MvPolynomial (Fin 6) _)
local notation "s" => (X 3 : MvPolynomial (Fin 6) _)
local notation "f" => (X 4 : MvPolynomial (Fin 6) _)
local notation "z" => (X 5 : MvPolynomial (Fin 6) _)

private def runγ : Fin 8 → ℕ × ℕ := ![(0, 0), (0, 2), (0, 3), (0, 3), (2, 2), (3, 3), (2, 0), (3, 0)]

private theorem hom_free (i : Fin 8) : IsWeightedHomogeneous runGrade (runFree K i) (runγ i) := by
  have h := isWeightedHomogeneous_X K runGrade
  fin_cases i
  exacts [isWeightedHomogeneous_one .., h 0, h 1, h 2, h 3, h 4, (h 5).pow 2, (h 5).pow 3]

private theorem targets_eq {h r : MvPolynomial (Fin 6) K} (eh : h = x * z ^ 2 - s) (er : r = (y + yl) * z ^ 3 - f) :
    runTargets K = [r ^ 2 - h ^ 2 * (h + 2 * s), -r * (r ^ 2 - h ^ 2 * (2 * h + 3 * s)), z ^ 2 * h ^ 2,
      z ^ 3 * h ^ 3] := by
  simp [runTargets, Formulas.chain_add_7m2s.prog, Slp.eval, Slp.runLines, Expr.eval, eh, er]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem nine_le_run {k : ℕ} {V : Submodule K (MvPolynomial (Fin 6) K)}
    (hV : GReach runGrade (Submodule.span K (Set.range (runFree K))) k V) (hm : ∀ t ∈ runTargets K, t ∈ V) :
    9 ≤ k := by
  obtain ⟨h, eh⟩ : ∃ h : MvPolynomial (Fin 6) K, h = x * z ^ 2 - s := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ r : MvPolynomial (Fin 6) K, r = (y + yl) * z ^ 3 - f := ⟨_, rfl⟩
  have hx := isWeightedHomogeneous_X K runGrade
  have hh : IsWeightedHomogeneous runGrade h (2, 2) := eh ▸ ((hx 0).mul ((hx 5).pow 2)).sub (hx 3)
  have hr : IsWeightedHomogeneous runGrade r (3, 3) := er ▸ (((hx 1).add (hx 2)).mul ((hx 5).pow 3)).sub (hx 4)
  have two := fun {p d} (hp : IsWeightedHomogeneous runGrade p d) => (map_ofNat (C : K →+* _) 2 ▸ hp.C_mul 2 :
    IsWeightedHomogeneous runGrade (2 * p) d)
  have three := fun {p d} (hp : IsWeightedHomogeneous runGrade p d) => (map_ofNat (C : K →+* _) 3 ▸ hp.C_mul 3 :
    IsWeightedHomogeneous runGrade (3 * p) d)
  simp only [targets_eq eh er, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  have mX : _ ∈ part runGrade V (6, 6) := ⟨hm.1, (hr.pow 2).sub ((hh.pow 2).mul (hh.add (two (hx 3))))⟩
  have mF : _ ∈ part runGrade V (9, 9) :=
    ⟨hm.2.1, hr.neg.mul ((hr.pow 2).sub ((hh.pow 2).mul ((two hh).add (three (hx 3)))))⟩
  have mZ : _ ∈ part runGrade V (6, 4) := ⟨hm.2.2.1, ((hx 5).pow 2).mul (hh.pow 2)⟩
  have mZ' : _ ∈ part runGrade V (9, 6) := ⟨hm.2.2.2, ((hx 5).pow 3).mul (hh.pow 3)⟩
  have G := (hV.grades (Module.Finite.span_of_finite K (Set.finite_range _))
    (fun d v hv => Submodule.span_mono (Set.image_subset_range ..) (component_mem_span hom_free d hv))
    fun p hp => eq_C_of_weight_zero (w := ![2, 3, 3, 4, 6, 1]) (by decide) fun m hm => by
      have h := hp hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_six] at h ⊢
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp [runGrade] at h₁ h₂ ⊢
      omega).1
  have hI : ∀ d, part runGrade (Submodule.span K (Set.range (runFree K))) d
      ≤ Submodule.span K (runFree K '' {i | runγ i = d}) := fun d v hv =>
    (mem_part.1 hv).2.weightedHomogeneousComponent_same ▸ component_mem_span hom_free d hv.1
  have hom : ∀ {d t}, t ∈ part runGrade V d → IsWeightedHomogeneous runGrade t d := fun h => h.2
  generalize part runGrade V = W at G mX mF mZ mZ' hom
  generalize part runGrade (Submodule.span K (Set.range (runFree K))) = I at G hI
  let φ : MvPolynomial (Fin 6) K →ₐ[K] B K := aeval ![X 0, 0, 0, X 1, X 2, X 3]
  let ι : B K →ₐ[K] MvPolynomial (Fin 6) K := aeval ![x, s, f, z]
  have homφ : ∀ {d t}, IsWeightedHomogeneous runGrade t d → IsWeightedHomogeneous gr4 (φ t) d := fun h =>
    homogeneous_aeval' (fun i => by
      have h := isWeightedHomogeneous_X K gr4
      fin_cases i
      exacts [h 0, isWeightedHomogeneous_zero .., isWeightedHomogeneous_zero .., h 1, h 2, h 3]) h
  have kill : ∀ t, IsWeightedHomogeneous runGrade t (0, 3) → φ t = 0 := fun t ht =>
    (homφ ht).eq_zero_of_no_monomials fun m hm => by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hm
      have h₁ := congrArg Prod.fst hm
      have h₂ := congrArg Prod.snd hm
      simp [gr4] at h₁ h₂
      omega
  have fix : ∀ d, d ≠ (0, 3) → I d ≤ LinearMap.eqLocus (ι.comp φ).toLinearMap LinearMap.id := fun d hd =>
    (hI d).trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl, rfl⟩
      change ι (φ _) = _
      fin_cases i <;> first | exact absurd rfl hd | simp [runFree, φ, ι]))
  have rank : ∀ d, d ≠ (0, 3) → finrank K (I d) ≤ finrank K ((I d).map φ.toLinearMap) := fun d hd => by
    have := G.fin d
    have := Submodule.finiteDimensional_of_le (G.le d)
    refine (Submodule.finrank_mono fun t ht => ?_).trans (Submodule.finrank_map_le ι.toLinearMap _)
    exact ⟨_, ⟨t, ht, rfl⟩, fix d hd ht⟩
  obtain ⟨d₀, hd₀, p, hp, p0, hφ⟩ : ∃ d, d ≠ (0, 3) ∧ ∃ p ∈ W d, p ≠ 0 ∧ φ p = 0 := by
    by_contra hc
    push Not at hc
    have all : ∀ m (d : ℕ × ℕ), d.1 + d.2 = m → d ≠ (0, 3) →
        W d ≤ LinearMap.eqLocus (ι.comp φ).toLinearMap LinearMap.id := fun m => by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro d e hd
        refine G.le_of (fix d hd) fun i j hi hj e' p hp q hq hm => ?_
        by_cases h0 : φ (p * q) = 0
        · rw [not_not.1 (mt (hc d hd _ hm) (not_not.2 h0))]
          exact zero_mem _
        rw [map_mul] at h0
        simp only [Prod.ext_iff, ne_eq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hi hj e'
        exact (map_mul (ι.comp φ) p q).trans (congrArg₂ _
          (ih _ (by omega) i rfl (fun e => left_ne_zero_of_mul h0 (kill p (e ▸ hom hp))) hp)
          (ih _ (by omega) j rfl (fun e => right_ne_zero_of_mul h0 (kill q (e ▸ hom hq))) hq))
    have e : ι (φ _) = _ := all _ _ rfl (by decide) mX
    simpa [eh, er, φ, ι] using congrArg (eval ![0, 1, 0, 0, 0, 1]) e
  obtain ⟨j, rfl, G'⟩ := G.map_save φ hp p0 hφ (rank _ hd₀) fun d => by
    by_cases hd : d = (0, 3)
    · exact .inr (le_bot_iff.1 (by rintro _ ⟨t, ht, rfl⟩; exact kill t (hd ▸ hom ht)))
    · exact .inl (rank d hd)
  have eφ : φ h = X 0 * X 3 ^ 2 - X 1 := by simp [eh, φ]
  have eφ' : φ r = -X 2 := by simp [er, φ]
  have eφs : φ s = X 1 := by simp [φ]
  have eφz : φ z = X 3 := by simp [φ]
  refine Nat.succ_le_succ (eight_le G' (by rintro d _ ⟨t, ht, rfl⟩; exact homφ (hom ht)) (fun d hd => ?_)
    (fun d t ht h0 => ?_) eφ ⟨_, mX, by simp [eφ', eφs, map_ofNat]⟩ ⟨_, mF, by simp [eφ', eφs, map_ofNat]⟩
    ⟨_, mZ, by simp [eφz]⟩ ⟨_, mZ', by simp [eφz]⟩)
  · refine le_bot_iff.1 (Submodule.map_le_iff_le_comap.2 ((hI d).trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl, rfl⟩
    change φ _ = 0
    fin_cases i <;> first | exact absurd (by decide) (not_exists.2 hd) | simp [runFree, φ]
  · obtain ⟨m, hm, le⟩ : ∃ m : B K, eval (fun _ => 1) m = 1 ∧ (I d).map φ.toLinearMap ≤ Submodule.span K {m} := by
      by_cases hd : ∃ i, γ i = d
      · obtain ⟨a, rfl⟩ := hd
        refine ⟨![1, X 0, X 3 ^ 2, X 3 ^ 3, X 1, X 2] a, by fin_cases a <;> simp,
          Submodule.map_le_iff_le_comap.2 ((hI _).trans (Submodule.span_le.2 ?_))⟩
        rintro _ ⟨i, hi, rfl⟩
        change φ _ ∈ Submodule.span K _
        fin_cases i <;> fin_cases a <;> first | exact absurd hi (by decide) | simp [runFree, φ]
      · refine ⟨1, by simp, Submodule.map_le_iff_le_comap.2 ((hI _).trans (Submodule.span_le.2 ?_))⟩
        rintro _ ⟨i, rfl, rfl⟩
        change φ _ ∈ Submodule.span K _
        fin_cases i <;> first | exact absurd (by decide) hd | simp [runFree, φ]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (le ht)
    rw [smul_eval, hm, mul_one] at h0
    rw [h0, zero_smul]

/-- Nine multiplications suffice: the lines of `chain-add-7m2s`, with `X hh` for `U hh`. -/
theorem run_program : ∃ V, GReach runGrade (Submodule.span K (Set.range (runFree K))) 9 V ∧
    ∀ t ∈ runTargets K, t ∈ V := by
  obtain ⟨h, eh⟩ : ∃ h : MvPolynomial (Fin 6) K, h = x * z ^ 2 - s := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ r : MvPolynomial (Fin 6) K, r = (y + yl) * z ^ 3 - f := ⟨_, rfl⟩
  have hx := isWeightedHomogeneous_X K runGrade
  have hh : IsWeightedHomogeneous runGrade h (2, 2) := eh ▸ ((hx 0).mul ((hx 5).pow 2)).sub (hx 3)
  have hr : IsWeightedHomogeneous runGrade r (3, 3) := er ▸ (((hx 1).add (hx 2)).mul ((hx 5).pow 3)).sub (hx 4)
  have m : ∀ i, runFree K i ∈ Submodule.span K (Set.range (runFree K)) := fun i => Submodule.subset_span ⟨i, rfl⟩
  -- a step keeps what is known
  have step : ∀ {k V} {S : List (MvPolynomial (Fin 6) K)} (p q : MvPolynomial (Fin 6) K) {i j},
      (GReach runGrade (Submodule.span K (Set.range (runFree K))) k V ∧ ∀ t ∈ S, t ∈ V) →
      IsWeightedHomogeneous runGrade p i → IsWeightedHomogeneous runGrade q j →
      ((∀ t ∈ S, t ∈ V) → p ∈ V ∧ q ∈ V) → ∃ V', GReach runGrade (Submodule.span K (Set.range (runFree K))) (k + 1) V'
        ∧ ∀ t ∈ p * q :: S, t ∈ V' := fun p q _ _ h hp hq hm =>
    ⟨_, h.1.step (hm h.2).1 (hm h.2).2 hp hq, List.forall_mem_cons.2
      ⟨new_mem _ _, fun t ht => Submodule.mem_sup_left (h.2 t ht)⟩⟩
  have hD : IsWeightedHomogeneous runGrade (r * r - (2 : K) • (h * (h * h)) - (3 : K) • (s * (h * h))) (6, 6) :=
    (weightedHomogeneousSubmodule K runGrade (6, 6)).sub_mem (Submodule.sub_mem _ (hr.mul hr)
      (Submodule.smul_mem _ _ (hh.mul (hh.mul hh)))) (Submodule.smul_mem _ _ ((hx 3).mul (hh.mul hh)))
  obtain ⟨V₁, s₁⟩ := step (S := [x, y + yl, s, f, z ^ 2, z ^ 3]) x (z ^ 2) ⟨.base, by
    simpa using ⟨m 1, add_mem (m 2) (m 3), m 4, m 5, m 6, m 7⟩⟩ (hx 0) ((hx 5).pow 2) (by simp +contextual)
  obtain ⟨V₂, s₂⟩ := step (y + yl) (z ^ 3) s₁ ((hx 1).add (hx 2)) ((hx 5).pow 3) (by simp +contextual)
  replace s₂ : GReach _ _ _ V₂ ∧ ∀ t ∈ [h, r, s, z ^ 2, z ^ 3], t ∈ V₂ := ⟨s₂.1, by
    have := s₂.2
    simp only [List.forall_mem_cons] at this ⊢
    simp [eh, er, sub_mem, this]⟩
  obtain ⟨V₃, s₃⟩ := step h h s₂ hh hh (by simp +contextual)
  obtain ⟨V₄, s₄⟩ := step h (h * h) s₃ hh (hh.mul hh) (by simp +contextual)
  obtain ⟨V₅, s₅⟩ := step s (h * h) s₄ (hx 3) (hh.mul hh) (by simp +contextual)
  obtain ⟨V₆, s₆⟩ := step r r s₅ hr hr (by simp +contextual)
  obtain ⟨V₇, s₇⟩ := step r _ s₆ hr hD fun hm => ⟨hm _ (by simp),
    sub_mem (sub_mem (hm _ (by simp)) (V₆.smul_mem _ (hm _ (by simp)))) (V₆.smul_mem _ (hm _ (by simp)))⟩
  obtain ⟨V₈, s₈⟩ := step (z ^ 2) (h * h) s₇ ((hx 5).pow 2) (hh.mul hh) (by simp +contextual)
  obtain ⟨V₉, s₉, hm⟩ := step (z ^ 3) (h * (h * h)) s₈ ((hx 5).pow 3) (hh.mul (hh.mul hh)) (by simp +contextual)
  simp only [List.forall_mem_cons] at hm
  obtain ⟨a, b, c, d, e, g, -⟩ := hm
  refine ⟨V₉, s₉, ?_⟩
  simp only [targets_eq eh er, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · convert sub_mem (sub_mem d g) (V₉.smul_mem 2 e) using 1
    simp only [smul_eq_C_mul, map_ofNat]; ring
  · convert neg_mem c using 1
    simp only [smul_eq_C_mul, map_ofNat]; ring
  · convert b using 1
    ring
  · convert a using 1
    ring

/-- STATUS: Over any field, among the division-free programs from `x, y, yl, X, F, Z², Z³` in which every factor is
homogeneous for both scalings, `(X, F, Z) ↦ (t² X, t³ F, t Z)` and `(x, y, yl, X, F) ↦ (c² x, c³ y, c³ yl, c² X, c³ F)`, the least
number of multiplications for the four results of `chain-add-7m2s` (a step in sequential additions), as polynomials in the
independent variables `x, y, yl, X, F, Z` (no curve equation; `Z` itself is not given), is exactly nine. -/
theorem isLeast_nine_run : IsLeast {k | ∃ V, GReach runGrade (Submodule.span K (Set.range (runFree K))) k V ∧
    ∀ t ∈ runTargets K, t ∈ V} 9 :=
  ⟨run_program, fun _ ⟨_, hV, hm⟩ => nine_le_run hV hm⟩

end NistP.LowerBound
