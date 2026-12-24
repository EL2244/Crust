import NistP.Formulas.LowerBound.Seven
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Homogeneous programs need eight multiplications for a doubling

Give the free variables `X, N, L, Z` the weights `2, 3, 4, 1`. A program is *homogeneous* if each factor of each product
has one weight. The textbook formulas in Jacobian coordinates are; those that trade a product of unlike weights for a
square, as in `2 Y Z = (Y + Z)² - Y² - Z²`, are not. A homogeneous program needs eight products for `X', N', L', N Z` and
seven without `N Z`, one more than the general bounds of `NistP.Formulas.LowerBound.Seven`. So with this state the eighth product is saved only by
factors that are sums of unlike weight. This file treats the scale `1`, and `NistP.Formulas.LowerBound.HomogeneousScaled` all others.

**The proof.** A value of weight `d` is a combination of the inputs and products of weight `d`. The targets `X', N', L'`
have the weights `8, 12, 16` and are irreducible (the first two are linear in `X`, the third is Eisenstein at `L`), so
each weight has at least two products. Without a product of lower weight the only product of weight `8` is `L²`. Finally the
first product that involves `Z` has the factor `Z` and vanishes at `Z = 0`.

**Not covered.** A fixed `a` (the variables are free), and all else that `Seven` does not cover.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

section General
variable {σ : Type*} {w : σ → ℕ}

/-- `HReach w k V`: `V` is the space of values known after a program of `k` products, each factor of which is
homogeneous for the weights `w` of the inputs. -/
inductive HReach (w : σ → ℕ) : ℕ → Submodule K (MvPolynomial σ K) → Prop
  | base : HReach w 0 (inputs K σ)
  | step {k i j : ℕ} {V : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K} :
      HReach w k V → f ∈ V → g ∈ V → IsWeightedHomogeneous w f i → IsWeightedHomogeneous w g j →
      HReach w (k + 1) (V ⊔ Submodule.span K {f * g})

variable {k : ℕ} {V : Submodule K (MvPolynomial σ K)}

theorem HReach.reach (h : HReach w k V) : Reach (inputs K σ) k V := by
  induction h with
  | base => exact .base
  | step _ hf hg _ _ ih => exact ih.step hf hg

theorem component_mem_inputs {v : MvPolynomial σ K} (hv : v ∈ inputs K σ) (d : ℕ) :
    weightedHomogeneousComponent w d v ∈ inputs K σ ∧
      (d ≠ 0 → weightedHomogeneousComponent w d v ∈ Submodule.span K (X '' {i | w i = d})) := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨i, rfl⟩
    · rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_one K w)]
      split_ifs with h
      · exact ⟨one_mem_inputs, fun h' => absurd h h'⟩
      · exact ⟨zero_mem _, fun _ => zero_mem _⟩
    · rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_X K w i)]
      split_ifs with h
      · exact ⟨X_mem_inputs i, fun _ => Submodule.subset_span ⟨i, h.symm, rfl⟩⟩
      · exact ⟨zero_mem _, fun _ => zero_mem _⟩
  | zero => rw [map_zero]; exact ⟨zero_mem _, fun _ => zero_mem _⟩
  | add f g _ _ hf hg => rw [map_add]; exact ⟨add_mem hf.1 hg.1, fun h => add_mem (hf.2 h) (hg.2 h)⟩
  | smul c f _ hf =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ c hf.1, fun h => Submodule.smul_mem _ c (hf.2 h)⟩

/-- A free value of weight `d ≠ 0` is a combination of the variables of that weight. -/
theorem mem_span_of_mem_inputs {v : MvPolynomial σ K} {d : ℕ} (hv : v ∈ inputs K σ)
    (h : IsWeightedHomogeneous w v d) (hd : d ≠ 0) : v ∈ Submodule.span K (X '' {i | w i = d}) :=
  h.weightedHomogeneousComponent_same ▸ (component_mem_inputs hv d).2 hd

theorem HReach.component_mem (h : HReach w k V) (d : ℕ) :
    ∀ v ∈ V, weightedHomogeneousComponent w d v ∈ V := by
  induction h with
  | base => exact fun v hv => (component_mem_inputs hv d).1
  | step _ _ _ hf hg ih =>
    intro y hy
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    rw [map_add, map_smul, weightedHomogeneousComponent_of_mem (hf.mul hg)]
    split_ifs
    · exact mem_step.2 ⟨c, _, ih v hv, rfl⟩
    · exact mem_step.2 ⟨0, _, ih v hv, by simp⟩

/-- A product of another weight does not help. -/
theorem HReach.split (h : HReach w k V) {p t : MvPolynomial σ K} {e d : ℕ}
    (hp : IsWeightedHomogeneous w p e) (ht : IsWeightedHomogeneous w t d)
    (hm : t ∈ V ⊔ Submodule.span K {p}) :
    (e ≠ d → t ∈ V) ∧ (e = d → ∃ c : K, ∃ v ∈ V, IsWeightedHomogeneous w v d ∧ t = c • p + v) := by
  obtain ⟨c, v, hv, e'⟩ := mem_step.1 hm
  have := congrArg (weightedHomogeneousComponent w d) e'
  rw [ht.weightedHomogeneousComponent_same, map_add, map_smul] at this
  refine ⟨fun hne => ?_, ?_⟩
  · rw [this, hp.weightedHomogeneousComponent_ne d hne.symm, smul_zero, zero_add]
    exact h.component_mem d v hv
  · rintro rfl
    rw [hp.weightedHomogeneousComponent_same] at this
    exact ⟨c, _, h.component_mem e v hv, weightedHomogeneousComponent_isWeightedHomogeneous .., this⟩

/-- The products of weight `d` of two homogeneous free values, and the free values of weight `d`. -/
def firstLevel (K : Type*) [Field K] (w : σ → ℕ) (d : ℕ) : Set (MvPolynomial σ K) :=
  {p | (p ∈ inputs K σ ∧ IsWeightedHomogeneous w p d) ∨ ∃ f ∈ inputs K σ, ∃ g ∈ inputs K σ, ∃ i j, i + j = d ∧
    IsWeightedHomogeneous w f i ∧ IsWeightedHomogeneous w g j ∧ p = f * g}

/-- What the list `ws` of the weights of the multiplications says about the values of weight `d`. -/
theorem HReach.weights (hw : ∀ i, w i ≠ 0) (h : HReach w k V) : ∃ ws : List ℕ, ws.length ≤ k ∧ ∀ d,
    (d ∉ ws → ∀ t ∈ V, IsWeightedHomogeneous w t d → t ∈ inputs K σ) ∧
    (ws.count d ≤ 1 → ∃ f g i j, i ≠ 0 ∧ j ≠ 0 ∧ IsWeightedHomogeneous w f i ∧
      IsWeightedHomogeneous w g j ∧ ∀ t ∈ V, IsWeightedHomogeneous w t d →
        ∃ c : K, ∃ v ∈ inputs K σ, IsWeightedHomogeneous w v d ∧ t = c • (f * g) + v) ∧
    ((∀ e ∈ ws, d ≤ e) → ∀ t ∈ V, IsWeightedHomogeneous w t d →
      t ∈ Submodule.span K (firstLevel K w d)) := by
  induction h with
  | base =>
    exact ⟨[], le_rfl, fun d => ⟨fun _ t ht _ => ht, fun _ => ⟨0, 0, 1, 1, one_ne_zero, one_ne_zero,
      isWeightedHomogeneous_zero .., isWeightedHomogeneous_zero .., fun t ht h => ⟨0, t, ht, h, by simp⟩⟩,
      fun _ t ht h => Submodule.subset_span (.inl ⟨ht, h⟩)⟩⟩
  | @step k i j V f g hV hf hg hi hj ih =>
    obtain ⟨ws, hl, ih⟩ := ih
    have const : ∀ {f g : MvPolynomial σ K}, g ∈ V → IsWeightedHomogeneous w f 0 → f * g ∈ V :=
      fun {f g} hg hf => by
        rw [← hf.weightedHomogeneousComponent_same, weightedHomogeneousComponent_zero _ hw,
          ← smul_eq_C_mul]
        exact V.smul_mem _ hg
    by_cases h0 : i = 0 ∨ j = 0
    · have : f * g ∈ V := h0.elim (fun h => const hg (h ▸ hi)) fun h => mul_comm g f ▸ const hf (h ▸ hj)
      rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)]
      exact ⟨ws, hl.trans (Nat.le_succ k), ih⟩
    obtain ⟨hi0, hj0⟩ := not_or.1 h0
    refine ⟨(i + j) :: ws, Nat.succ_le_succ hl, fun d => ?_⟩
    obtain ⟨a, b, c⟩ := ih d
    have split := fun t (ht : t ∈ V ⊔ Submodule.span K {f * g}) (h : IsWeightedHomogeneous w t d) =>
      hV.split (hi.mul hj) h ht
    by_cases hd : i + j = d
    · refine ⟨fun h => absurd (hd ▸ List.mem_cons_self) h, fun h => ⟨f, g, i, j, hi0, hj0, hi, hj,
        fun t ht h' => ?_⟩, fun h t ht h' => ?_⟩
      · obtain ⟨c, v, hv, hvd, e⟩ := (split t ht h').2 hd
        rw [hd, List.count_cons_self] at h
        exact ⟨c, v, a (List.count_eq_zero.1 (by omega)) v hv hvd, hvd, e⟩
      · obtain ⟨c', v, hv, hvd, rfl⟩ := (split t ht h').2 hd
        have h₁ := fun e he => h e (List.mem_cons_of_mem _ he)
        refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨f, ?_, g, ?_, i, j, hd, hi,
          hj, rfl⟩))) (c h₁ v hv hvd)
        · exact (ih i).1 (fun hm => by have := h₁ i hm; omega) f hf hi
        · exact (ih j).1 (fun hm => by have := h₁ j hm; omega) g hg hj
    · refine ⟨fun h t ht h' => a (fun hm => h (List.mem_cons_of_mem _ hm)) t ((split t ht h').1 hd) h',
        fun h => ?_, fun h t ht h' => c (fun e he => h e (List.mem_cons_of_mem _ he)) t
          ((split t ht h').1 hd) h'⟩
      obtain ⟨f', g', i', j', h₁, h₂, h₃, h₄, h₅⟩ := b (List.count_le_count_cons.trans h)
      exact ⟨f', g', i', j', h₁, h₂, h₃, h₄, fun t ht h' => h₅ t ((split t ht h').1 hd) h'⟩

theorem not_isUnit_of_homogeneous {f : MvPolynomial σ K} {i : ℕ} (h : IsWeightedHomogeneous w f i)
    (hi : i ≠ 0) : ¬IsUnit f := fun hu =>
  (hu.map constantCoeff).ne_zero (h.coeff_eq_zero 0 (by simpa using hi.symm))

theorem homogeneous_aeval {τ : Type*} {w' : τ → ℕ} {g : σ → MvPolynomial τ K}
    (hg : ∀ i, IsWeightedHomogeneous w' (g i) (w i)) {f : MvPolynomial σ K} {d : ℕ}
    (h : IsWeightedHomogeneous w f d) : IsWeightedHomogeneous w' (aeval g f) d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial s r hs =>
    rw [aeval_monomial, ← hs, Finsupp.weight_apply]
    exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => (hg i).pow _).C_mul r

end General

/-! ## The targets are irreducible -/
section Irreducible
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)

local notation "R" => MvPolynomial (Fin 2) K
local notation "n" => (X 0 : R)
local notation "l" => (X 1 : R)
local notation "κ" => Polynomial.C
local notation "T" => (Polynomial.X : Polynomial R)

private theorem not_dvd (i : Fin 2) (p : Fin 2 → K) (hp : p i = 0) {q : R} (hq : eval p q ≠ 0) :
    ¬(X i : R) ∣ q := by
  rintro ⟨c, rfl⟩
  simp [hp] at hq

private theorem relPrime (i : Fin 2) (p : Fin 2 → K) (hp : p i = 0) {q : R} (hq : eval p q ≠ 0) :
    IsRelPrime (X i : R) q :=
  X_prime.irreducible.isRelPrime_iff_not_dvd.2 (not_dvd i p hp hq)

private theorem relPrime_C {c : K} (hc : c ≠ 0) (q : R) : IsRelPrime (C c : R) q :=
  (hc.isUnit.map C).isRelPrime_left

private theorem irreducible_of_equiv {f : A K} {g : Polynomial R} (hg : Irreducible g)
    (e : finSuccEquiv K 2 f = g) : Irreducible f :=
  (MulEquiv.irreducible_iff (finSuccEquiv K 2)).1 (e ▸ hg)

private theorem eX : finSuccEquiv K 2 (X 0) = T := finSuccEquiv_X_zero
private theorem eN : finSuccEquiv K 2 (X 1) = κ n := finSuccEquiv_X_succ (j := 0)
private theorem eL : finSuccEquiv K 2 (X 2) = κ l := finSuccEquiv_X_succ (j := 1)

include h2 in
theorem irreducible_dblX : Irreducible (dblX (X 0) (X 1) (X 2) : A K) := by
  refine irreducible_of_equiv (Polynomial.irreducible_C_mul_X_add_C (a := C (-2) * n ^ 2) (b := l ^ 2)
    (by simp [h2]) ((relPrime_C (neg_ne_zero.2 h2) _).mul_left
      (relPrime 0 ![0, 1] rfl (by simp)).pow_left)) ?_
  simp only [dblX, map_sub, map_mul, map_pow, map_neg, map_ofNat, eX, eN, eL]; ring

include h2 h3 in
theorem irreducible_dblN : Irreducible (dblN (X 0) (X 1) (X 2) : A K) := by
  have h6 : -(2 * 3 : K) ≠ 0 := neg_ne_zero.2 (mul_ne_zero h2 h3)
  refine irreducible_of_equiv (Polynomial.irreducible_C_mul_X_add_C (a := C (-(2 * 3)) * (l * n ^ 2))
    (b := 2 * l ^ 3 + n ^ 4) (by simp [h2, h3]) ((relPrime_C h6 _).mul_left
      ((relPrime 1 ![1, 0] rfl (by simp)).mul_left
        (relPrime 0 ![0, 1] rfl (by simp [h2])).pow_left))) ?_
  simp only [dblN, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, eX, eN, eL]; ring

include h3 in
theorem irreducible_dblL : Irreducible (dblL (X 0) (X 1) (X 2) : A K) := by
  have h9 : (3 * 3 : K) ≠ 0 := mul_ne_zero h3 h3
  obtain ⟨q, hq⟩ : ∃ q : Polynomial R, q = κ (C (3 * 3) * n ^ 4) * T ^ 2 + κ (l * (-12 * l * n ^ 2)) * T
    + κ (l * (3 * l ^ 3 + n ^ 4)) := ⟨_, rfl⟩
  have hc : (C (3 * 3) * n ^ 4 : R) ≠ 0 := by simp [h3]
  have hd : q.degree = 2 := hq ▸ Polynomial.degree_quadratic hc
  have hl : q.leadingCoeff = C (3 * 3) * n ^ 4 := hq ▸ Polynomial.leadingCoeff_quadratic hc
  have c₀ : q.coeff 0 = l * (3 * l ^ 3 + n ^ 4) := by
    rw [hq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero]; simp
  have c₁ : q.coeff 1 = l * (-12 * l * n ^ 2) := by
    rw [hq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ]; simp
  refine irreducible_of_equiv (g := q) (Polynomial.irreducible_of_eisenstein_criterion
    (P := Ideal.span {l}) ((Ideal.span_singleton_prime (X_ne_zero _)).2 X_prime) ?_ ?_ ?_ ?_ ?_) ?_
  · rw [hl, Ideal.mem_span_singleton]
    exact not_dvd 1 ![1, 0] rfl (by simp [h3])
  · intro k hk
    rw [hd] at hk
    have : k < 2 := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton]
    interval_cases k
    · exact c₀ ▸ dvd_mul_right _ _
    · exact c₁ ▸ dvd_mul_right _ _
  · rw [hd]; norm_num
  · rw [c₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two,
      mul_dvd_mul_iff_left (X_ne_zero _)]
    exact not_dvd 1 ![1, 0] rfl (by simp)
  · intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine ((relPrime_C h9 _).mul_left (relPrime 0 ![0, 1] rfl ?_).pow_left) ((hr q.natDegree).trans (dvd_of_eq hl))
      (c₀ ▸ hr 0)
    simp [h3]
  · simp only [hq, dblL, dblN, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, eX, eN, eL]; ring

end Irreducible

/-! ## The bounds -/

/-- The weights of `X, N, L, Z`. -/
def jacWeight : Fin 4 → ℕ := ![2, 3, 4, 1]

section Targets
variable {σ : Type*} {w : σ → ℕ} {x n l : MvPolynomial σ K} (hx : IsWeightedHomogeneous w x 2)
  (hn : IsWeightedHomogeneous w n 3) (hl : IsWeightedHomogeneous w l 4)
include hx hn hl

theorem homogeneous_targets : IsWeightedHomogeneous w (dblX x n l) 8 ∧
    IsWeightedHomogeneous w (dblN x n l) 12 ∧ IsWeightedHomogeneous w (dblL x n l) 16 := by
  have hv : IsWeightedHomogeneous w (n ^ 2 * x) 8 := (hn.pow 2).mul hx
  have hN : IsWeightedHomogeneous w (dblN x n l) 12 := by
    convert (((hl.pow 3).C_mul 2).sub ((hl.mul hv).C_mul 6)).add (hn.pow 4) using 1
    simp only [dblN, map_ofNat]; ring
  refine ⟨?_, hN, ?_⟩
  · convert (hl.pow 2).sub (hv.C_mul 2) using 1
    simp only [dblX, map_ofNat]; ring
  · convert (((hl.pow 2).sub (hv.C_mul 3)).pow 2).add (hl.mul hN) using 1
    simp only [dblL, map_ofNat]; ring

end Targets

theorem seven_le_of_hReach (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {k : ℕ} {V : Submodule K (A K)}
    (h : HReach ![2, 3, 4] k V) (hX : dblX (X 0) (X 1) (X 2) ∈ V) (hN : dblN (X 0) (X 1) (X 2) ∈ V)
    (hL : dblL (X 0) (X 1) (X 2) ∈ V) : 7 ≤ k := by
  obtain ⟨ws, hl, h⟩ := h.weights (by decide)
  obtain ⟨dX, dN, dL⟩ := homogeneous_targets (isWeightedHomogeneous_X K ![2, 3, 4] 0)
    (isWeightedHomogeneous_X K _ 1) (isWeightedHomogeneous_X K _ 2)
  have two : ∀ {d : ℕ} {t : A K}, 4 < d → t ∈ V → IsWeightedHomogeneous ![2, 3, 4] t d → Irreducible t →
      2 ≤ ws.count d := fun {d t} hd ht htd hi => by
    by_contra hc
    obtain ⟨f, g, i, j, hi0, hj0, hf, hg, e⟩ := (h d).2.1 (by omega)
    obtain ⟨c, v, hv, hvd, rfl⟩ := e t ht htd
    have := mem_span_of_mem_inputs hv hvd (by omega)
    have e : {i : Fin 3 | ![2, 3, 4] i = d} = ∅ := by
      ext i
      fin_cases i <;> simp <;> omega
    rw [e, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at this
    rw [this, add_zero, smul_eq_C_mul, ← mul_assoc] at hi
    exact (hi.isUnit_or_isUnit rfl).elim (not_isUnit_of_homogeneous (hf.C_mul c) hi0)
      (not_isUnit_of_homogeneous hg hj0)
  have low : 1 ≤ ws.countP (· < 8) := by
    by_contra hc
    have hm := (h 8).2.2 (fun e he => by simpa using List.countP_eq_zero.1 (by omega : ws.countP (· < 8) = 0) e he)
      _ hX dX
    have kill : ∀ {f : A K} {i : ℕ}, f ∈ inputs K (Fin 3) → IsWeightedHomogeneous ![2, 3, 4] f i → 4 ≤ i →
        aeval ![(1 : K), 1, 0] f = 0 := fun {f i} hf hi h4 => by
      refine (Submodule.span_le (p := LinearMap.ker (aeval ![(1 : K), 1, 0]).toLinearMap)).2 ?_
        (mem_span_of_mem_inputs hf hi (by omega))
      rintro _ ⟨j, hj, rfl⟩
      fin_cases j <;> simp at hj ⊢ <;> omega
    have : aeval ![(1 : K), 1, 0] (dblX (X 0) (X 1) (X 2) : A K) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker (aeval ![(1 : K), 1, 0]).toLinearMap)).2 ?_ hm
      rintro p (⟨hp, hp'⟩ | ⟨f, hf, g, hg, i, j, e, hi, hj, rfl⟩)
      · exact kill hp hp' (by omega)
      · change aeval _ (f * g) = 0
        rw [map_mul]
        rcases le_total 4 i with h4 | h4
        · rw [kill hf hi h4, zero_mul]
        · rw [kill hg hj (by omega), mul_zero]
    simp [dblX, map_ofNat, h2] at this
  have sum : ∀ ws : List ℕ, ws.countP (· < 8) + ws.count 8 + ws.count 12 + ws.count 16 ≤ ws.length := by
    intro ws
    induction ws with
    | nil => simp
    | cons e ws ih =>
      simp only [List.countP_cons, List.count_cons, List.length_cons, beq_iff_eq, decide_eq_true_eq]
      split_ifs <;> omega
  have := two (by omega) hX dX (irreducible_dblX h2)
  have := two (by omega) hN dN (irreducible_dblN h2 h3)
  have := two (by omega) hL dL (irreducible_dblL h3)
  have := sum ws
  omega

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- At `Z = 0` a homogeneous program stays one, and it loses a product unless `Z` has been in no factor. -/
theorem HReach.substZ_zero {k : ℕ} {W : Submodule K (B K)} (h : HReach jacWeight k W) :
    ∃ j V, HReach ![2, 3, 4] j V ∧ (∀ y ∈ W, substZ 0 y ∈ V) ∧ j ≤ k ∧
      (j < k ∨ ∀ y ∈ W, ∃ (v : A K) (c : K), y = incl v + c • z) := by
  have down : ∀ {f : B K} {i : ℕ}, IsWeightedHomogeneous jacWeight f i →
      IsWeightedHomogeneous ![2, 3, 4] (substZ 0 f) i := fun h => homogeneous_aeval (fun i => by
    fin_cases i
    exacts [isWeightedHomogeneous_X K _ 0, isWeightedHomogeneous_X K _ 1, isWeightedHomogeneous_X K _ 2,
      isWeightedHomogeneous_zero ..]) h
  have up : ∀ {f : A K} {i : ℕ}, IsWeightedHomogeneous ![2, 3, 4] f i →
      IsWeightedHomogeneous jacWeight (incl f) i := fun h => homogeneous_aeval (fun i => by
    fin_cases i
    exacts [isWeightedHomogeneous_X K _ 0, isWeightedHomogeneous_X K _ 1,
      isWeightedHomogeneous_X K _ 2]) h
  have one : ∀ {f : B K}, IsWeightedHomogeneous jacWeight f 1 → substZ 0 f = 0 := fun h =>
    (down h).eq_zero_of_no_monomials fun d => by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      simp
      omega
  have free : ∀ {v : A K} {c : K} {i : ℕ}, IsWeightedHomogeneous jacWeight (incl v + c • z) i → i ≠ 1 →
      c = 0 := fun {v c i} h hi => by
    by_contra hc
    have hv := down h
    rw [map_add, map_smul, substZ_incl, substZ_z, smul_zero, add_zero] at hv
    have hz := h.sub (up hv)
    rw [add_sub_cancel_left, smul_eq_C_mul] at hz
    exact hi (IsWeightedHomogeneous.inj_right (by simp [hc]) hz
      ((isWeightedHomogeneous_X K jacWeight 3).C_mul c))
  induction h with
  | base =>
    have : ∀ y ∈ inputs K (Fin 4), ∃ v ∈ inputs K (Fin 3), ∃ c : K, y = incl v + c • z := by
      rcases remove_Z (K := K) .base with ⟨V, hV, h⟩ | ⟨_, _, j, _, h, _⟩
      · exact hV.zero_inv ▸ h
      · omega
    refine ⟨0, _, .base, fun y hy => ?_, le_rfl, .inr fun y hy => ?_⟩ <;>
      obtain ⟨v, hv, c, rfl⟩ := this y hy
    · rwa [map_add, map_smul, substZ_incl, substZ_z, smul_zero, add_zero]
    · exact ⟨v, c, rfl⟩
  | @step k i j W f g _ hf hg hi hj ih =>
    obtain ⟨m, V, hV, hm, hle, h⟩ := ih
    by_cases h1 : i = 1 ∨ j = 1
    · refine ⟨m, V, hV, fun y hy => ?_, by omega, .inl (by omega)⟩
      obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
      have : substZ 0 f * substZ 0 g = 0 :=
        mul_eq_zero.2 (h1.imp (fun h : i = 1 => one (h ▸ hi)) fun h : j = 1 => one (h ▸ hj))
      rw [map_add, map_smul, map_mul, this, smul_zero, zero_add]
      exact hm v hv
    refine ⟨m + 1, _, hV.step (hm f hf) (hm g hg) (down hi) (down hj), fun y hy => ?_, by omega,
      h.imp (by omega) fun h y hy => ?_⟩ <;> obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    · exact mem_step.2 ⟨c, _, hm v hv, by rw [map_add, map_smul, map_mul]⟩
    · obtain ⟨f', a, rfl⟩ := h f hf
      obtain ⟨g', b, rfl⟩ := h g hg
      obtain ⟨v', d, rfl⟩ := h v hv
      obtain rfl := free hi (not_or.1 h1).1
      obtain rfl := free hj (not_or.1 h1).2
      exact ⟨c • (f' * g') + v', d, by simp [add_assoc]⟩

/-- The numbers of multiplications with which a homogeneous program can compute all of `S` from `X, N, L, Z`. -/
def EnoughHomogeneous (S : List (B K)) : Set ℕ := {k | ∃ W, HReach jacWeight k W ∧ ∀ f ∈ S, f ∈ W}

theorem homogeneous_bounds (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {k : ℕ} {W : Submodule K (B K)}
    (h : HReach jacWeight k W) (hX : dblX x n l ∈ W) (hN : dblN x n l ∈ W) (hL : dblL x n l ∈ W) :
    7 ≤ k ∧ (n * z ∈ W → 8 ≤ k) := by
  obtain ⟨j, V, hV, hm, hle, h⟩ := h.substZ_zero
  have := seven_le_of_hReach h2 h3 hV
    (by simpa [dblX, substZ_x, substZ_n, substZ_l, map_ofNat] using hm _ hX)
    (by simpa [dblN, substZ_x, substZ_n, substZ_l, map_ofNat] using hm _ hN)
    (by simpa [dblL, dblN, substZ_x, substZ_n, substZ_l, map_ofNat] using hm _ hL)
  refine ⟨by omega, fun hZ => h.elim (by omega) fun h => ?_⟩
  obtain ⟨v, c, e⟩ := h _ hZ
  have e' := fun p : A K => congrArg (substZ p) e
  simp only [map_add, map_mul, map_smul, substZ_incl, substZ_n, substZ_z] at e'
  have e₀ := e' 0
  have e₁ := e' 1
  rw [mul_zero, smul_zero, add_zero] at e₀
  rw [← e₀, zero_add, mul_one] at e₁
  have f₀ := congrArg (eval fun _ => (0 : K)) e₁
  have f₁ := congrArg (eval fun _ => (1 : K)) e₁
  simp only [eval_X, smul_eval, map_one] at f₀ f₁
  exact absurd (f₀.trans f₁.symm) zero_ne_one

/-- The program `g = N², X g, L², L D, g², D², L N'` with `D = L² - 3 X g`. -/
theorem homogeneous_program : ∃ W : Submodule K (B K), HReach jacWeight 7 W ∧ dblX x n l ∈ W ∧
    dblN x n l ∈ W ∧ dblL x n l ∈ W := by
  have new : ∀ (V : Submodule K (B K)) (p : B K), p ∈ V ⊔ Submodule.span K {p} := fun V p =>
    mem_step.2 ⟨1, 0, V.zero_mem, by simp⟩
  have old : ∀ {V : Submodule K (B K)} {p v : B K}, v ∈ V → v ∈ V ⊔ Submodule.span K {p} := fun h =>
    Submodule.mem_sup_left h
  have hx := isWeightedHomogeneous_X K jacWeight 0
  have hn := isWeightedHomogeneous_X K jacWeight 1
  have hl := isWeightedHomogeneous_X K jacWeight 2
  have hD : IsWeightedHomogeneous jacWeight (l * l - C 3 * (x * (n * n)) : B K) 8 :=
    (hl.mul hl).sub ((hx.mul (hn.mul hn)).C_mul 3)
  have s₁ := (HReach.base (K := K)).step (X_mem_inputs 1) (X_mem_inputs 1) hn hn
  have s₂ := s₁.step (old (X_mem_inputs 0)) (new _ _) hx (hn.mul hn)
  have s₃ := s₂.step (old (old (X_mem_inputs 2))) (old (old (X_mem_inputs 2))) hl hl
  have mD := Submodule.sub_mem _ (new _ (l * l)) (Submodule.smul_mem _ (3 : K) (old (new
    (inputs K (Fin 4) ⊔ Submodule.span K {n * n}) (x * (n * n)))))
  have mX := Submodule.sub_mem _ (new _ (l * l)) (Submodule.smul_mem _ (2 : K) (old (new
    (inputs K (Fin 4) ⊔ Submodule.span K {n * n}) (x * (n * n)))))
  rw [smul_eq_C_mul] at mD mX
  have s₄ := s₃.step (old (old (old (X_mem_inputs 2)))) mD hl hD
  have s₅ := s₄.step (old (old (old (new _ _)))) (old (old (old (new _ _)))) (hn.mul hn) (hn.mul hn)
  have s₆ := s₅.step (old (old mD)) (old (old mD)) hD hD
  have eN : dblN x n l = (2 : K) • (l * (l * l - C 3 * (x * (n * n)))) + (n * n * (n * n) : B K) := by
    simp only [dblN, smul_eq_C_mul, map_ofNat]; ring
  have mN := fun V hV => (eN ▸ hV : dblN x n l ∈ (V : Submodule K (B K)))
  have mN₆ := mN _ (add_mem (Submodule.smul_mem _ _ (old (old (new _ _)))) (old (p :=
    (l * l - C 3 * (x * (n * n))) * (l * l - C 3 * (x * (n * n)))) (new (inputs K (Fin 4) ⊔ .span K {n * n}
      ⊔ .span K {x * (n * n)} ⊔ .span K {l * l} ⊔ .span K {l * (l * l - C 3 * (x * (n * n)))}) _)))
  refine ⟨_, s₆.step (old (old (old (old (old (old (X_mem_inputs 2))))))) mN₆ hl
    (homogeneous_targets hx hn hl).2.1, ?_, old mN₆, ?_⟩
  · convert old (old (old (old mX))) using 1
    simp only [dblX, map_ofNat]; ring
  · convert add_mem (old (new _ _)) (new _ _) using 1
    simp only [dblL, map_ofNat]; ring

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- STATUS: Over any field of characteristic not 2 or 3, among the division-free programs in which every factor is
homogeneous for the weights 2, 3, 4, 1 of the free variables `X, N, L, Z`, the least number of multiplications for
`X', N', L', N Z` at scale 1 is exactly eight (without the restriction it is seven, `isLeast_seven`). -/
theorem isLeast_eight_homogeneous :
    IsLeast (EnoughHomogeneous [dblX x n l, dblN x n l, dblL x n l, (n * z : B K)]) 8 := by
  constructor
  · obtain ⟨W, hW, hX, hN, hL⟩ := homogeneous_program (K := K)
    refine ⟨_, hW.step (hW.reach.base_le (X_mem_inputs 1)) (hW.reach.base_le (X_mem_inputs 3))
      (isWeightedHomogeneous_X K _ 1) (isWeightedHomogeneous_X K _ 3), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Submodule.mem_sup_left hX, Submodule.mem_sup_left hN, Submodule.mem_sup_left hL,
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  · rintro k ⟨W, hW, hm⟩
    exact (homogeneous_bounds h2 h3 hW (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp))).2
      (hm _ (by simp))

/-- STATUS: Among these homogeneous programs the least number of multiplications for `X', N', L'` at scale 1 is exactly seven
(without the restriction it is six, `isLeast_six_without_Z`). -/
theorem isLeast_seven_homogeneous :
    IsLeast (EnoughHomogeneous [dblX x n l, dblN x n l, (dblL x n l : B K)]) 7 := by
  constructor
  · obtain ⟨W, hW, hX, hN, hL⟩ := homogeneous_program (K := K)
    exact ⟨W, hW, by simp [hX, hN, hL]⟩
  · rintro k ⟨W, hW, hm⟩
    exact (homogeneous_bounds h2 h3 hW (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp))).1

end NistP.LowerBound
