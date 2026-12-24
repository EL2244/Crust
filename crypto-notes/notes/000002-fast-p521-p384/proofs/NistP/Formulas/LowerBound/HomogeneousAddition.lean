import NistP.Formulas.LowerBound.Homogeneous
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Homogeneous programs for an addition that updates L

Two points over one denominator are `(X, N)` and `(X + h, N + r)`, with `N = 2 Y`; `X, h, N, r` are free variables of
weights `2, 2, 3, 3`. Their sum `(X', N')` over the denominator times `-2 h`, with the numerator `L'` of its tangent's slope, takes
a homogeneous program (`HReach`) eight multiplications, and nine with `N'²`, which the next doubling needs. Factors of mixed
weight give all four values in eight multiplications. Whether they give `X', N', L'` in seven we do not know. The new
denominator is no target here, unlike `N Z` in the count of eight for the doubling.

**The proof.** The targets are irreducible, of weights `6, 9, 12`: two multiplications each, at least. The term `h³` needs a multiplication of
weight `4`. If there are only these seven, the products of weight `6` are `r²` and `h² (h + 2 X)`, those of weight `9` are
multiples of them, and all vanish where `r = h + 2 X = 0`, but `N'` does not.

**Not covered.** The new denominator, scales that are not constants (for these see `HomogeneousAdditionScaled`), a fixed `a` or curve, further inputs (the
denominator, `a`, the tangent's numerator of one of the points), division.
-/
namespace NistP.LowerBound

open MvPolynomial

section Targets
variable {R : Type*} [CommRing R]

/-- `X` of the sum. -/
def addX (x h r : R) : R := r ^ 2 - 4 * h ^ 2 * (h + 2 * x)
/-- `N = 2 Y` of the sum. -/
def addN (x h n r : R) : R := 2 * r ^ 3 - 8 * r * h ^ 2 * (h + 3 * x) + 8 * n * h ^ 3
/-- The tangent's numerator `L = 3 X² + a Z⁴` of the sum. -/
def addL (x h n r : R) : R :=
  (r ^ 2 - 4 * h ^ 3 - 12 * x * h ^ 2) * (r ^ 2 - 8 * h ^ 3 - 12 * x * h ^ 2) + r * addN x h n r

end Targets

/-- STATUS: Let `(X, N)` and `(X + h, N + r)` be points over the denominator `f`, and `-2 h f ≠ 0`. Over that denominator
`addX, addN` are their sum and `addL` is the numerator of the tangent's slope there. -/
theorem add_over {F : Type*} [Field F] [DecidableEq F] {a b : F} (h2 : (2 : F) ≠ 0) {P Q : Pt a b}
    {f x h n r : F} (hP : Over P f x n) (hQ : Over Q f (x + h) (n + r)) (hf : f * (-2 * h) ≠ 0) :
    Over (P + Q) (f * (-2 * h)) (addX x h r) (addN x h n r) ∧
      addL x h n r = 3 * addX x h r ^ 2 + a * (f * (-2 * h)) ^ 4 := by
  obtain ⟨h₁, h₂⟩ := Over.chord h2 hP hQ 2 (-2 * h) (-2 * r) (X := addX x h r) (N := addN x h n r) hf rfl
    (by ring) (by ring) (by rw [addX]; ring) (by rw [addX, addN]; ring)
  refine ⟨h₁, mul_left_cancel₀ h2 ?_⟩
  rw [h₂, addL, addX]; ring

variable {K : Type*} [Field K]

section General
variable {σ : Type*} {w : σ → ℕ} {k : ℕ} {V : Submodule K (MvPolynomial σ K)}

/-- A product of a program: its factors and their weights. -/
structure Factors (σ K : Type*) [Field K] where
  f : MvPolynomial σ K
  g : MvPolynomial σ K
  i : ℕ
  j : ℕ

/-- The products of weight `d`. -/
def ofWeight (ps : List (Factors σ K)) (d : ℕ) : List (Factors σ K) := ps.filter fun p => p.i + p.j = d

/-- A value of a weight that no input has is a combination of products of that weight. -/
theorem HReach.products (hw : ∀ i, w i ≠ 0) (h : HReach w k V) : ∃ ps : List (Factors σ K), ps.length ≤ k ∧
    (∀ p ∈ ps, p.f ∈ V ∧ p.g ∈ V ∧ IsWeightedHomogeneous w p.f p.i ∧ IsWeightedHomogeneous w p.g p.j ∧
      p.i ≠ 0 ∧ p.j ≠ 0) ∧
    ∀ d, d ≠ 0 → (∀ i, w i ≠ d) → ∀ t ∈ V, IsWeightedHomogeneous w t d →
      t ∈ Submodule.span K {q | ∃ p ∈ ofWeight ps d, q = p.f * p.g} := by
  induction h with
  | base =>
    refine ⟨[], le_rfl, by simp, fun d hd hw t ht h => ?_⟩
    have := mem_span_of_mem_inputs ht h hd
    rw [Set.eq_empty_of_forall_notMem (s := {i | w i = d}) hw, Set.image_empty, Submodule.span_empty] at this
    exact bot_le (a := Submodule.span K _) this
  | @step k i j V f g hV hf hg hi hj ih =>
    obtain ⟨ps, hl, hp, ih⟩ := ih
    have const : ∀ {f g : MvPolynomial σ K}, g ∈ V → IsWeightedHomogeneous w f 0 → f * g ∈ V :=
      fun {f g} hg hf => by
        rw [← hf.weightedHomogeneousComponent_same, weightedHomogeneousComponent_zero _ hw,
          ← smul_eq_C_mul]
        exact V.smul_mem _ hg
    by_cases h0 : i = 0 ∨ j = 0
    · have : f * g ∈ V := h0.elim (fun h => const hg (h ▸ hi)) fun h => mul_comm g f ▸ const hf (h ▸ hj)
      rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)]
      exact ⟨ps, hl.trans (Nat.le_succ k), hp, ih⟩
    obtain ⟨hi0, hj0⟩ := not_or.1 h0
    refine ⟨⟨f, g, i, j⟩ :: ps, Nat.succ_le_succ hl, fun p hm => ?_, fun d hd hw t ht h => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨Submodule.mem_sup_left hf, Submodule.mem_sup_left hg, hi, hj, hi0, hj0⟩
      · obtain ⟨a, b, c⟩ := hp p hm
        exact ⟨Submodule.mem_sup_left a, Submodule.mem_sup_left b, c⟩
    have old : ∀ t ∈ V, IsWeightedHomogeneous w t d →
        t ∈ Submodule.span K {q | ∃ p ∈ ofWeight (⟨f, g, i, j⟩ :: ps) d, q = p.f * p.g} := fun t ht h =>
      Submodule.span_mono (by
        rintro q ⟨p, hp, e⟩
        exact ⟨p, List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_filter.1 hp).1,
          (List.mem_filter.1 hp).2⟩, e⟩) (ih d hd hw t ht h)
    obtain ⟨s₁, s₂⟩ := hV.split (hi.mul hj) h ht
    by_cases e : i + j = d
    · obtain ⟨c, v, hv, hvd, rfl⟩ := s₂ e
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨f, g, i, j⟩, List.mem_filter.2 ⟨List.mem_cons_self, by simpa using e⟩, rfl⟩)) (old v hv hvd)
    · exact old t (s₁ e) h

private theorem relPrime_X (i : σ) (p : σ → K) (hp : p i = 0) {q : MvPolynomial σ K} (hq : eval p q ≠ 0) :
    IsRelPrime (X i) q :=
  X_prime.irreducible.isRelPrime_iff_not_dvd.2 (by
    rintro ⟨c, rfl⟩
    simp [hp] at hq)

private theorem irreducible_linear {t f g : MvPolynomial σ K} (i : σ) {c : K} (hc : c ≠ 0) (hf0 : f ≠ 0)
    (hf : f ∈ supported K {i}ᶜ) (hg : g ∈ supported K {i}ᶜ) (h : IsRelPrime f g)
    (e : t = C c * f * X i + g) : Irreducible t := by
  refine e ▸ irreducible_mul_X_add _ _ i (mul_ne_zero (C_ne_zero.2 hc) hf0)
    (fun hi => mem_supported.1 (mul_mem ((supported K {i}ᶜ).algebraMap_mem c) hf) hi rfl)
    (fun hi => mem_supported.1 hg hi rfl) ((hc.isUnit.map C).isRelPrime_left.mul_left h)

end General

/-- The weights of `X, h, N, r`. -/
def addWeight : Fin 4 → ℕ := ![2, 2, 3, 3]

/-! `B K` is the ring of polynomials in four variables, which are `X, h, N, r` in this file. -/

local notation "x" => (X 0 : B _)
local notation "h" => (X 1 : B _)
local notation "n" => (X 2 : B _)
local notation "r" => (X 3 : B _)

local macro "supp" : tactic => `(tactic| repeat' first
  | with_reducible exact X_mem_supported.2 (by simp) | with_reducible exact ofNat_mem _ _
  | with_reducible apply pow_mem | with_reducible apply sub_mem | with_reducible apply add_mem
  | with_reducible apply mul_mem)

theorem homogeneous_add : IsWeightedHomogeneous addWeight (addX x h r : B K) 6 ∧
    IsWeightedHomogeneous addWeight (addN x h n r : B K) 9 ∧
    IsWeightedHomogeneous addWeight (addL x h n r : B K) 12 := by
  have hh := isWeightedHomogeneous_X K addWeight 1
  have hr : IsWeightedHomogeneous addWeight (r : B K) 3 := isWeightedHomogeneous_X K addWeight 3
  have a : IsWeightedHomogeneous addWeight (r ^ 2 : B K) 6 := hr.pow 2
  have b : IsWeightedHomogeneous addWeight (h ^ 3 : B K) 6 := hh.pow 3
  have c : IsWeightedHomogeneous addWeight (x * h ^ 2 : B K) 6 :=
    (isWeightedHomogeneous_X K addWeight 0).mul (hh.pow 2)
  have hN : IsWeightedHomogeneous addWeight (addN x h n r : B K) 9 := by
    convert (hr.mul (((a.C_mul 2).sub (b.C_mul 8)).sub (c.C_mul 24))).add
      ((isWeightedHomogeneous_X K addWeight 2).mul (b.C_mul 8)) using 1
    simp only [addN, map_ofNat]; ring
  refine ⟨?_, hN, ?_⟩
  · convert (a.sub (b.C_mul 4)).sub (c.C_mul 8) using 1
    simp only [addX, map_ofNat]; ring
  · convert (((a.sub (b.C_mul 4)).sub (c.C_mul 12)).mul ((a.sub (b.C_mul 8)).sub (c.C_mul 12))).add
      (hr.mul hN) using 1
    simp only [addL, map_ofNat]; ring

/-- The substitution of `0` for `N` and `r`. -/
private noncomputable def α : B K →ₐ[K] B K := aeval ![x, h, 0, 0]

private theorem low_weight {f : B K} {d : ℕ} (hf : IsWeightedHomogeneous addWeight f d) :
    (d = 1 → f = 0) ∧ (d = 3 → α f = 0) ∧ (d = 2 ∨ d = 4 → α f = f) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    exact ⟨fun e => by rw [hp.1 e, hq.1 e, add_zero], fun e => by rw [map_add, hp.2.1 e, hq.2.1 e, add_zero],
      fun e => by rw [map_add, hp.2.2 e, hq.2.2 e]⟩
  | monomial s c hs =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hs
    simp only [addWeight, smul_eq_mul, Matrix.cons_val] at hs
    have e : α (monomial s c) = C c * (x ^ s 0 * h ^ s 1 * 0 ^ s 2 * 0 ^ s 3) := by
      rw [α, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]; rfl
    refine ⟨fun _ => by omega, fun _ => ?_, fun _ => ?_⟩
    · have : s 2 ≠ 0 ∨ s 3 ≠ 0 := by omega
      rcases this with this | this <;> simp [e, this]
    · rw [e, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four,
        show s 2 = 0 by omega, show s 3 = 0 by omega]
      simp

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2

private theorem two_pow_ne (k : ℕ) {c : K} (e : c = 2 ^ k := by norm_num) : c ≠ 0 := e ▸ pow_ne_zero k h2

theorem irreducible_addX : Irreducible (addX x h r : B K) :=
  irreducible_linear 0 (c := -8) (f := h ^ 2) (g := r ^ 2 - 4 * h ^ 3) (neg_ne_zero.2 (two_pow_ne h2 3))
    (by simp) (by supp) (by supp) (relPrime_X 1 ![0, 0, 0, 1] rfl (by simp)).pow_left
    (by simp only [addX, map_neg, map_ofNat]; ring)

theorem irreducible_addN : Irreducible (addN x h n r : B K) :=
  irreducible_linear 2 (c := 8) (f := h ^ 3) (g := 2 * r ^ 3 - 8 * r * h ^ 2 * (h + 3 * x)) (two_pow_ne h2 3)
    (by simp) (by supp) (by supp) (relPrime_X 1 ![0, 0, 0, 1] rfl (by simp [h2])).pow_left
    (by simp only [addN, map_ofNat]; ring)

include h3

theorem irreducible_addL : Irreducible (addL x h n r : B K) :=
  irreducible_linear 2 (c := 8) (f := r * h ^ 3) (g := (r ^ 2 - 4 * h ^ 3 - 12 * x * h ^ 2)
      * (r ^ 2 - 8 * h ^ 3 - 12 * x * h ^ 2) + r * (2 * r ^ 3 - 8 * r * h ^ 2 * (h + 3 * x)))
    (two_pow_ne h2 3) (by simp) (by supp) (by supp)
    ((relPrime_X 3 ![0, 1, 0, 0] rfl (by simp [two_pow_ne h2 2 (c := 4), two_pow_ne h2 3 (c := 8)])).mul_left
      (relPrime_X 1 ![0, 0, 0, 1] rfl (by simpa [show (1 + 2 : K) = 3 by norm_num] using h3)).pow_left)
    (by simp only [addL, addN, map_ofNat]; ring)

theorem homogeneous_addition_bounds {k : ℕ} {V : Submodule K (B K)} (hV : HReach addWeight k V)
    (hX : addX x h r ∈ V) (hN : addN x h n r ∈ V) (hL : addL x h n r ∈ V) :
    8 ≤ k ∧ (addN x h n r ^ 2 ∈ V → 9 ≤ k) := by
  obtain ⟨ps, hl, hp, sp⟩ := hV.products (by decide)
  obtain ⟨dX, dN, dL⟩ := homogeneous_add (K := K)
  have mem : ∀ {d p}, p ∈ ofWeight ps d → p ∈ ps ∧ p.i + p.j = d := fun hm => by
    simpa [ofWeight] using hm
  have free : ∀ d, 3 < d → ∀ i, addWeight i ≠ d := fun d hd i => by
    fin_cases i <;> simp [addWeight] <;> omega
  have none : ∀ {d}, 3 < d → (ofWeight ps d).length = 0 → ∀ {t}, t ∈ V →
      IsWeightedHomogeneous addWeight t d → t = 0 := fun {d} hd h0 t ht htd => by
    simpa [List.length_eq_zero_iff.1 h0] using sp d (by omega) (free d hd) t ht htd
  have two : ∀ {d t}, 3 < d → t ∈ V → IsWeightedHomogeneous addWeight t d → Irreducible t →
      2 ≤ (ofWeight ps d).length := fun {d t} hd ht htd hi => by
    have hs := sp d (by omega) (free d hd) t ht htd
    match e : ofWeight ps d with
    | [] => exact absurd (none hd (by rw [e]; rfl) ht htd) hi.ne_zero
    | [p] =>
      obtain ⟨-, -, hf, hg, hi0, hj0⟩ := hp p (mem (e ▸ List.mem_singleton_self p)).1
      simp only [e, List.mem_singleton, exists_eq_left, Set.ofPred_eq_eq_singleton] at hs
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      rw [smul_eq_C_mul, ← mul_assoc] at hi
      exact ((hi.isUnit_or_isUnit rfl).elim (not_isUnit_of_homogeneous (hf.C_mul c) hi0)
        (not_isUnit_of_homogeneous hg hj0)).elim
    | _ :: _ :: _ => simp
  have sum : ∀ ps : List (Factors (Fin 4) K), (ofWeight ps 4).length + (ofWeight ps 5).length
      + (ofWeight ps 6).length + (ofWeight ps 7).length + (ofWeight ps 9).length
      + (ofWeight ps 12).length + (ofWeight ps 18).length ≤ ps.length := by
    intro ps
    induction ps with
    | nil => simp [ofWeight]
    | cons p ps ih =>
      simp only [ofWeight, List.filter_cons, decide_eq_true_eq, List.length_cons] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
  have c₆ := two (by omega) hX dX (irreducible_addX h2)
  have c₉ := two (by omega) hN dN (irreducible_addN h2)
  have c₁₂ := two (by omega) hL dL (irreducible_addL h2 h3)
  have total := sum ps
  have αX : α (addX x h r : B K) = -(4 * h ^ 2 * (h + 2 * x)) := by simp [α, addX, map_ofNat]
  have n₀ : α (addX x h r : B K) ≠ 0 := fun e => by
    simpa [αX, two_pow_ne h2 2 (c := 4)] using congrArg (eval ![0, 1, 0, 0]) e
  have n₁ : α (addX x h r : B K) ≠ addX x h r := fun e => by
    rw [αX] at e
    simpa [addX] using congrArg (eval ![0, 0, 0, 1]) e
  have kind : ∀ p ∈ ofWeight ps 6, α (p.f * p.g) = 0 ∨
      (α (p.f * p.g) = p.f * p.g ∧ (ofWeight ps 4).length ≠ 0) := fun p hm => by
    obtain ⟨hm, e⟩ := mem hm
    obtain ⟨mf, mg, hf, hg, hi0, hj0⟩ := hp p hm
    have four : (p.i = 2 ∧ p.j = 4) ∨ (p.i = 4 ∧ p.j = 2) → α (p.f * p.g) = 0 ∨
        (α (p.f * p.g) = p.f * p.g ∧ (ofWeight ps 4).length ≠ 0) := fun e => by
      by_cases h4 : (ofWeight ps 4).length = 0
      · rcases e with ⟨-, e⟩ | ⟨e, -⟩
        · exact .inl (by simp [none (by omega) h4 mg (by rwa [e] at hg)])
        · exact .inl (by simp [none (by omega) h4 mf (by rwa [e] at hf)])
      · exact .inr ⟨by rw [map_mul, (low_weight hf).2.2 (by omega), (low_weight hg).2.2 (by omega)], h4⟩
    have : p.i = 1 ∨ p.j = 1 ∨ p.i = 3 ∨ (p.i = 2 ∧ p.j = 4) ∨ (p.i = 4 ∧ p.j = 2) := by omega
    rcases this with e | e | e | e
    · exact .inl (by simp [(low_weight hf).1 e])
    · exact .inl (by simp [(low_weight hg).1 e])
    · exact .inl (by simp [(low_weight hf).2.1 e])
    · exact four e
  have c₄ : (ofWeight ps 4).length ≠ 0 := fun h0 => n₀ ((Submodule.span_le
    (p := LinearMap.ker α.toLinearMap)).2 (by
      rintro _ ⟨p, hm, rfl⟩
      exact (kind p hm).resolve_right fun e => e.2 h0) (sp 6 (by omega) (free 6 (by omega)) _ hX dX))
  suffices 8 + (ofWeight ps 18).length ≤ k from ⟨by omega, fun hg => by
    have : (ofWeight ps 18).length ≠ 0 := fun h0 =>
      pow_ne_zero 2 (irreducible_addN h2).ne_zero (none (by omega) h0 hg (dN.pow 2))
    omega⟩
  by_contra hk
  obtain ⟨p, q, e⟩ := List.length_eq_two.1 (show (ofWeight ps 6).length = 2 by omega)
  let ev : B K →ₐ[K] K := aeval ![-1, 2, 1, 0]
  have evX : ev (addX x h r) = 0 := by simp [ev, addX, map_ofNat]
  have evα : ev (α (addX x h r)) = 0 := by simp [ev, αX, map_ofNat]
  have mixed : ∀ {u v : B K} {a b : K}, a • u + b • v = addX x h r → α u = u → α v = 0 →
      ev u = 0 ∧ ev v = 0 := fun {u v a b} e hu hv => by
    have e₁ : α (addX x h r) = a • u := by rw [← e, map_add, map_smul, map_smul, hu, hv, smul_zero, add_zero]
    have ha : a ≠ 0 := by rintro rfl; exact n₀ (by rw [e₁, zero_smul])
    have hb : b ≠ 0 := by rintro rfl; exact n₁ (by rw [e₁, ← e, zero_smul, add_zero])
    rw [e₁, map_smul, smul_eq_zero_iff_right ha] at evα
    rw [← e, map_add, map_smul, map_smul, evα, smul_zero, zero_add, smul_eq_zero_iff_right hb] at evX
    exact ⟨evα, evX⟩
  have set₆ : {t | ∃ s ∈ ofWeight ps 6, t = s.f * s.g} = {p.f * p.g, q.f * q.g} := by
    ext t; simp [e]
  have both : ev (p.f * p.g) = 0 ∧ ev (q.f * q.g) = 0 := by
    obtain ⟨a, b, e'⟩ := Submodule.mem_span_pair.1 (set₆ ▸ sp 6 (by omega) (free 6 (by omega)) _ hX dX)
    rcases kind p (by simp [e]) with hp | ⟨hp, -⟩ <;> rcases kind q (by simp [e]) with hq | ⟨hq, -⟩
    · exact absurd (by rw [← e', map_add, map_smul, map_smul, hp, hq]; simp) n₀
    · exact (mixed ((add_comm _ _).trans e') hq hp).symm
    · exact mixed e' hp hq
    · exact absurd (by rw [← e', map_add, map_smul, map_smul, hp, hq]) n₁
  have six : ∀ t ∈ V, IsWeightedHomogeneous addWeight t 6 → ev t = 0 := fun t ht htd => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (set₆ ▸ sp 6 (by omega) (free 6 (by omega)) t ht htd)
    rw [map_add, map_smul, map_smul, both.1, both.2]; simp
  have half : ∀ {f g : B K} {i j : ℕ}, g ∈ V → IsWeightedHomogeneous addWeight f i →
      IsWeightedHomogeneous addWeight g j → i ≠ 0 → i + j = 9 → i < j → ev f * ev g = 0 :=
    fun {f g i j} mg hf hg hi e hij => by
      have : i = 1 ∨ j = 7 ∨ j = 6 ∨ j = 5 := by omega
      rcases this with e | rfl | rfl | rfl
      · simp [(low_weight hf).1 e]
      · simp [none (by omega) (by omega) mg hg]
      · simp [six g mg hg]
      · simp [none (by omega) (by omega) mg hg]
  have : ev (addN x h n r) = 0 := (Submodule.span_le (p := LinearMap.ker ev.toLinearMap)).2 (by
    rintro _ ⟨s, hm, rfl⟩
    obtain ⟨hm, e⟩ := mem hm
    obtain ⟨mf, mg, hf, hg, hi0, hj0⟩ := hp s hm
    change ev _ = 0
    rw [map_mul]
    rcases lt_or_ge s.i s.j with hij | hij
    · exact half mg hf hg hi0 e hij
    · exact (mul_comm _ _).trans (half mf hg hf hj0 (by omega) (by omega)))
    (sp 9 (by omega) (free 9 (by omega)) _ hN dN)
  simp [ev, addN, map_ofNat, h2, two_pow_ne h2 3 (c := 8)] at this

end

/-- The first four multiplications `h², h³, X h², r²`, of all programs below. -/
private theorem start : ∃ W : Submodule K (B K), HReach addWeight 4 W ∧ h ^ 3 ∈ W ∧
    ∀ a b : K, r ^ 2 - C a * h ^ 3 - C b * (x * h ^ 2) ∈ W := by
  have old : ∀ {V : Submodule K (B K)} {p v : B K}, v ∈ V → v ∈ V ⊔ Submodule.span K {p} := fun hv =>
    Submodule.mem_sup_left hv
  have new : ∀ (V : Submodule K (B K)) (p : B K), p ∈ V ⊔ Submodule.span K {p} := fun V p =>
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  have hh := isWeightedHomogeneous_X K addWeight 1
  have hr := isWeightedHomogeneous_X K addWeight 3
  have s₁ := (HReach.base (K := K)).step (X_mem_inputs 1) (X_mem_inputs 1) hh hh
  have s₂ := s₁.step (old (X_mem_inputs 1)) (new _ _) hh (hh.mul hh)
  have s₃ := s₂.step (old (old (X_mem_inputs 0))) (old (new _ _)) (isWeightedHomogeneous_X K addWeight 0)
    (hh.mul hh)
  refine ⟨_, s₃.step (s₃.reach.base_le (X_mem_inputs 3)) (s₃.reach.base_le (X_mem_inputs 3)) hr hr, ?_,
    fun a b => ?_⟩
  · convert old (old (new _ _)) using 1
    ring
  · convert sub_mem (sub_mem (new _ _) (Submodule.smul_mem _ a (old (old (new _ _)))))
      (Submodule.smul_mem _ b (old (new _ _))) using 1
    simp only [smul_eq_C_mul]; ring

theorem homogeneous_addition_program : ∃ W : Submodule K (B K), HReach addWeight 8 W ∧ addX x h r ∈ W ∧
    addN x h n r ∈ W ∧ addL x h n r ∈ W := by
  have old : ∀ {V : Submodule K (B K)} {p v : B K}, v ∈ V → v ∈ V ⊔ Submodule.span K {p} := fun hv =>
    Submodule.mem_sup_left hv
  have new : ∀ (V : Submodule K (B K)) (p : B K), p ∈ V ⊔ Submodule.span K {p} := fun V p =>
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  obtain ⟨W, s₄, hJ, hE⟩ := start (K := K)
  have hh := isWeightedHomogeneous_X K addWeight 1
  have hr := isWeightedHomogeneous_X K addWeight 3
  have dJ : IsWeightedHomogeneous addWeight (h ^ 3 : B K) 6 := hh.pow 3
  have dE : ∀ a b : K, IsWeightedHomogeneous addWeight (r ^ 2 - C a * h ^ 3 - C b * (x * h ^ 2) : B K) 6 :=
    fun a b => ((show IsWeightedHomogeneous addWeight (r ^ 2 : B K) 6 from hr.pow 2).sub (dJ.C_mul a)).sub
      (((isWeightedHomogeneous_X K addWeight 0).mul (hh.pow 2)).C_mul b)
  have s₅ := s₄.step (s₄.reach.base_le (X_mem_inputs 3)) (hE 4 12) hr (dE 4 12)
  have s₆ := s₅.step (s₅.reach.base_le (X_mem_inputs 2)) (old hJ) (isWeightedHomogeneous_X K addWeight 2) dJ
  have mN : addN x h n r ∈ W ⊔ Submodule.span K {r * (r ^ 2 - C 4 * h ^ 3 - C 12 * (x * h ^ 2))}
      ⊔ Submodule.span K {n * h ^ 3} := by
    convert add_mem (Submodule.smul_mem _ (2 : K) (old (new _ _))) (Submodule.smul_mem _ (8 : K) (new _ _))
      using 1
    simp only [addN, smul_eq_C_mul, map_ofNat]; ring
  have s₇ := s₆.step (old (old (hE 4 12))) (old (old (hE 8 12))) (dE 4 12) (dE 8 12)
  refine ⟨_, s₇.step (s₇.reach.base_le (X_mem_inputs 3)) (old mN) hr homogeneous_add.2.1, ?_,
    old (old mN), ?_⟩
  · convert old (old (old (old (hE 4 8)))) using 1
    simp only [addX, map_ofNat]; ring
  · convert add_mem (old (new _ _)) (new _ _) using 1
    simp only [addL, map_ofNat]; ring

/-- STATUS: Without the restriction to homogeneous factors, eight multiplications give `X', N', L'` and `N'²` of the sum of two
points over one denominator. -/
theorem eight_products_with_square :
    8 ∈ Enough [addX x h r, addN x h n r, addL x h n r, (addN x h n r ^ 2 : B K)] := by
  have old : ∀ {V : Submodule K (B K)} {p v : B K}, v ∈ V → v ∈ V ⊔ Submodule.span K {p} := fun hv =>
    Submodule.mem_sup_left hv
  have new : ∀ (V : Submodule K (B K)) (p : B K), p ∈ V ⊔ Submodule.span K {p} := fun V p =>
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  obtain ⟨W, s, hJ, hE⟩ := start (K := K)
  have s₄ := s.reach
  have hJ := W.smul_mem (4 : K) hJ
  have hr := s₄.base_le (X_mem_inputs 3)
  have s₅ := s₄.step hJ (add_mem (s₄.base_le (X_mem_inputs 2)) (hE 4 12))
  have s₆ := s₅.step (old (hE 4 12)) (old (sub_mem hr hJ))
  generalize eE : (r ^ 2 - C 4 * h ^ 3 - C 12 * (x * h ^ 2) : B K) = E at s₅ s₆
  have mE : E ∈ W := eE ▸ hE 4 12
  have mN : addN x h n r ∈ W ⊔ Submodule.span K {(4 : K) • h ^ 3 * (n + E)}
      ⊔ Submodule.span K {E * (r - (4 : K) • h ^ 3)} := by
    convert add_mem (Submodule.smul_mem _ (2 : K) (old (new _ _))) (Submodule.smul_mem _ (2 : K) (new _ _))
      using 1
    simp only [addN, ← eE, smul_eq_C_mul, map_ofNat]; ring
  have s₇ := s₆.step (sub_mem (old (old mE)) mN) (sub_mem (add_mem (old (old mE)) mN) (old (old hr)))
  refine ⟨_, s₇.step (old mN) (old mN), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, old (old mN), ?_, pow_two (addN x h n r : B K) ▸ new _ _⟩
  · convert old (old (old (old (hE 4 8)))) using 1
    simp only [addX, map_ofNat]; ring
  · convert add_mem (add_mem (old (new _ _)) (old (old (new _ _)))) (new _ _) using 1
    simp only [addL, addN, ← eE, smul_eq_C_mul, map_ofNat]; ring

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- STATUS: Over any field of characteristic not 2 or 3, among the division-free programs in which every factor is
homogeneous for the weights 2, 2, 3, 3 of the free inputs `X, h, N, r`, the least number of multiplications for `X', N', L'` of
the sum of `(X, N)` and `(X + h, N + r)` is exactly eight. -/
theorem isLeast_eight_homogeneous_addition : IsLeast {k | ∃ W : Submodule K (B K), HReach addWeight k W ∧
    addX x h r ∈ W ∧ addN x h n r ∈ W ∧ addL x h n r ∈ W} 8 :=
  ⟨homogeneous_addition_program, fun _ ⟨_, hW, hX, hN, hL⟩ =>
    (homogeneous_addition_bounds h2 h3 hW hX hN hL).1⟩

/-- STATUS: With `N'²` as a further result the least number for homogeneous programs is exactly nine, one more than
`eight_products_with_square` needs. -/
theorem isLeast_nine_homogeneous_addition : IsLeast {k | ∃ W : Submodule K (B K), HReach addWeight k W ∧
    addX x h r ∈ W ∧ addN x h n r ∈ W ∧ addL x h n r ∈ W ∧ addN x h n r ^ 2 ∈ W} 9 := by
  refine ⟨?_, fun _ ⟨_, hW, hX, hN, hL, hg⟩ => (homogeneous_addition_bounds h2 h3 hW hX hN hL).2 hg⟩
  obtain ⟨W, hW, hX, hN, hL⟩ := homogeneous_addition_program (K := K)
  exact ⟨_, hW.step hN hN homogeneous_add.2.1 homogeneous_add.2.1, Submodule.mem_sup_left hX,
    Submodule.mem_sup_left hN, Submodule.mem_sup_left hL,
    pow_two (addN x h n r : B K) ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩

end NistP.LowerBound
