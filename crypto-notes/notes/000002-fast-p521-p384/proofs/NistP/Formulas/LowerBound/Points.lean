import NistP.Formulas.LowerBound.Seven
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The seven-multiplication bound as a statement about points

A program of at most six products that doubles on all elliptic curves over a large field would
compute, as polynomials, the same weighted projective point as `(X', N', L', -N Z)`; its scale is
then a polynomial, since neither `N` nor `Z` divides `X'`. Only the bound for all four results is
carried over to points and to arbitrary denominators; the bounds without `Z'` or `L'` are proved
for polynomial scales.
-/
namespace NistP.LowerBound

open MvPolynomial

section Map
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

theorem getD_map (env : List R) (i : ℕ) :
    (env.map φ).getD i ((0 : ℤ) : S) = φ (env.getD i ((0 : ℤ) : R)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? <;> simp

theorem expr_eval_map (env : List R) (e : Expr) : e.eval (env.map φ) = φ (e.eval env) := by
  induction e with
  | var i => exact getD_map φ env i
  | _ => simp [Expr.eval, *]

theorem runLines_map (es : List Expr) (env : List R) :
    Slp.runLines (env.map φ) es = (Slp.runLines env es).map φ := by
  induction es generalizing env with
  | nil => rfl
  | cons e es ih => simp [Slp.runLines, expr_eval_map, ← ih]

theorem slp_eval_map (s : Slp) (inp : List R) : s.eval (inp.map φ) = (s.eval inp).map φ := by
  simp only [Slp.eval, runLines_map, getD_map, List.map_map, Function.comp_def]

end Map

variable {K : Type*} [Field K]

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- STATUS: In characteristic not 2 or 3, any four polynomials `X'', N'', L'', Z''` with `Z'' ≠ 0` that stand for the same point
and tangent as `X', N', L', -N Z` (as identities of polynomials, with weights 2, 3, 4, 1) need seven multiplications. -/
theorem seven_le_of_same_point (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {pX pN pL pZ : B K}
    (hZ : pZ ≠ 0) (hX : pX * (-(n * z)) ^ 2 = dblX x n l * pZ ^ 2)
    (hN : pN * (-(n * z)) ^ 3 = dblN x n l * pZ ^ 3)
    (hL : pL * (-(n * z)) ^ 4 = dblL x n l * pZ ^ 4) {k : ℕ} (h : k ∈ Enough [pX, pN, pL, pZ]) :
    7 ≤ k := by
  have dvd : ∀ i : Fin 4, i ≠ 2 → X i ∣ dblX x n l * pZ ^ 2 → X i ∣ pZ := fun i hi hd => by
    refine X_prime.dvd_of_dvd_pow ((X_prime.dvd_or_dvd hd).resolve_left ?_)
    rintro ⟨g, hg⟩
    have := congrArg (eval ![0, 0, 1, 0]) hg
    fin_cases i <;> simp [dblX] at hi this
  obtain ⟨v, hv⟩ := dvd 1 (by decide) ⟨pX * n * z ^ 2, by linear_combination -hX⟩
  have hz : z ∣ n * v := hv ▸ dvd 3 (by decide) ⟨pX * n ^ 2 * z, by linear_combination -hX⟩
  obtain ⟨w, rfl⟩ := (X_prime.dvd_or_dvd hz).resolve_left (by simp [X_dvd_X])
  have hw : -w ≠ 0 := neg_ne_zero.2 fun h0 => hZ (by rw [hv, h0]; ring)
  have hnz : -(n * z) ≠ (0 : B K) := neg_ne_zero.2 (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have eX : pX = (-w) ^ 2 * dblX x n l :=
    mul_right_cancel₀ (pow_ne_zero 2 hnz) (by rw [hX, hv]; ring)
  have eN : pN = (-w) ^ 3 * dblN x n l :=
    mul_right_cancel₀ (pow_ne_zero 3 hnz) (by rw [hN, hv]; ring)
  have eL : pL = (-w) ^ 4 * dblL x n l :=
    mul_right_cancel₀ (pow_ne_zero 4 hnz) (by rw [hL, hv]; ring)
  obtain ⟨W, hW, hm⟩ := h
  refine seven_le h2 h3 hw ⟨W, hW, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm ⊢
  refine ⟨eX ▸ hm.1, eN ▸ hm.2.1, eL ▸ hm.2.2.1, W.neg_mem_iff.1 ?_⟩
  convert hm.2.2.2 using 1
  rw [hv]; ring

/-- `s` doubles on all elliptic curves over `K`: from `(X, N, L, Z)` of a finite point that does
not have order two it makes four numbers `(X', N', L', Z')`, which belong to the double unless
`Z' = 0`; and `Z'` is not always `0`. (Remark: a program for minus the double becomes one for the
double by a sign in `Z'`, which is free.) -/
def Doubles [DecidableEq K] (s : Slp) : Prop :=
  (∀ (a b : K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (P : Pt a b) (X N L Z : K), Over P Z X N →
    L = 3 * X ^ 2 + a * Z ^ 4 → N * Z ≠ 0 →
    ∃ X' N' L' Z', s.eval [X, N, L, Z] = [X', N', L', Z'] ∧
      (Z' ≠ 0 → Over (P + P) Z' X' N' ∧ L' = 3 * X' ^ 2 + a * Z' ^ 4)) ∧
  ∃ X N L Z X' N' L' Z' : K, s.eval [X, N, L, Z] = [X', N', L', Z'] ∧ Z' ≠ 0

/-- All values of `X, N, L, Z` outside a hypersurface belong to a point of an elliptic curve. -/
theorem exists_curve (h2 : (2 : K) ≠ 0) {X N L Z : K} (hNZ : N * Z ≠ 0)
    (hD : 64 * (L - 3 * X ^ 2) ^ 3 + 27 * (N ^ 2 - 4 * X ^ 3 - 4 * (L - 3 * X ^ 2) * X) ^ 2 ≠ 0) :
    ∃ a b : K, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ L = 3 * X ^ 2 + a * Z ^ 4 ∧
      ∃ P : Pt a b, Over P Z X N := by
  have hN := left_ne_zero_of_mul hNZ
  have hZ := right_ne_zero_of_mul hNZ
  obtain ⟨x₀, rfl⟩ : ∃ x₀, X = x₀ * Z ^ 2 := ⟨X / Z ^ 2, by field_simp⟩
  obtain ⟨y₀, rfl⟩ : ∃ y₀, N = 2 * y₀ * Z ^ 3 := ⟨N / (2 * Z ^ 3), by field_simp⟩
  obtain ⟨a, rfl⟩ : ∃ a, L = 3 * (x₀ * Z ^ 2) ^ 2 + a * Z ^ 4 :=
    ⟨(L - 3 * (x₀ * Z ^ 2) ^ 2) / Z ^ 4, by field_simp; ring⟩
  refine ⟨a, y₀ ^ 2 - x₀ ^ 3 - a * x₀, fun h0 => hD ?_, rfl, ?_⟩
  · linear_combination 16 * Z ^ 12 * h0
  · have hns : (short a (y₀ ^ 2 - x₀ ^ 3 - a * x₀)).Nonsingular x₀ y₀ := by
      rw [WeierstrassCurve.Affine.nonsingular_iff, short_equation_iff]
      refine ⟨by ring, .inr fun h => hN ?_⟩
      simp only [short] at h
      linear_combination Z ^ 3 * h
    exact ⟨_, x₀, y₀, ⟨hns, rfl⟩, rfl, rfl⟩

/-- A bound on the total degree. -/
def Deg (f : B K) (d : ℕ) : Prop := f.totalDegree ≤ d

namespace Deg
variable {f g : B K} {d e : ℕ}
theorem mono (h : Deg f d) (h' : d ≤ e) : Deg f e := le_trans h h'
theorem var (i : Fin 4) : Deg (X i : B K) 1 := (totalDegree_X i).le
theorem num (m : ℕ) [m.AtLeastTwo] : Deg (ofNat(m) : B K) 0 := by
  rw [← map_ofNat (C : K →+* B K) m]; exact (totalDegree_C _).le
theorem add (h : Deg f d) (h' : Deg g e) : Deg (f + g) (max d e) :=
  (totalDegree_add f g).trans (max_le_max h h')
theorem sub (h : Deg f d) (h' : Deg g e) : Deg (f - g) (max d e) :=
  (totalDegree_sub f g).trans (max_le_max h h')
theorem neg (h : Deg f d) : Deg (-f) d := (totalDegree_neg f).le.trans h
theorem mul (h : Deg f d) (h' : Deg g e) : Deg (f * g) (d + e) :=
  (totalDegree_mul f g).trans (add_le_add h h')
theorem pow (h : Deg f d) (m : ℕ) : Deg (f ^ m) (m * d) :=
  (totalDegree_pow f m).trans (Nat.mul_le_mul_left m h)
end Deg

/-- `k` products reach degree `2 ^ k` at most. -/
theorem Reach.deg {k : ℕ} {W : Submodule K (B K)} (h : Reach (inputs K (Fin 4)) k W) :
    ∀ f ∈ W, Deg f (2 ^ k) := by
  induction h with
  | base =>
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨i, rfl⟩
      · simp [Deg]
      · exact Deg.var i
    | zero => simp [Deg]
    | add f g _ _ hf hg => simpa using hf.add hg
    | smul a f _ hf => exact (totalDegree_smul_le a f).trans hf
  | step _ hf hg ih =>
    intro w hw
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hw
    refine (Deg.add ((totalDegree_smul_le c _).trans ((ih _ hf).mul (ih _ hg))) (ih v hv)).mono ?_
    rw [pow_succ]
    generalize 2 ^ _ = m
    omega

/-- Bound the degree of an explicit expression. -/
local macro "deg" : tactic =>
  `(tactic| (
    apply Deg.mono
    case h => repeat' with_reducible first
      | assumption | apply Deg.var | apply Deg.add | apply Deg.sub | apply Deg.neg | apply Deg.mul
      | apply Deg.pow | apply Deg.num
    decide))

/-- STATUS: Over a field of characteristic not 2 or 3 with at least 512 elements (finite or not),
four polynomials in `X, N, L, Z` whose values are `(X, N, L, Z)` of the double, over any
denominator, at the points of every elliptic curve `y² = x³ + a x + b` over that field, need at
least seven multiplications (constants of the field are free). -/
theorem seven_le_of_doubles_poly [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (S : Finset K) (hS : 512 ≤ S.card) {pX pN pL pZ : B K} {k : ℕ}
    (hk : k ∈ Enough [pX, pN, pL, pZ]) (hZ : pZ ≠ 0)
    (h : ∀ a b : K, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (P : Pt a b) (v : Fin 4 → K),
      Over P (v 3) (v 0) (v 1) → v 2 = 3 * v 0 ^ 2 + a * v 3 ^ 4 → v 1 * v 3 ≠ 0 → eval v pZ ≠ 0 →
      Over (P + P) (eval v pZ) (eval v pX) (eval v pN) ∧
        eval v pL = 3 * eval v pX ^ 2 + a * eval v pZ ^ 4) : 7 ≤ k := by
  by_contra hlt
  refine hlt ?_
  let D : B K := n * z *
    (64 * (l - 3 * x ^ 2) ^ 3 + 27 * (n ^ 2 - 4 * x ^ 3 - 4 * (l - 3 * x ^ 2) * x) ^ 2)
  have h27 : (27 : K) ≠ 0 := fun h => pow_ne_zero 3 h3 (by linear_combination h)
  have hD1 : eval ![0, 1, 0, 1] D ≠ 0 := by simpa [D] using h27
  have hD : D ≠ 0 := fun h0 => hD1 (by rw [h0, map_zero])
  have pt : ∀ v : Fin 4 → K, eval v D ≠ 0 → eval v pZ ≠ 0 →
      eval v pX * (-(v 1 * v 3)) ^ 2 = dblX (v 0) (v 1) (v 2) * eval v pZ ^ 2 ∧
      eval v pN * (-(v 1 * v 3)) ^ 3 = dblN (v 0) (v 1) (v 2) * eval v pZ ^ 3 ∧
      eval v pL * (-(v 1 * v 3)) ^ 4 = dblL (v 0) (v 1) (v 2) * eval v pZ ^ 4 := by
    intro v hv hz
    simp only [D, map_mul, map_add, map_sub, map_pow, map_ofNat, eval_X] at hv
    obtain ⟨a, b, hab, hl, P, hP⟩ :=
      exists_curve h2 (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)
    obtain ⟨⟨x₁, y₁, h₁, fX, fN⟩, fL⟩ := h a b hab P v hP hl (left_ne_zero_of_mul hv) hz
    obtain ⟨⟨x₂, y₂, h₂, eX, eN⟩, eL⟩ := double_over h2 hP hl (left_ne_zero_of_mul hv)
    obtain ⟨rfl, rfl⟩ := h₁.unique h₂
    refine ⟨?_, ?_, ?_⟩
    · rw [eX, fX]; ring
    · rw [eN, fN]; ring
    · rw [eL, eX, fL, fX]; ring
  have dD : Deg D 8 := by simp only [D]; deg
  clear_value D
  have dp : ∀ f ∈ [pX, pN, pL, pZ], Deg f 64 := fun f hf => by
    obtain ⟨W, hW, hm⟩ := hk
    exact (hW.deg f (hm f hf)).mono
      (Nat.pow_le_pow_right (i := k) (j := 6) two_pos (by omega))
  have dX := dp pX (by simp)
  have dN := dp pN (by simp)
  have dL := dp pL (by simp)
  have dZ := dp pZ (by simp)
  have poly : ∀ {f g : B K}, Deg f 400 → Deg g 400 →
      (∀ v, eval v D ≠ 0 → eval v pZ ≠ 0 → eval v f = eval v g) → f = g := fun {f g} df dg hfg => by
    have d : Deg (D * pZ * (f - g)) 511 := by deg
    have := eq_zero_of_eval_zero_at_prod_finset (D * pZ * (f - g)) (fun _ => S)
      (fun i => by have := (degreeOf_le_totalDegree _ i).trans d; omega) fun v _ => by
        simp only [map_mul, map_sub]
        by_cases hv : eval v D * eval v pZ = 0
        · rw [hv, zero_mul]
        · rw [hfg v (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv), sub_self, mul_zero]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hZ))
  refine seven_le_of_same_point h2 h3 hZ
    (poly (by deg) (by simp only [dblX]; deg) fun v hv hz => ?_)
    (poly (by deg) (by simp only [dblN]; deg) fun v hv hz => ?_)
    (poly (by deg) (by simp only [dblL, dblN]; deg) fun v hv hz => ?_) hk <;>
  obtain ⟨eX, eN, eL⟩ := pt v hv hz
  · simpa [dblX] using eX
  · simpa [dblN] using eN
  · simpa [dblL, dblN] using eL

/-- STATUS: Over such a field, a straight-line program with integer constants that takes
`(X, N, L, Z)` of a point to `(X, N, L, Z)` of its double, over any denominator, on every elliptic
curve over that field, contains at least seven multiplications and squarings. -/
theorem seven_le_of_doubles [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (S : Finset K) (hS : 512 ≤ S.card) (s : Slp) (h : Doubles (K := K) s) :
    7 ≤ slpProducts s := by
  have ev : ∀ v : Fin 4 → K, (s.eval [x, n, l, z]).map (eval v) = s.eval [v 0, v 1, v 2, v 3] :=
    fun v => by rw [← slp_eval_map]; simp
  obtain ⟨h, X₀, N₀, L₀, Z₀, X₁, N₁, L₁, Z₁, e₀, hZ₁⟩ := h
  replace e₀ := (ev ![X₀, N₀, L₀, Z₀]).trans e₀
  obtain ⟨pX, pN, pL, pZ, e⟩ : ∃ pX pN pL pZ, s.eval [x, n, l, z] = [pX, pN, pL, (pZ : B K)] :=
    List.length_eq_four.1 (by simpa using congrArg List.length e₀)
  have hk := slpProducts_mem_enough s e
  rw [e] at ev e₀
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ev e₀
  have hZ : pZ ≠ 0 := fun h0 => hZ₁ (by rw [← e₀.2.2.2, h0, map_zero])
  refine seven_le_of_doubles_poly h2 h3 S hS hk hZ fun a b hab P v hP hl hNZ hz => ?_
  obtain ⟨X', N', L', Z', e', h'⟩ := h a b hab P _ _ _ _ hP hl hNZ
  rw [← ev] at e'
  simp only [List.cons.injEq, and_true] at e'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e'
  exact h' hz

/-- STATUS: The same over the field of `p ≥ 512` elements, `p` prime. The program has to be right
on all curves over that field; one that is right for `a = -3` alone is not covered. -/
theorem seven_le_of_doubles_zmod (p : ℕ) [Fact p.Prime] (hp : 512 ≤ p) (s : Slp)
    (h : Doubles (K := ZMod p) s) : 7 ≤ slpProducts s := by
  have ne : ∀ m : ℕ, 0 < m → m < p → (m : ZMod p) ≠ 0 := fun m h0 hm h =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m p).1 h)) (by omega)
  exact seven_le_of_doubles (by simpa using ne 2 (by omega) (by omega))
    (by simpa using ne 3 (by omega) (by omega)) Finset.univ (by simpa using hp) s h

/-- STATUS: Seven multiplications are enough: over any field of characteristic not 2, a program with seven multiplications and
squarings doubles on every curve, and its `Z'` is `-N Z`, so it fails at no point whose order is not two. -/
theorem exists_doubles_seven [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    ∃ s : Slp, Doubles (K := K) s ∧ slpProducts s = 7 ∧
      ∀ X N L Z : K, ∃ X' N' L', s.eval [X, N, L, Z] = [X', N', L', -(N * Z)] := by
  have ev : ∀ X N L Z : K, Slp.eval ⟨4, commonLines ++ [lineL, .neg lineZ], [10, 9, 11, 12]⟩
      [X, N, L, Z] = [dblX X N L, dblN X N L, dblL X N L, -(N * Z)] := fun X N L Z => by
    simp [Slp.eval, Slp.runLines, Expr.eval, commonLines, lineL, lineZ, dblX, dblN, dblL]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  exact ⟨_, ⟨fun a b _ P X N L Z hP hL hNZ => ⟨_, _, _, _, ev .., fun _ => double_over h2 hP hL hNZ⟩,
    0, 1, 0, 1, _, _, _, _, ev .., by simp⟩, by decide, fun X N L Z => ⟨_, _, _, ev ..⟩⟩

end NistP.LowerBound
