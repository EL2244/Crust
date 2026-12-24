import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkSolve
import Sylvanite.Spec.Lemmas.Math.Nizk.Decs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Core
/-!
Coin addition `addC`; additivity of `U₁`, `plane`, `rowW` and `degMsg`; blinding so a polynomial vanishes at up to `l`
distinct nonzero points; degree bounds; the `vanish` submodule.
-/
open Polynomial Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

def addC (c c' : Coins F K m k l η) : Coins F K m k l η :=
  ⟨c.ρ + c'.ρ, c.u₁ + c'.u₁, c.u₀ + c'.u₀, c.M + c'.M⟩

omit [Algebra F K] [DecidableEq F] [DecidableEq K] in
theorem addC_inj (c' : Coins F K m k l η) : Function.Injective fun c => addC c c' := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simpa [addC] using h

theorem getD_take {xs : List X} {n j : ℕ} (h : j < n) :
    (xs.take n).getD j default = xs.getD j default := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ### Additivity -/

omit [Inhabited X] [DecidableEq K] in
theorem plane_add (U U' : K[X]) (t : Fin e) : T.plane (U + U') t = T.plane U t + T.plane U' t := by
  simp only [plane, ← map_add]; congr 1; funext j; simp

omit [Algebra F K] [DecidableEq F] in
theorem U₁_add (c c' : Coins F K m k l η) : U₁ (addC c c') = U₁ c + U₁ c' := by simp [U₁, addC]

theorem rowW_add (W W' : Fin m → Fin k → F) (ρ ρ' : Polys F m l) :
    rowW (W + W') (ρ + ρ') = rowW W ρ + rowW W' ρ' := by
  funext i; simp only [rowW, Pi.add_apply, map_add]; ring

theorem degMsg_add {ι : Type} [Fintype ι] {d : ℕ} (Γ : Fin η → ι → F) (P P' : ι → F[X])
    (M M' : Polys F η d) : degMsg Γ (P + P') (M + M') = degMsg Γ P M + degMsg Γ P' M' := by
  funext j
  simp only [degMsg, Pi.add_apply, ← map_add (toFn (d + 1)), map_add (ofFn (d + 1)), mul_add,
    sum_add_distrib]
  congr 1; ring

/-! ### Existence -/

/-- Blinding coefficients that make a polynomial vanish at `l` nonzero points. -/
theorem pad {R : Type} [Field R] [DecidableEq R] (S : Finset ℕ) (pt : ℕ → R)
    (hinj : Set.InjOn pt S) (hne : ∀ i ∈ S, pt i ≠ 0) (hS : S.card ≤ l) (p : R[X]) :
    ∃ ρ : Fin (l + 1) → R, ∀ i ∈ S,
      (p + Polynomial.X ^ k * ofFn (l + 1) ρ).eval (pt i) = 0 := by
  have hd := Lagrange.degree_interpolate_lt (fun i => -(p.eval (pt i) / pt i ^ k)) hinj
  refine ⟨toFn _ (Lagrange.interpolate S pt fun i => -(p.eval (pt i) / pt i ^ k)), fun i hi => ?_⟩
  rw [ofFn_toFn (natDegree_le_of_degree_le (hd.le.trans (by exact_mod_cast hS))), eval_add,
    eval_mul, Lagrange.eval_interpolate_at_node _ hinj hi, eval_pow, eval_X]
  have := hne i hi
  field_simp; ring

theorem natDegree_pad {R : Type} [Field R] [DecidableEq R] {p : R[X]} (hp : p.natDegree ≤ k + l)
    (ρ : Fin (l + 1) → R) : (p + Polynomial.X ^ k * ofFn (l + 1) ρ).natDegree ≤ k + l :=
  (natDegree_add_le _ _).trans (max_le hp (natDegree_mul_le.trans
    (add_le_add (natDegree_X_pow_le _) (ofFn_natDegree_le _))))

theorem rowW_natDegree (W : Fin m → Fin k → F) (ρ : Polys F m l) (r : Fin m) :
    (rowW W ρ r).natDegree ≤ k + l :=
  natDegree_pad (natDegree_le_iff_coeff_eq_zero.2 fun _ h =>
    ofFn_coeff_eq_zero_of_ge _ (by omega)) _

theorem coeff_pad {R : Type} [Field R] (p q : R[X]) {c : ℕ} (hc : c < k) :
    (p + Polynomial.X ^ k * q).coeff c = p.coeff c := by
  rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

omit [Inhabited X] [DecidableEq K] in
theorem plane_eval {U : K[X]} (hU : U.natDegree ≤ k + l) (t : Fin e) (x : F) :
    (T.plane U t).eval x = T.basis.repr (U.eval (algebraMap F K x)) t := by
  rw [eval_eq_sum_range' (p := U) (n := k + l + 1) (by omega), plane, ofFn_eq_sum_monomial,
    eval_finsetSum, ← Fin.sum_univ_eq_sum_range (fun i => U.coeff i * algebraMap F K x ^ i),
    map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, ← map_pow, mul_comm (U.coeff j), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Polynomials of degree at most `d` that vanish on `S`. -/
def vanish (d : ℕ) (S : List ℕ) (pt : ℕ → K) : Submodule K K[X] where
  carrier := {p | p.natDegree ≤ d ∧ ∀ i ∈ S, p.eval (pt i) = 0}
  zero_mem' := by simp
  add_mem' := fun h h' => ⟨(natDegree_add_le _ _).trans (max_le h.1 h'.1),
    fun i hi => by rw [eval_add, h.2 i hi, h'.2 i hi, add_zero]⟩
  smul_mem' := fun c _ h => ⟨(natDegree_smul_le _ _).trans h.1,
    fun i hi => by rw [eval_smul, h.2 i hi, smul_zero]⟩

end Sylvanite.Nizk.ZkA
