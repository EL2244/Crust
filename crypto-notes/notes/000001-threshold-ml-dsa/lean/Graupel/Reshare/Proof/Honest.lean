import Graupel.Proof.TwoBindAll
import Graupel.Reshare.Statement.Sound
/-! # Graupel's resharing: true shares pass, and the tie to a party's test -/
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof Graupel.Proof.Bind
open scoped ENNReal

theorem lin_eval (rho : Fin 46080 → ℤ) (c1 : Fin 3 → RQ) (p : RQ[X]) :
    ∃ q : (ZMod Q)[X], q.natDegree ≤ p.natDegree ∧ ∀ i : ℕ, q.eval (i : ZMod Q) = Range.inner rho (joined fun r => c1 r * p.eval (i : RQ)) := by
  let φ : RQ →+ ZMod Q := AddMonoidHom.mk' (fun x => Range.inner rho (joined fun r => c1 r * x)) fun x y => by
    simpa [mul_add] using inner_plus rho (fun r => c1 r * x) (fun r => c1 r * y) 1
  have hφ (x : RQ) : φ x = Range.inner rho (joined fun r => c1 r * x) := congrFun (AddMonoidHom.mk'_apply _ _) x
  clear_value φ
  have nat (d : ℕ) (x : RQ) : φ (d * x) = d * φ x := by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  refine ⟨∑ k ∈ range (p.natDegree + 1), monomial k (φ (p.coeff k)), natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hk)), fun i => ?_⟩
  refine Eq.trans ?_ (hφ (p.eval (i : RQ)))
  rw [eval_eq_sum_range (p := p), map_sum, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_monomial, mul_comm (p.coeff k), ← Nat.cast_pow, ← Nat.cast_pow, nat, mul_comm]
theorem honestValue : HonestValue := by
  rintro t H key c1 e F b β rho ⟨p, hp, p0, pv⟩ ⟨s, hs, s0, sv⟩
  obtain ⟨q, hq, qv⟩ := lin_eval rho c1 p
  set c0 : Fin 3 → RQ := bodies key c1 e with hc0
  have add (x : RQ) : Range.inner rho (joined fun r => c0 r + c1 r * x) =
      Range.inner rho (joined c0) + Range.inner rho (joined fun r => c1 r * x) := by
    simpa using inner_plus rho c0 (fun r => c1 r * x) 1
  refine ⟨C (Range.inner rho (joined c0)) + q + s, ?_, ?_, fun i hi => ?_⟩
  · exact (natDegree_add_le ..).trans_lt (max_lt ((natDegree_add_le ..).trans_lt
      (max_lt (by rw [natDegree_C]; omega) (by omega))) hs)
  · have := qv 0
    rw [Nat.cast_zero, Nat.cast_zero, p0] at this
    rw [eval_add, eval_add, eval_C, s0, this, ← add, errorSum,
      show (fun r => c0 r + c1 r * key) = fun r => ringElement (e r) from funext fun r => by simp only [hc0, bodies]; ring]
  · rw [eval_add, eval_add, eval_C, sv i hi, qv i, pv i hi, ← add]

theorem sum_split {R : Type} [AddCommMonoid R] {m n N : ℕ} (h : m * n = N) (f : Fin N → R) : ∑ k, f k =
    ∑ z : Fin m, ∑ k : Fin n, f (Fin.cast h (finProdFinEquiv (z, k))) := by
  subst h; exact (finProdFinEquiv.sum_comp f).symm.trans (Fintype.sum_prod_type _)
theorem inner_joined (rho : Fin 46080 → ℤ) (x : Fin 3 → RQ) : Range.inner rho (joined x) =
    ∑ z : Fin 3, ∑ k : Fin 15360, (rho ⟨15360 * z + k, by omega⟩ : ZMod Q) * coefs (x z) k := by
  rw [Range.inner, sum_split (m := 3) (n := 15360) (by norm_num)]
  with_reducible refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
  rw [← joined_at x z k]
  exact congrArg (fun i => ((rho i : ℤ) : ZMod Q) * joined x i) (Fin.ext (add_comm k.val (15360 * z.val)))
theorem smallSum : SmallSum := fun e rho he hr =>
  ⟨_, innerProduct e (fun r k => rho ⟨15360 * r + k, by omega⟩) he fun _ _ => hr _, by
    simp only [errorSum, inner_joined, coefs_red, Int.cast_sum, Int.cast_mul]⟩
theorem honestPass : HonestPass := by
  intro t H key c1 e F b β he hF hb
  refine chance_eq_one _ fun rho hr l => ⟨_, ?_, honestValue t H key c1 e F (b · l) (β l) (rho l) hF (hb l).1⟩
  obtain ⟨y, hy, ey⟩ := under_iff.1 (hb l).2
  obtain ⟨z, hz, ez⟩ := smallSum e (rho l) he (in_range hr l)
  have : |(z : ℝ)| ≤ 2 ^ 31 := hz.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (30.91 : ℝ) ≤ (31 : ℕ))).trans
    (Real.rpow_natCast 2 31).le)
  have hz' : |z| ≤ 2 ^ 31 := by exact_mod_cast this
  refine under_iff.2 ⟨z + y, (abs_add_le ..).trans_lt ?_, by rw [Int.cast_add, ez, ey]⟩
  norm_num at hy hz' ⊢; linarith
theorem honest : Honest := ⟨honestValue, smallSum, honestPass⟩

theorem coefs_eq (x : RQ) (k : Fin 15360) : coefs x k = coefficients x k := by
  have a (c) : coefficients.symm c = coefficientElement c := by
    rw [coefficients, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
  have : RQ.ofCoefficients (coefficients x) = x := by rw [← coefficientElement_eq, ← a, coefficients.symm_apply_apply]
  conv_lhs => rw [← this, coefs_ofCoefs]
/-- Lists that pass lie on polynomials. -/
theorem passes_poly {T N : ℕ} (pos : 0 < T) {l : Party → Values} (h : Reshare.Passes T N l) (v) : ∃ q : ZQ[X], q.natDegree < T ∧
    |(q.eval 0).valMinAbs| < 2 ^ 85 ∧ ∀ i : Party, i.val < N → q.eval (point i) = l i v := by
  let S : Finset Party := {j | j.val < T}
  let q : ZQ[X] := ∑ j ∈ S, (∏ k ∈ S.erase j, (X - C (point k)) * C (Ring.inverse (point j - point k))) * C (l j v)
  have ev (a) : q.eval a = (∑ j ∈ S, basis point S a j • l j) v := by
    simp only [q, basis, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨q, (natDegree_sum_le_of_forall_le (n := T - 1) _ _ fun j hj => ?_).trans_lt (by omega), ev 0 ▸ h.2 v,
    fun i m => (ev _).trans (congrFun (h.1 i m) v).symm⟩
  refine (natDegree_mul_C_le ..).trans ((natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun k _ =>
    (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)).trans ?_))
  rw [card_erase_of_mem hj, smul_eq_mul, Fin.card_filter_val_lt]; omega
theorem list_eq (table : Table) (w : Weights) (p : Point) (v) : listOf table w p v =
    Range.inner (n := 46080) (w v) (joined fun z => (zeroRow table z).1 + (zeroRow table z).2 * p.1) + p.2 v := by
  rw [inner_joined, add_comm]
  simp only [coefs_eq]
  rfl
theorem tied : Tied := by
  refine ⟨coefs_eq, fun table w T N H p l pos ok lists v => ?_⟩
  obtain ⟨q, deg, small, hit⟩ := passes_poly pos ok v
  refine ⟨_, ?_, q, deg, rfl, fun i m => ?_⟩
  · rw [Int.abs_eq_natAbs] at small
    exact_mod_cast small
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 m
    have : partyAt (j.val + 1) = j := Fin.ext (by simp [partyAt])
    simp only [this]
    exact (hit j (lists j mj).1).trans ((congrFun (lists j mj).2 v).trans (list_eq ..))
end Graupel.Reshare.ZeroRows
