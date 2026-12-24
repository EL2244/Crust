import Freshet.Dealing.Proof.LazyViews.Held
/-! # The free part of a view's polynomials

The free part `Z(X) Z(Y) φ(X)` vanishes at the corrupt points, is a row in `Y`, and has degree below `T` in `X`, so the
base interpolates it. A row through a shifted value at 0 is the row plus the free part. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {d : Deal G}

theorem shift_left (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) {c : Party G} (hc : c ∈ G.C) (y : G.F) :
    Locks.shift G.x G.C φ (G.x c) y = 0 := by
  have : Locks.Z G.x G.C (G.x c) = 0 := prod_eq_zero hc (sub_self _)
  simp only [Locks.shift, this, zero_mul]
theorem shift_right (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) {c : Party G} (hc : c ∈ G.C) (x : G.F) :
    Locks.shift G.x G.C φ x (G.x c) = 0 := by
  have : Locks.Z G.x G.C (G.x c) = 0 := prod_eq_zero hc (sub_self _)
  simp only [Locks.shift, this, zero_mul, mul_zero]
/-- The free part is `Z(x) φ(x)` times `Z(y)`. -/
theorem shift_eq (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) (x y : G.F) :
    Locks.shift G.x G.C φ x y = (Locks.Z G.x G.C x * ∑ l, φ l 0 * x ^ (l : ℕ)) * Locks.Z G.x G.C y := by
  simp only [Locks.shift, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
  ring
/-- The free part at `x` is a row. -/
theorem exists_shiftRow (hG : G.Valid) (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) (x : G.F) :
    ∃ z : Row G, ∀ y, Locks.evalRow z y = Locks.shift G.x G.C φ x y := by
  refine ⟨ofPoly (Polynomial.C (Locks.Z G.x G.C x * ∑ l, φ l 0 * x ^ (l : ℕ)) * Locks.Zp G.x G.C), fun y => ?_⟩
  rw [evalRow_ofPoly, shift_eq, Polynomial.eval_mul, Polynomial.eval_C, Locks.eval_Zp]
  refine Locks.degree_lt_of_natDegree_le (n := G.f) ((Polynomial.natDegree_C_mul_le _ _).trans ?_) (Nat.lt_succ_self _)
  rw [Locks.natDegree_Zp]; exact hG.card_le
/-- The base interpolates the free part. -/
theorem sum_lag_shift (hG : G.Valid) (hd : d.Ok) (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) (x y : G.F) :
    ∑ b ∈ d.base, Locks.lag G.x d.base b x * Locks.shift G.x G.C φ (G.x b) y = Locks.shift G.x G.C φ x y := by
  let Q : Polynomial G.F := ∑ l : Fin (G.N - 2 * G.f), Polynomial.C (φ l 0) * Polynomial.X ^ (l : ℕ)
  let P : Polynomial G.F := Polynomial.C (Locks.Z G.x G.C y) * (Locks.Zp G.x G.C * Q)
  have ev : ∀ z, P.eval z = Locks.shift G.x G.C φ z y := fun z => by
    simp only [P, Q, shift_eq, Polynomial.eval_mul, Polynomial.eval_C, Locks.eval_Zp, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have h3 := hG.three
  have hQ : Q.natDegree ≤ G.N - 2 * G.f - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]; have := l.isLt; omega)
  have hP : P.natDegree < #d.base := by
    have h1 : P.natDegree ≤ #G.C + Q.natDegree := (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (by rw [Locks.natDegree_Zp]))
    have := hG.card_le
    rw [base_card hd]; omega
  simp only [← ev]
  exact Locks.lag_reproduces G.x (x_inj hG) d.base P hP x
/-- A row through a shifted value at 0. -/
theorem rowThrough_shift (hG : G.Valid) (φ : Fin (G.N - 2 * G.f) → Fin 1 → G.F) (x r0 : G.F) (u : G.C → G.F) (y : G.F) :
    Locks.evalRow (rowThrough (r0 + Locks.shift G.x G.C φ x 0) u) y =
      Locks.evalRow (rowThrough r0 u) y + Locks.shift G.x G.C φ x y := by
  obtain ⟨z, hz⟩ := exists_shiftRow hG φ x
  obtain ⟨h0, hc⟩ := evalRow_rowThrough hG r0 u
  have e := rowThrough_eval hG (rowThrough r0 u + z)
  have e0 : Locks.evalRow (rowThrough r0 u + z) 0 = r0 + Locks.shift G.x G.C φ x 0 := by
    rw [Locks.evalRow_add, h0, hz]
  have ec : (fun c : G.C => Locks.evalRow (rowThrough r0 u + z) (G.x c.1)) = u := funext fun c => by
    rw [Locks.evalRow_add, hc, hz, shift_right φ c.2, add_zero]
  rw [e0, ec] at e
  rw [e, Locks.evalRow_add, hz]
/-- The interpolation of points that lie on a row, at `f + 1` parties or more, is that row. -/
theorem interpolate_row (hG : G.Valid) {E : Finset (Party G)} (hE : G.f + 1 ≤ #E) {y : Party G → G.F} {p : Row G}
    (h : ∀ j ∈ E, y j = Locks.evalRow p (G.x j)) : (fun τ : Fin (G.f + 1) => (Lagrange.interpolate E G.x y).coeff τ) = p := by
  have hx : Set.InjOn G.x E := fun _ _ _ _ e => x_inj hG e
  have e : rowPoly p = Lagrange.interpolate E G.x y :=
    Lagrange.eq_interpolate_of_eval_eq _ hx ((rowPoly_degree p).trans_le (by exact_mod_cast hE))
      fun j hj => by rw [eval_rowPoly, h j hj]
  funext τ
  rw [← e, rowPoly_coeff]
/-- The Lagrange basis polynomial of a base party takes the values of `Locks.lag`. -/
theorem eval_basis (S : Finset (Party G)) (b : Party G) (x : G.F) :
    (Lagrange.basis S G.x b).eval x = Locks.lag G.x S b x := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Locks.lag, Polynomial.eval_prod, div_eq_mul_inv, mul_comm]
/-- The known part that the reduction gives the views game is the polynomial that its rows of the base deal. -/
theorem poly2_dealtCoeffs (hG : G.Valid) (hd : d.Ok) (st : LState G) (κ : Fin G.U) (v : Fin G.V) (k : Fin 4) (x y : G.F) :
    Views.poly2 (St := G.views) (dealtCoeffs st κ d v k) x y = Locks.dealt G.x d.base (baseRow st κ d v k) x y := by
  have hx : Set.InjOn G.x d.base := fun _ _ _ _ e => x_inj hG e
  have h3 := hG.three
  have ev : ∀ b ∈ d.base, Locks.lag G.x d.base b x =
      ∑ l : Fin (G.N - G.f), (Lagrange.basis d.base G.x b).coeff l * x ^ (l : ℕ) := fun b hb => by
    have hn : (Lagrange.basis d.base G.x b).natDegree < G.N - G.f := by
      rw [Lagrange.natDegree_basis hx hb, base_card hd]; omega
    rw [← eval_basis, Polynomial.eval_eq_sum_range' hn,
      Fin.sum_univ_eq_sum_range (fun l => (Lagrange.basis d.base G.x b).coeff l * x ^ l)]
  show ∑ l : Fin (G.N - G.f), ∑ τ : Fin (G.f + 1), dealtCoeffs st κ d v k l τ * x ^ (l : ℕ) * y ^ (τ : ℕ) = _
  calc ∑ l : Fin (G.N - G.f), ∑ τ : Fin (G.f + 1), dealtCoeffs st κ d v k l τ * x ^ (l : ℕ) * y ^ (τ : ℕ)
      = ∑ l : Fin (G.N - G.f), ∑ b ∈ d.base, ∑ τ : Fin (G.f + 1),
          (Lagrange.basis d.base G.x b).coeff l * x ^ (l : ℕ) * (baseRow st κ d v k b τ * y ^ (τ : ℕ)) := by
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        simp only [dealtCoeffs, sum_mul]
        exact sum_congr rfl fun b _ => by ring
    _ = ∑ b ∈ d.base, Locks.lag G.x d.base b x * Locks.evalRow (baseRow st κ d v k b) y := by
        rw [sum_comm]
        refine sum_congr rfl fun b hb => ?_
        rw [ev b hb, sum_mul]
        exact sum_congr rfl fun l _ => by rw [Locks.evalRow, mul_sum]
end Freshet.Dealing.LazyViews
