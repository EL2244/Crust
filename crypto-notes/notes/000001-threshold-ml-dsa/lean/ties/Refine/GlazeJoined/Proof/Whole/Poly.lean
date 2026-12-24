import Refine.GlazeJoined.Proof.Whole.Read
import Mathlib.LinearAlgebra.Vandermonde
/-! # Facts on polynomials for the argument -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Polynomial (C X)
open scoped Polynomial

theorem unit_eval {n c : ℕ} (hc : c < n) (x : F) : (unit n c).eval x = lagrange n c x := by
  simp only [unit, through, Lagrange.interpolate_apply, unit_getD, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [sum_eq_single c (fun b _ e => by rw [if_neg e, zero_mul]) (fun m => absurd (mem_range.2 hc) m), if_pos rfl, one_mul, Lagrange.basis,
    Polynomial.eval_prod, lagrange]
  refine prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]
theorem through_eval {n : ℕ} (hn : n ≤ 4096) (v : List F) (m : ℕ) (hv : v.length ≤ m) (hm : m ≤ n) (x : F) :
    (through n v).eval x = ∑ i ∈ range m, v.getD i 0 * lagrange n i x := by
  rw [through_sum hn v m hv, Polynomial.eval_finset_sum]
  exact sum_congr rfl fun i hi => by rw [Polynomial.eval_mul, Polynomial.eval_C, unit_eval (by have := mem_range.1 hi; omega)]
theorem spread_eval (g : Law) (rows pairs) (L R : ℕ → F[X]) (x : F) :
    (g.spread rows pairs L R).eval x = g.spread rows pairs (fun c => (L c).eval x) fun r => (R r).eval x := by
  simp only [Law.spread, Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_listSum,
    List.map_map, Function.comp_def]
theorem spread_congr (g : Law) (rows pairs) (hp : ∀ r ∈ pairs, r.1 < rows ∧ r.2 < rows) {L L' R R' : ℕ → F} (hL : ∀ c < 17, L c = L' c)
    (hR : ∀ r < rows, R r = R' r) : g.spread rows pairs L R = g.spread rows pairs L' R' := by
  unfold Law.spread
  refine congrArg₂ (· + ·) (sum_congr rfl fun p m => ?_) (congrArg List.sum (List.map_congr_left fun r m => sum_congr rfl fun c mc => ?_))
  · rw [hL _ (Nat.mod_lt _ (by norm_num)), hR _ (by have := mem_range.1 m; omega)]
  · rw [hL _ (mem_range.1 mc), hR _ (hp r m).1, hR _ (hp r m).2]

/-- The value of a law on the entries W. -/
def value (rows : ℕ) (pairs : List (ℕ × ℕ)) (W : ℕ → F) : Law →ₗ[F] F where
  toFun g := ∑ p ∈ range (17 * rows), g.1 p * W p +
    (pairs.map fun r => ∑ c ∈ range 17, g.2.1 (17 * r.1 + c, 17 * r.2 + c) * (W (17 * r.1 + c) * W (17 * r.2 + c))).sum + g.2.2
  map_add' g h := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib, List.sum_map_add]; ring
  map_smul' a g := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum, ← List.sum_map_mul_left, mul_assoc]
theorem value_mixed {rows pairs W} (laws : List Law) (h : ∀ g ∈ laws, value rows pairs W g = 0) (γ : List F) : value rows pairs W (mixed laws γ) = 0 := by
  induction laws generalizing γ with
  | nil => simp [mixed]
  | cons a l ih =>
    cases γ with
    | nil => simp [mixed]
    | cons c γ =>
      have := ih (fun g m => h g (by simp [m])) γ
      rw [mixed, List.zipWith_cons_cons, List.sum_cons, map_add, map_smul, h a (by simp), ← mixed, this, smul_zero, add_zero]
theorem list_sum_comm {α : Type} (l : List α) (n : ℕ) (f : ℕ → α → F) :
    ∑ h ∈ range n, (l.map (f h)).sum = (l.map fun a => ∑ h ∈ range n, f h a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
/-- Over the numbers 1 to 17, the spread of a law adds up to its value less its constant. -/
theorem spread_sum (g : Law) (rows pairs) (hp : ∀ r ∈ pairs, r.1 < rows ∧ r.2 < rows) (R : ℕ → F[X]) (W : ℕ → F)
    (hR : ∀ r < rows, ∀ c < 17, (R r).eval ((c + 1 : ℕ) : F) = W (17 * r + c)) :
    ∑ h ∈ range 17, (g.spread rows pairs (unit 17) R).eval ((h + 1 : ℕ) : F) = value rows pairs W g - g.2.2 := by
  have u (c h : ℕ) (hh : h < 17) : (unit 17 c).eval ((h + 1 : ℕ) : F) = if h = c then 1 else 0 := by rw [eval_through (by norm_num) _ hh, unit_getD]
  have pick (c : ℕ) (hc : c < 17) (f : ℕ → F) : ∑ h ∈ range 17, (unit 17 c).eval ((h + 1 : ℕ) : F) * f h = f c := by
    rw [sum_congr rfl fun h m => by rw [u c h (mem_range.1 m), ite_mul, one_mul, zero_mul], sum_ite_eq', if_pos (mem_range.2 hc)]
  simp only [spread_eval]
  simp only [Law.spread, sum_add_distrib, smul_eq_mul, value, LinearMap.coe_mk, AddHom.coe_mk, add_sub_cancel_right]
  rw [sum_comm, list_sum_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun p m => ?_) (congrArg List.sum (List.map_congr_left fun r m => ?_))
  · have := mem_range.1 m
    rw [← mul_sum, pick _ (Nat.mod_lt _ (by norm_num)) fun h => (R (p / 17)).eval ((h + 1 : ℕ) : F), hR _ (by omega) _ (Nat.mod_lt _ (by norm_num)),
      Nat.div_add_mod]
  · rw [sum_comm]
    refine sum_congr rfl fun c mc => ?_
    have mc := mem_range.1 mc
    simp only [mul_assoc]
    rw [← mul_sum, pick c mc fun h => (R r.1).eval ((h + 1 : ℕ) : F) * (R r.2).eval ((h + 1 : ℕ) : F), hR _ (hp r m).1 c mc, hR _ (hp r m).2 c mc]
theorem seventeen : (17 : F) ≠ 0 := by decide +kernel
/-- The verifier's value of a polynomial whose constant was not sent. -/
theorem whole_eq (Q : F[X]) (D : ℕ) (hQ : Q.natDegree ≤ D) (t : F) (ht : ∑ h ∈ range 17, Q.eval ((h + 1 : ℕ) : F) = t) (x : F) :
    whole (coeffs (D + 1) Q).tail t x = Q.eval x := by
  have e (y : F) : eval (coeffs (D + 1) Q).tail y * y = Q.eval y - Q.coeff 0 := by
    rw [coeffs, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map, eval_range, ← eval_sum (Nat.lt_succ_of_le hQ), sum_range_succ', sum_mul]
    simp only [Function.comp, pow_zero, mul_one, add_sub_cancel_right, Nat.succ_eq_add_one, pow_succ, mul_assoc]
  rw [whole]
  simp only [e, sum_sub_distrib, ht, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ seventeen, sub_add_cancel]
/-- The powers 17, 18, … of distinct points that are not zero can be solved. -/
theorem powers_solve {n : ℕ} (e : List F) (hl : e.length = n) (hn : e.Nodup) (h0 : ∀ x ∈ e, x ≠ 0) (u : Fin n → F) :
    let A : Matrix (Fin n) (Fin n) F := fun i j => e.getD i 0 ^ (17 + j.val); A⁻¹.mulVec (A.mulVec u) = u := by
  intro A
  have get (i : Fin n) : e.getD i 0 = e[i.val]'(hl ▸ i.isLt) := List.getD_eq_getElem _ _ _
  have : A = Matrix.diagonal (fun i : Fin n => e.getD i 0 ^ 17) * Matrix.vandermonde fun i : Fin n => e.getD i 0 := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_add]
  have d : IsUnit A.det := by
    rw [this, Matrix.det_mul, Matrix.det_diagonal]
    refine (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (get i ▸ h0 _ (List.getElem_mem _))) ?_).isUnit
    exact Matrix.det_vandermonde_ne_zero_iff.2 fun i j q => Fin.ext ((List.Nodup.getElem_inj_iff hn).1 (by simpa only [get] using q))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ d, Matrix.one_mulVec]

end Refine.GlazeJoined.Whole
