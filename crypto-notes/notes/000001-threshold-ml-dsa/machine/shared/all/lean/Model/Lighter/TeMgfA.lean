import Model.Lighter.TeDef
import Model.Lighter.PoMom
import Model.Lighter.TeMgfC
import Model.Lighter.Part
import Model.Smooth.Widths0
/-! The moment generating function of an entry, term by term. -/
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {p : Part} {L γ : Rat}
theorem dfact_fact (j : Nat) : dfact j * (2 ^ j * fact j) = fact (2 * j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, fact_succ (2 * j + 1), fact_succ (2 * j), ← ih, fact_succ j, Nat.pow_succ]
    show (2 * j + 1) * dfact j * _ = _
    grind
theorem tail_mom {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) (h : z ^ 40 ≤ v ^ 40 * (dfact 40 : ℝ)) (h2 : z ≤ 81 * v) (i : Nat) :
    z ^ (40 + i) ≤ v ^ (40 + i) * (dfact (40 + i) : ℝ) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, MuAux.cast_dfact, Noise.cast_add, Noise.cast_lit 40]
    have a := mul_nonneg' (Noise.cast_nonneg (K := ℝ) i) hv
    have b := Noise.mul_le_mul4 (pow_nonneg' hz (40 + i)) ih hz (show z ≤ (2 * (40 + (i : ℝ)) + 1) * v by grind)
    grind
theorem mom_le (h : p.Ok L) {H : Nat} (hH : 41 ≤ H) (hc : mgfL p L γ (Po.mom p H)) (j : Nat) :
    p.En (fun e => (e : ℝ) ^ (2 * j)) ≤ ((1 + ofRat γ) * ofRat (p.G * L / p.n)) ^ j * (dfact j : ℝ) := by
  obtain ⟨g, a, b, c⟩ := hc
  by_cases hj : j < 41
  · have e := Po.mom_spec h (Nat.lt_of_lt_of_le hj hH)
    have f := Real.ofRat_le.2 (a j hj)
    rw [Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_mul, Real.ofRat_add, Real.ofRat_natCast, Real.ofRat_natCast, Noise.cast_mul, Sm.W.cast_pow,
      Noise.cast_lit 2, show ofRat 1 = 1 from rfl] at f
    have q := Noise.pow_pos' (show (0 : ℝ) < 2 by grind) p.signs
    unfold Num.at' at e
    rw [← e] at f
    clear a b c e
    generalize ((1 + ofRat γ) * ofRat (p.G * L / p.n)) ^ j = X at *
    have f' : (p.En fun e => (e : ℝ) ^ (2 * j)) * 2 ^ p.signs ≤ X * ((dfact j : ℝ) * 2 ^ p.signs) := f
    clear f
    generalize (2 : ℝ) ^ p.signs = t at *
    exact Noise.le_of_mul_le q (by grind)
  · obtain ⟨i, rfl⟩ : ∃ i, j = 40 + i := ⟨j - 40, by omega⟩
    have b' := Real.ofRat_le.2 b
    have c' := Real.ofRat_le.2 c
    rw [Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_natCast, Real.ofRat_natCast, Sm.W.cast_pow, show 80 = 2 * 40 from rfl, Noise.pow_mul'] at b'
    rw [Real.ofRat_mul, Real.ofRat_natCast, Sm.W.cast_pow, show ofRat 81 = 81 from rfl] at c'
    have z0 : (0 : ℝ) ≤ (p.zb : ℝ) ^ 2 := pow_nonneg' (Noise.cast_nonneg _) 2
    have v0 : 0 ≤ ofRat (p.G * L / p.n) := by grind
    have t := tail_mom z0 v0 b' c' i
    have m := Part.En_mono h (F := fun e => (e : ℝ) ^ (2 * (40 + i))) (G := fun _ => ((p.zb : ℝ) ^ 2) ^ (40 + i)) fun e he => by
      rw [Noise.pow_mul']
      refine pow_le_pow_left' (by have := sq_nn (e : ℝ); grind) ?_ _
      have := HidAux.cast_bound he
      have := mul_le_of_abs this.1 this.2 this.1 this.2
      grind
    rw [(Part.mean_En p).const] at m
    have u := mul_le_right (Noise.cast_nonneg (K := ℝ) (dfact (40 + i))) (pow_le_pow_left' v0
      (show ofRat (p.G * L / p.n) ≤ (1 + ofRat γ) * ofRat (p.G * L / p.n) by have := mul_nonneg' (ofRat_nonneg g) v0; grind) (40 + i))
    grind
theorem mgf_of (h : p.Ok L) {H : Nat} {m : List Nat} (hH : 41 ≤ H) (hm : Po.mom p H = m) (hc : mgfL p L γ m) : p.Mgf L γ := by
  subst hm
  intro τ
  have M := Part.mean_En p
  have s := Part.sv_range h
  have n := Part.n_range h
  have n0 : (0 : ℝ) < (p.n : ℝ) := Noise.cast_pos (by omega)
  have r := sqrt_spec (Std.le_of_lt n0)
  obtain ⟨k, hk⟩ : ∃ k, k = τ * (sqrt (p.n : ℝ) / p.sv L) := ⟨_, rfl⟩
  have kv : k * k * ofRat (p.G * L / p.n) = p.r2 * (τ * τ) := by
    have e := Part.sv_sq h
    rw [Real.ofRat_div, Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast, ← e, hk]
    have : p.sv L ≠ 0 := by grind
    have : (p.n : ℝ) ≠ 0 := by grind
    generalize sqrt (p.n : ℝ) = w at *
    grind
  have u0 : 0 ≤ (1 + ofRat γ) * p.r2 * (τ * τ) / 2 := by
    have := mul_nonneg' (mul_nonneg' (show 0 ≤ 1 + ofRat γ by have := ofRat_nonneg hc.1; grind) (show 0 ≤ p.r2 by have := (Part.r2_range h).1; grind)) (sq_nn τ)
    grind
  have l := M.lim (fun m e => S (k * (e : ℝ)) m) _ fun e => exp_isLim (k * (e : ℝ))
  rw [show (fun e : Int => exp (τ * p.xi L e)) = fun e : Int => exp (k * (e : ℝ)) from funext fun e => by
    unfold Part.xi; rw [hk]; congr 1; simp only [Field.div_eq_mul_inv]; grind]
  refine l.le 0 fun m _ => Std.le_trans ?_ (S_le_exp u0 ((m + 1) / 2))
  unfold S
  rw [M.sumTo m fun j e => term (k * (e : ℝ)) j, ← sum_even]
  refine sumTo_le fun j _ => ?_
  split
  · next hj =>
    obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    rw [show 2 * i / 2 = i by omega, show (fun e : Int => term (k * (e : ℝ)) (2 * i)) = fun e : Int => (k ^ (2 * i) / (fact (2 * i) : ℝ)) * (e : ℝ) ^ (2 * i) from
      funext fun e => by unfold term; rw [CommSemiring.mul_pow]; simp only [Field.div_eq_mul_inv]; grind, M.smul]
    have f := Noise.cast_pos (K := ℝ) (fact_pos (2 * i))
    refine Std.le_trans (mul_le_left (Sm.W.div_nonneg (even_pow_nonneg k i) f) (mom_le h hH hc i)) (Std.le_of_eq ?_)
    have d := congrArg (fun x : Nat => (x : ℝ)) (dfact_fact i)
    simp only [Noise.cast_mul, Sm.W.cast_pow, Noise.cast_lit 2] at d
    have w : k ^ (2 * i) * ((1 + ofRat γ) * ofRat (p.G * L / p.n)) ^ i = ((1 + ofRat γ) * p.r2 * (τ * τ) / 2) ^ i * 2 ^ i := by
      rw [Noise.pow_mul', ← CommSemiring.mul_pow, ← CommSemiring.mul_pow]; congr 1; grind
    have f2 := Noise.cast_pos (K := ℝ) (fact_pos i)
    unfold term
    have : (fact (2 * i) : ℝ) ≠ 0 := by grind
    have : (fact i : ℝ) ≠ 0 := by grind
    generalize k ^ (2 * i) = a at *
    generalize ((1 + ofRat γ) * ofRat (p.G * L / p.n)) ^ i = b at *
    generalize ((1 + ofRat γ) * p.r2 * (τ * τ) / 2) ^ i = c at *
    generalize (2 : ℝ) ^ i = t at *
    grind
  · next hj =>
    have e := Part.En_neg h fun e : Int => term (k * (e : ℝ)) j
    rw [show (fun e : Int => term (k * ((-e : Int) : ℝ)) j) = fun e : Int => (-1) * term (k * (e : ℝ)) j from funext fun e => by
      rw [Ring.intCast_neg, show k * -(e : ℝ) = -(k * (e : ℝ)) by grind, term_neg_par, if_neg hj]; grind, M.smul] at e
    grind
end Lighter.Te
