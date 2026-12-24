import Model.Lighter.TeChk
import Model.Lighter.TeThCert
import Model.Lighter.TeShift
import Model.Smooth.Widths0
import Model.Smooth.DeliverConvert
/-! The checker bounds the sums. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
theorem num_den (y : Rat) : (y.num : Rat) / (y.den : Rat) = y := by
  have := Rat.mkRat_eq_div y.num y.den
  rw [Rat.mkRat_self] at this; exact this.symm
theorem cast_q (y : Rat) : ofRat y = ((y.num : Int) : ℝ) / ((y.den : Nat) : ℝ) := by
  have e : y = (y.num : Rat) / (y.den : Rat) := (num_den y).symm
  conv => lhs; rw [e, Real.ofRat_div]
  rfl
theorem num_le {y : Rat} (h : In y) : y.num.natAbs ≤ y.den * 16000 := by
  obtain ⟨a, b⟩ := h
  have d : (0 : Rat) < (y.den : Rat) := Rat.natCast_pos.2 y.den_pos
  have e : (y.num : Rat) = y * (y.den : Rat) := by
    have := num_den y
    have d' : (y.den : Rat) ≠ 0 := by grind
    grind
  have a' := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt d)
  have b' := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt d)
  rw [← e] at a' b'
  have a2 : ((-16000 * (y.den : Int) : Int) : Rat) ≤ (y.num : Rat) := by rw [Rat.intCast_mul]; exact a'
  have b2 : (y.num : Rat) ≤ ((16000 * (y.den : Int) : Int) : Rat) := by rw [Rat.intCast_mul]; exact b'
  have := Rat.intCast_le_intCast.1 a2
  have := Rat.intCast_le_intCast.1 b2
  omega
theorem abs_cast (y : Rat) : (0 ≤ y → ofRat y = ((y.num.natAbs : Nat) : ℝ) / ((y.den : Nat) : ℝ)) ∧
    (y ≤ 0 → ofRat y = -(((y.num.natAbs : Nat) : ℝ) / ((y.den : Nat) : ℝ))) := by
  rw [cast_q]
  constructor
  · intro h
    have : y.num = (y.num.natAbs : Int) := by have := Rat.num_nonneg.2 h; omega
    conv => lhs; rw [this, Ring.intCast_natCast]
  · intro h
    have : y.num = -(y.num.natAbs : Int) := by
      have := Rat.num_nonneg (q := -y) |>.2 (by grind)
      rw [show (-y).num = -y.num from rfl] at this
      omega
    conv => lhs; rw [this, Ring.intCast_neg, Ring.intCast_natCast]
    grind
theorem eN_spec (s k : Nat) (hk : 14 ≤ k) {y : Rat} (h : In y) : ((2 ^ s : Nat) : ℝ) * exp (ofRat y) ≤ (eN s k y : ℝ) := by
  have n := num_le h
  have p : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have q := Nat.mul_le_mul_left y.den p
  have dp := y.den_pos
  unfold eN
  split
  · next hy =>
    rw [(abs_cast y).1 hy]
    exact (Sm.enc_pos Sm.isExp (Nat.two_pow_pos s) dp (by omega)).2
  · next hy =>
    rw [(abs_cast y).2 (by grind)]
    exact (Sm.enc_neg Sm.isExp (Nat.two_pow_pos s) dp (by omega)).2
theorem eP_spec {y : Rat} (h : In y) : exp (ofRat y) ≤ ofRat (eP y) := by
  have e := eN_spec 500 100 (by decide) h
  have p := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 500)
  unfold eP
  rw [Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]
  exact Sm.W.le_div p (by grind)
theorem eL_spec {y : Rat} (h0 : 0 ≤ y) (h : In y) : ofRat (eL y) ≤ exp (-ofRat y) := by
  have n := num_le h
  have p : 16000 ≤ 2 ^ 100 := by decide
  have e := (Sm.enc_neg Sm.isExp (k := 100) (a := y.num.natAbs) (Nat.two_pow_pos 500) y.den_pos (Nat.le_trans n (Nat.mul_le_mul_left y.den p))).1
  have p := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 500)
  unfold eL
  rw [Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast, (abs_cast y).1 h0]
  exact Sm.W.div_le p (by grind)
theorem quad_cast (σ : Rat) (x i : Nat) (u w z : Rat) : ofRat (quadQ σ x i u w z) = quad (ofRat σ) x i (ofRat u) (ofRat w) (ofRat z) := by
  unfold quadQ quad
  simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div, Real.ofRat_sub]
  rfl
theorem rmul {a b A B : Rat} (a0 : -A ≤ a) (a1 : a ≤ A) (b0 : -B ≤ b) (b1 : b ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B :=
  ⟨by have := Rat.mul_le_of_abs (x := -a) (y := b) (a := A) (b := B) (by grind) (by grind) b0 b1; grind, Rat.mul_le_of_abs a0 a1 b0 b1⟩
theorem quad_in {σ u w z : Rat} {x i : Nat} (hx : x ≤ 500) (hi : i ≤ x) (hσ : 0 ≤ σ ∧ σ ≤ 3) (hu : 0 ≤ u ∧ u ≤ 1 / 100) (hw : 0 ≤ w ∧ w ≤ 1 / 100)
    (hz : 0 ≤ z ∧ z ≤ 1 / 50) : In (quadQ σ x i u w z) := by
  have a : (0 : Rat) ≤ (i : Rat) ∧ (i : Rat) ≤ 500 := ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast (b := 500) |>.2 (by omega)⟩
  have b : (0 : Rat) ≤ ((x - i : Nat) : Rat) ∧ ((x - i : Nat) : Rat) ≤ 500 := ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast (b := 500) |>.2 (by omega)⟩
  unfold quadQ In
  generalize (i : Rat) = p at *
  generalize ((x - i : Nat) : Rat) = q at *
  have h1 := rmul (a := p) (b := p) (A := 500) (B := 500) (by grind) a.2 (by grind) a.2
  have h2 := rmul (a := q) (b := q) (A := 500) (B := 500) (by grind) b.2 (by grind) b.2
  have h3 := rmul (a := p) (b := q) (A := 500) (B := 500) (by grind) a.2 (by grind) b.2
  have g1 := rmul (b := u) (B := 1 / 100) h1.1 h1.2 (by grind) hu.2
  have g2 := rmul (b := w) (B := 1 / 100) h2.1 h2.2 (by grind) hw.2
  have g3 := rmul (b := z - u - w) (B := 1 / 50) h3.1 h3.2 (by grind) (by grind)
  have g4 := rmul (a := p) (A := 500) (b := u) (B := 1 / 100) (by grind) a.2 (by grind) hu.2
  have g5 := rmul (a := q) (A := 500) (b := w) (B := 1 / 100) (by grind) b.2 (by grind) hw.2
  generalize p * p * u = r1 at *
  generalize q * q * w = r2 at *
  generalize p * q * (z - u - w) = r3 at *
  have g6 := rmul (a := σ) (A := 3) (b := r1 + r2 + r3) (B := 10000) (by grind) hσ.2 (by grind) (by grind)
  grind
theorem wsum_eq (f : Nat → Nat) (l : List Nat) : ∀ i, ((wsum f l i : Nat) : ℝ) = sumTo l.length fun j => Num.at' l j * (f (i + j) : ℝ) := by
  induction l with
  | nil => intro i; exact Noise.cast_zero.trans (sumTo_zero _).symm
  | cons a l ih =>
    intro i
    show ((a * f i + wsum f l (i + 1) : Nat) : ℝ) = _
    rw [Noise.cast_add, Noise.cast_mul, ih, List.length_cons, sumTo_succ']
    refine congr (congrArg _ rfl) (sumTo_congr fun j _ => ?_)
    rw [show i + 1 + j = i + (j + 1) by omega]; rfl
noncomputable def cB (θ : Nat → Rat) (x i : Nat) : ℝ := (choose x i : ℝ) * ofRat (θ i) * ofRat (θ (x - i))
theorem th_cast (l : List Nat) (i : Nat) : ofRat (thOf l i) = Num.at' l i / 2 ^ 40 := by
  unfold thOf; rw [Real.ofRat_div, Real.ofRat_pow]; rfl
theorem cB_nonneg (l : List Nat) (x i : Nat) : 0 ≤ cB (thOf l) x i := by
  have n : ∀ j, (0 : ℝ) ≤ ofRat (thOf l j) := fun j => by rw [th_cast]; exact Sm.W.div_nonneg (Num.at_nonneg l j) (by grind)
  exact mul_nonneg' (mul_nonneg' (Noise.cast_nonneg _) (n _)) (n _)
theorem wts_at (l : List Nat) {x i : Nat} (hi : i ≤ x) : Num.at' (wts l x) i = cB (thOf l) x i * 2 ^ 80 := by
  have c : fact x / (fact i * fact (x - i)) = choose x i := by
    rw [← WordsAux.choose_fact hi, Nat.mul_assoc]
    exact Nat.mul_div_cancel _ (Nat.mul_pos (fact_pos _) (fact_pos _))
  have e : (wts l x).getD i 0 = choose x i * l.getD i 0 * l.getD (x - i) 0 := by
    unfold wts
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some, c]
  unfold cB
  rw [th_cast, th_cast]
  unfold Num.at'
  rw [e, Noise.cast_mul, Noise.cast_mul]
  grind
theorem vsum_le (l : List Nat) {σ u w z : Rat} {x M : Nat} (hx : x ≤ 500) (hσ : 0 ≤ σ ∧ σ ≤ 3) (hu : 0 ≤ u ∧ u ≤ 1 / 100) (hw : 0 ≤ w ∧ w ≤ 1 / 100)
    (hz : 0 ≤ z ∧ z ≤ 1 / 50) (h : Nat.ble (vsum (Num.normL (wts l x)) σ x u w z) M = true) :
    sumTo (x + 1) (fun i => cB (thOf l) x i * exp (quad (ofRat σ) x i (ofRat u) (ofRat w) (ofRat z))) ≤ ofRat (M / (2 ^ 160 : Nat)) := by
  have a := Num.of_ble h
  rw [Num.normL_eq, vsum, wsum_eq, show (wts l x).length = x + 1 by simp [wts]] at a
  rw [Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]
  refine Sm.W.le_div (Noise.cast_pos (Nat.two_pow_pos 160)) (Std.le_trans ?_ a)
  rw [← sumTo_mul_right]
  refine sumTo_le fun i hi => ?_
  have e := eN_spec 80 32 (by decide) (quad_in hx (i := i) (by omega) hσ hu hw hz)
  rw [quad_cast] at e
  rw [wts_at l (by omega), Nat.zero_add]
  have m := mul_le_left (mul_nonneg' (cB_nonneg l x i) (show (0 : ℝ) ≤ 2 ^ 80 by grind)) e
  rw [Sm.W.cast_pow] at m
  rw [Sm.W.cast_pow]
  have t : ((2 : Nat) : ℝ) = 2 := Noise.cast_lit 2
  rw [t] at m ⊢
  grind
theorem V_le {l : List Nat} {σ B D Z : Rat} {x M : Nat} (h : VOk l x σ B D Z M = true) (hx : x ≤ 500) (hσ : 0 ≤ σ ∧ σ ≤ 3)
    (hD : 0 ≤ D ∧ D ≤ B) (hB : B ≤ 1 / 100) (hZ : 0 ≤ Z ∧ Z ≤ 1 / 50) {u w z : ℝ} (hu : 0 ≤ u ∧ u ≤ ofRat B) (hw : 0 ≤ w ∧ w ≤ ofRat B)
    (hd : u - w ≤ ofRat D ∧ w - u ≤ ofRat D) (hz : z ≤ ofRat Z) :
    sumTo (x + 1) (fun i => cB (thOf l) x i * exp (quad (ofRat σ) x i u w z)) ≤ ofRat (M / (2 ^ 160 : Nat)) := by
  simp only [VOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have z0 : (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1 / 100 := by decide +kernel
  have d : 0 ≤ D ∧ D ≤ 1 / 100 := by grind
  have b : 0 ≤ B ∧ B ≤ 1 / 100 := by grind
  have bd : 0 ≤ B - D ∧ B - D ≤ 1 / 100 := by grind
  refine vertex x _ (cB_nonneg l x) (ofRat_nonneg hσ.1) ⟨ofRat_nonneg hD.1, Real.ofRat_le.2 hD.2⟩ hu hw hd hz fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [← Real.ofRat_sub] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact vsum_le l hx hσ z0 z0 hZ h1
  · exact vsum_le l hx hσ d z0 hZ h2
  · exact vsum_le l hx hσ z0 d hZ h3
  · exact vsum_le l hx hσ b bd hZ h4
  · exact vsum_le l hx hσ bd b hZ h5
  · exact vsum_le l hx hσ b b hZ h6
theorem cosh_of {U m : Rat} (h : In (U - m * U) ∧ In (-U - m * U) ∧ eP (U - m * U) + eP (-U - m * U) ≤ 2) : cosh (ofRat U) ≤ exp (ofRat (m * U)) := by
  have a := eP_spec h.1
  have b := eP_spec h.2.1
  have c := Real.ofRat_le.2 h.2.2
  rw [Real.ofRat_add, show ofRat 2 = 2 from rfl] at c
  rw [Real.ofRat_sub] at a b
  rw [Real.ofRat_neg] at b
  have e1 := exp_add (ofRat U - ofRat (m * U)) (ofRat (m * U))
  have e2 := exp_add (-ofRat U - ofRat (m * U)) (ofRat (m * U))
  rw [show ofRat U - ofRat (m * U) + ofRat (m * U) = ofRat U by grind] at e1
  rw [show -ofRat U - ofRat (m * U) + ofRat (m * U) = -ofRat U by grind] at e2
  have p := exp_pos (ofRat (m * U))
  have := mul_le_right (c := exp (ofRat (m * U))) (by grind) (show exp (ofRat U - ofRat (m * U)) + exp (-ofRat U - ofRat (m * U)) ≤ 2 by grind)
  unfold cosh; grind
end Lighter.Te
