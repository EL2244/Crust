import Refine.Glaze.Proof.Tables.Barrier
import Refine.Glaze.Proof.Tables.Poly
import Refine.GlazeNamed.Proof.Tables.Series
/-! # A series of high degree follows a tail -/
noncomputable section
namespace Refine.Glaze.Tb
open Real Set

/-! ## Evaluation in order -/
def nowN {α : Type} (x : ℕ) (f : ℕ → α) : α := x.casesOn (f 0) fun n => f (n + 1)
def nowZ {α : Type} (x : ℤ) (f : ℤ → α) : α := x.casesOn (fun n => nowN n fun n => f (.ofNat n)) fun n => nowN n fun n => f (.negSucc n)
def each {α : Type} (l : List ℤ) : (List ℤ → α) → α := l.rec (fun k => k []) fun x _ r k => nowZ x fun x => r fun l => k (x :: l)
def force {α : Type} (l : List ℤ) (k : List ℤ → α) : α := (each l id).casesOn (k []) fun x t => k (x :: t)
theorem nowZ_eq {α : Type} (x : ℤ) (f : ℤ → α) : nowZ x f = f x := by rcases x with (_ | _) | (_ | _) <;> rfl
theorem each_eq {α : Type} (l : List ℤ) (k : List ℤ → α) : each l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => exact (nowZ_eq x fun x => each l fun l => k (x :: l)).trans (ih _)
theorem force_eq {α : Type} (l : List ℤ) (k : List ℤ → α) : force l k = k l := by
  rw [force, each_eq]; cases l <;> rfl
def cosines {α : Type} (a : List ℤ) : (List ℤ → α) → α := a.rec (fun k => k []) fun x _ r k => r fun h => force (turn x h) k
theorem cosines_eq {α : Type} (a : List ℤ) (k : List ℤ → α) : cosines a k = k (cs a) := by
  induction a generalizing k with
  | nil => rfl
  | cons x a ih => exact (ih _).trans (force_eq _ _)
def times {α : Type} (a b : List ℤ) : (List ℤ → α) → α := a.rec (fun k => k []) fun x _ r k => r fun h => force (add (scale x b) (0 :: h)) k
theorem times_eq {α : Type} (a b : List ℤ) (k : List ℤ → α) : times a b k = k (mul a b) := by
  induction a generalizing k with
  | nil => rfl
  | cons x a ih => exact (ih _).trans (force_eq _ _)
def pairs {α : Type} (c : List ℤ) : (List ℤ → List ℤ → α) → α := c.rec (fun k => k [] []) fun x _ r k => r fun u v =>
  force (add [x] (add (0 :: u) (scale (-1) v))) fun y => k y u
theorem pairs_eq {α : Type} (c : List ℤ) (k : List ℤ → List ℤ → α) : pairs c k = k (pair c).1 (pair c).2 := by
  induction c generalizing k with
  | nil => rfl
  | cons x c ih => exact (ih _).trans (force_eq _ _)
def monos {α : Type} (c : List ℤ) (k : List ℤ → α) : α := pairs c.tail fun u v => force (add [2 * c.headD 0] (add (0 :: u) (scale (-2) v))) k
theorem monos_eq {α : Type} (c : List ℤ) (k : List ℤ → α) : monos c k = k (mono c) := (pairs_eq _ _).trans (force_eq _ _)
def ders {α : Type} (a : List ℤ) : (List ℤ → α) → α := a.rec (fun k => k []) fun _ t r k => r fun h => force (add t (0 :: h)) k
theorem ders_eq {α : Type} (a : List ℤ) (k : List ℤ → α) : ders a k = k (der a) := by
  induction a generalizing k with
  | nil => rfl
  | cons x a ih => exact (ih _).trans (force_eq _ _)

/-- ln 2 with 108 bits. -/
def lnq : ℤ := 224939120507729810846275465740351
theorem lnq_near : |(lnq : ℝ) / 2 ^ 108 - log 2| ≤ 1 / 2 ^ 107 := by
  have l := abs_le.1 (log_near (u := 1 / 2) (by norm_num) le_rfl)
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv] at l
  generalize log 2 = y at *
  norm_num [Finset.sum_range_succ, lnq, abs_le] at l ⊢
  constructor <;> linarith [l.1, l.2]

def low (h : List ℤ) : ℤ := h.headD 0 - size h.tail
def high (h : List ℤ) : ℤ := h.headD 0 + size h.tail
/-- The test of piece i, for the density x^n exp(-x^2 / 2) with n = 256 if radial and else 0, and the sign σ of the slope. -/
def piece (radial : Bool) (σ : ℤ) (i : ℕ) (r : List ℤ) : Bool :=
  monos r fun a => ders a fun a' => force (scale σ a') fun d => ders d fun dd => force (if radial then a else [1]) fun u =>
  times d d fun d2 => times a d2 fun ad2 => force (add (scale (-σ) ad2) (add (scale (2 ^ 151 * 2 ^ 151) dd)
    (scale (2 ^ i * lnq * (2 ^ 41 * 2 ^ 151)) d))) fun e => times u e fun ue =>
  force (add (scale (if radial then σ * 2 ^ 8 * (2 ^ 151 * 2 ^ 151) else 0) d2) ue) fun R =>
  cosines R fun hR => cosines a fun ha => cosines d fun hd => cosines u fun hu =>
    decide (0 < low hu ∧ 2 ^ 147 ≤ low hd ∧ high hd ≤ 2 ^ i * 2 ^ 150 ∧ size ha ≤ 2 ^ 156 ∧ (radial → 2 ^ 151 ≤ low ha) ∧
      size hR * 2 ^ 101 ≤ 2 ^ 151 * 2 ^ 151 * low hu * low hd)
/-- Pieces meet, and the slope doubles. -/
def meets (σ : ℤ) (r r' : List ℤ) : Bool := monos r fun a => monos r' fun b => ders a fun a' => ders b fun b' =>
  decide (value 2 a = value (-2) b ∧ |σ * value (-2) b' - 2 * σ * value 2 a'| * 2 ^ 100 ≤ 2 * σ * value 2 a')

/-- The curve and its slope, with the sign σ. -/
def at' (r : List ℤ) (w : ℝ) : ℝ := poly w (mono r) / 2 ^ 151
def slope (σ : ℤ) (r : List ℤ) (w : ℝ) : ℝ := poly w (scale σ (der (mono r))) / 2 ^ 151
def dens (radial : Bool) (N x : ℝ) : ℝ := x ^ (if radial then 256 else 0) * exp (-x ^ 2 / 2) / N
theorem between (a : List ℤ) {w : ℝ} (h : w ∈ Icc (-2 : ℝ) 2) : low (cs a) ≤ poly w a ∧ poly w a ≤ high (cs a) := by
  have := abs_le.1 (poly_between a h).2
  simp only [low, high]; push_cast; constructor <;> linarith

variable {radial : Bool} {σ : ℤ} {N : ℝ}
theorem at_der (hσ : σ * σ = 1) (r w) : HasDerivAt (at' r) (σ * slope σ r w) w := by
  refine ((poly_der (mono r) w).div_const _).congr_deriv ?_
  have : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  rw [slope, poly_scale]; linear_combination -(poly w (der (mono r)) / 2 ^ 151) * this
theorem dens_der {x : ℝ} (h : radial → x ≠ 0) : HasDerivAt (dens radial N) (dens radial N x * ((if radial then 256 / x else 0) - x)) x := by
  have e := (((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 2).exp
  refine ((((hasDerivAt_id' x).fun_pow (if radial then 256 else 0)).fun_mul e).div_const N).congr_deriv ?_
  unfold dens
  cases radial
  · simp; ring
  · have := h rfl
    simp only [if_true, show 256 - 1 = 255 from rfl, show x ^ 256 = x ^ 255 * x from pow_succ x 255]
    generalize x ^ 255 = y
    field_simp; ring
theorem small_of {S T σ A D E U mU mD Z l m : ℝ} (hS : 0 < S) (hT : T = S / 2 ^ 110) {i : ℕ} (hi : i < 8) (u : if radial then U = A else U = 1) (cu : 0 < mU) (bu : mU ≤ U)
    (cd : 0 < mD) (bd : mD ≤ D) (hl : |l / 2 ^ 108 - m| ≤ 1 / 2 ^ 107) (hZ : Z * 2 ^ 101 ≤ S * S * mU * mD)
    (bR : |(if radial then σ * 2 ^ 8 * (S * S) else 0) * (D * D) +
      U * (-σ * (A * (D * D)) + (S * S * E + 2 ^ i * l * (T * S) * D))| ≤ Z) :
    |((if radial then 256 / (A / S) else 0) - A / S) * (σ * (D / S)) + E / D + 2 ^ i * m / 4| ≤ 1 / 2 ^ 100 := by
  have U0 : 0 < U := cu.trans_le bu
  have D0 : 0 < D := cd.trans_le bd
  have p : mU * mD ≤ U * D := mul_le_mul bu bd cd.le U0.le
  have e : (if radial then σ * 2 ^ 8 * (S * S) else 0) * (D * D) +
      U * (-σ * (A * (D * D)) + (S * S * E + 2 ^ i * l * (T * S) * D)) = S * S * (U * D) *
      (((if radial then 256 / (A / S) else 0) - A / S) * (σ * (D / S)) + E / D + 2 ^ i * (l / 2 ^ 108) / 4) := by
    subst hT
    cases radial
    · simp only [Bool.false_eq_true, if_false] at u ⊢; field_simp; ring
    · simp only [if_true] at u ⊢; subst u; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)] at bR
  generalize ((if radial then 256 / (A / S) else 0) - A / S) * (σ * (D / S)) + E / D = X at bR ⊢
  have b : |X + 2 ^ i * (l / 2 ^ 108) / 4| ≤ 1 / 2 ^ 101 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < S * S * (U * D) by positivity)
    linarith [mul_le_mul_of_nonneg_left p (mul_self_nonneg S)]
  have t : (2 : ℝ) ^ i ≤ 2 ^ 7 := pow_le_pow_right₀ one_le_two (by omega)
  have c : |2 ^ i * (l / 2 ^ 108 - m)| ≤ 2 ^ 7 * (1 / 2 ^ 107) := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul t hl (abs_nonneg _) (by positivity)
  have := abs_le.1 b; have := abs_le.1 c
  rw [abs_le]; constructor <;> linarith
/-- The ratio of the fall of the tail to that of 2^-l. -/
def ratio (radial : Bool) (σ : ℤ) (N : ℝ) (i : ℕ) (r : List ℤ) (w : ℝ) : ℝ := dens radial N (at' r w) * slope σ r w / (rate i * fall i w)
theorem piece_spec (hσ : σ * σ = 1) (hN : 0 < N) {i r} (h : piece radial σ i r = true) (hi : i < 8) {w} (hw : w ∈ Icc (-2 : ℝ) 2) :
    (1 / 16 ≤ slope σ r w ∧ slope σ r w ≤ 2 ^ i / 2 ∧ |at' r w| ≤ 32 ∧ (radial → 1 ≤ at' r w) ∧ 0 < dens radial N (at' r w)) ∧
    ∃ y, HasDerivAt (ratio radial σ N i r) y w ∧ |y| ≤ 1 / 2 ^ 100 * ratio radial σ N i r w := by
  simp only [piece, monos_eq, ders_eq, force_eq, times_eq, cosines_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have s2 : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have bd := between (scale σ (der (mono r))) hw
  have bu := (between (if radial then mono r else [1]) hw).1
  have ba := (poly_between (mono r) hw).1.trans (Int.cast_le.2 h4)
  have l2 : ((2 ^ 147 : ℤ) : ℝ) ≤ _ := (Int.cast_le.2 h2).trans bd.1
  have l3 := bd.2.trans (Int.cast_le.2 h3)
  have d1 : 1 / 16 ≤ slope σ r w := by rw [slope, le_div_iff₀ (by positivity)]; push_cast at l2; linarith
  have d2 : slope σ r w ≤ 2 ^ i / 2 := by rw [slope, div_le_iff₀ (by positivity)]; push_cast at l3; linarith
  have a1 : |at' r w| ≤ 32 := by
    rw [at', abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 151 by positivity), div_le_iff₀ (by positivity)]; push_cast at ba; linarith
  have a2 : radial → 1 ≤ at' r w := fun e => by
    have := (Int.cast_le.2 (h5 e)).trans (between (mono r) hw).1
    rw [at', le_div_iff₀ (by positivity)]; push_cast at this; linarith
  have f0 : 0 < dens radial N (at' r w) := by
    unfold dens
    cases radial
    · simp only [Bool.false_eq_true, if_false, pow_zero]; positivity
    · have := a2 rfl; positivity
  refine ⟨⟨d1, d2, a1, a2, f0⟩, ?_⟩
  have p := at_der hσ r w
  have hs : HasDerivAt (slope σ r) (poly w (der (scale σ (der (mono r)))) / 2 ^ 151) w := (poly_der _ w).div_const _
  have lam := rate_pos i
  have fp := fall_pos i w
  have hf := (dens_der (N := N) fun e => (one_pos.trans_le (a2 e)).ne').comp w p
  have hr := (hf.fun_mul hs).fun_div ((fall_der i w).const_mul (rate i)) (mul_pos lam fp).ne'
  have s0 : 0 < slope σ r w := by linarith
  obtain ⟨R, eR, h6⟩ : ∃ R, R = _ ∧ size (cs R) * 2 ^ 101 ≤ _ := ⟨_, rfl, h6⟩
  have hz := (Int.cast_le (R := ℝ)).2 h6
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hz
  have b := small_of (radial := radial) (S := 2 ^ 151) (T := 2 ^ 41) (σ := σ) (A := poly w (mono r)) (E := poly w (der (scale σ (der (mono r))))) (by positivity) (by norm_num) hi
    (by cases radial <;> simp [poly]) (by exact_mod_cast h1) bu (by exact_mod_cast (show (0 : ℤ) < _ from lt_of_lt_of_le (by positivity) h2))
    bd.1 lnq_near hz (by
      refine le_of_eq_of_le (congrArg abs ?_) (poly_between R hw).1
      rw [eR]
      generalize scale σ (der (mono r)) = d
      simp only [poly_add, poly_scale, poly_mul]
      cases radial <;> simp only [Bool.false_eq_true, if_false, if_true, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
        Int.cast_zero])
  refine ⟨_, hr, ?_⟩
  have r0 : 0 < ratio radial σ N i r w := div_pos (mul_pos f0 s0) (mul_pos lam fp)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right b r0.le)
  rw [← abs_of_pos r0, ← abs_mul, ← rate]
  refine congrArg abs ?_
  have D0 : poly w (scale σ (der (mono r))) ≠ 0 := fun e => by simp [slope, e] at s0
  simp only [ratio, Function.comp, slope, ← at'.eq_1]
  field_simp
  ring

/-- All eight pieces pass, and they meet. -/
def Fine (radial : Bool) (σ : ℤ) (r : List (List ℤ)) : Prop :=
  (∀ i < 8, piece radial σ i (r.getD i []) = true) ∧ ∀ i < 7, meets σ (r.getD i []) (r.getD (i + 1) []) = true
/-- Q is a tail of the law with this density: the upper one if σ = 1, and the lower one if σ = -1. -/
def Tail (radial : Bool) (σ : ℤ) (N : ℝ) (Q : ℝ → ℝ) : Prop := ∀ x, (radial → 0 < x) → HasDerivAt Q (-(σ * dens radial N x)) x
def first (radial : Bool) (σ : ℤ) (N : ℝ) (r : List (List ℤ)) : ℝ := ratio radial σ N 0 (r.getD 0 []) (-2)
theorem at_ends (r : List ℤ) (z : ℤ) : at' r z = value z (mono r) / 2 ^ 151 ∧ slope σ r z = σ * value z (der (mono r)) / 2 ^ 151 := by
  simp only [at', slope, poly_scale, poly_value, and_self]
theorem curve (hσ : σ * σ = 1) (hN : 0 < N) {r Q} (h : Fine radial σ r) (t : Tail radial σ N Q)
    (last : 0 ≤ Q (at' (r.getD 7 []) 2) ∧ Q (at' (r.getD 7 []) 2) ≤ 32 * dens radial N (at' (r.getD 7 []) 2)) :
    0 < first radial σ N r ∧ ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, let κ := first radial σ N r
      |Q (at' (r.getD i []) w) - κ * fall i w| ≤ 1 / 2 ^ 93 * κ * fall i w + κ / 2 ^ 240 ∧
      κ * fall i w / 6 ≤ dens radial N (at' (r.getD i []) w) := by
  have s2 : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have P (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) := piece_spec hσ hN (h.1 i hi) hi hw
  have pos (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) : 0 < ratio radial σ N i (r.getD i []) w :=
    div_pos (mul_pos (P i hi w hw).1.2.2.2.2 (by linarith [(P i hi w hw).1.1])) (mul_pos (rate_pos i) (fall_pos i w))
  have J (i) (hi : i < 7) : at' (r.getD i []) 2 = at' (r.getD (i + 1) []) (-2) ∧
      |slope σ (r.getD (i + 1) []) (-2) - 2 * slope σ (r.getD i []) 2| ≤ 1 / 2 ^ 100 * (2 * slope σ (r.getD i []) 2) := by
    have m := h.2 i hi
    simp only [meets, monos_eq, ders_eq, decide_eq_true_eq] at m
    have a := at_ends (σ := σ) (r.getD i []) 2
    have b := at_ends (σ := σ) (r.getD (i + 1) []) (-2)
    have m2 := (Int.cast_le (R := ℝ)).2 m.2
    push_cast at a b m2
    rw [a.1, a.2, b.1, b.2, m.1]
    refine ⟨rfl, ?_⟩
    generalize (value (-2) (der (mono (r.getD (i + 1) []))) : ℝ) = x at *
    generalize (value 2 (der (mono (r.getD i []))) : ℝ) = y at *
    have := le_abs_self (σ * x - 2 * σ * y); have := neg_abs_le (σ * x - 2 * σ * y)
    rw [abs_le]; constructor <;> linarith
  choose! H' hH using fun i (hi : i < 8) w (hw : w ∈ Icc (-2 : ℝ) 2) => (P i hi w hw).2
  have near := steady (H := fun i => ratio radial σ N i (r.getD i [])) pos hH fun i hi => by
    have k : 0 < dens radial N (at' (r.getD i []) 2) / (2 * (rate i * fall i 2)) :=
      div_pos (P i (by omega) 2 ends.2).1.2.2.2.2 (mul_pos two_pos (mul_pos (rate_pos i) (fall_pos i 2)))
    have := mul_le_mul_of_nonneg_left (J i hi).2 k.le
    rw [← abs_of_pos k, ← abs_mul, abs_of_pos k] at this
    have r2 : rate (i + 1) = 2 * rate i := by unfold rate; ring
    have := rate_pos i; have := fall_pos i 2
    simp only [ratio, ← (J i hi).1, ← fall_join, r2]
    refine le_of_eq_of_le (congrArg abs ?_) (le_of_le_of_eq ‹_ ≤ _› ?_) <;> field_simp
  have k0 := pos 0 (by omega) _ ends.1
  change ∀ i < 8, ∀ w ∈ _, |_ - first radial σ N r| ≤ _ * first radial σ N r at near
  change 0 < first radial σ N r at k0
  generalize first radial σ N r = κ at *
  have back (i w) : dens radial N (at' (r.getD i []) w) * slope σ (r.getD i []) w = ratio radial σ N i (r.getD i []) w * (rate i * fall i w) := by
    rw [ratio, div_mul_cancel₀ _ (mul_pos (rate_pos i) (fall_pos i w)).ne']
  have two := log_two_gt_d9
  have two' := log_two_lt_d9
  have far : 32 * dens radial N (at' (r.getD 7 []) 2) ≤ 2 ^ 15 * κ / 2 ^ 256 := by
    have a := back 7 2
    have b := (abs_le.1 (near 7 (by omega) 2 ends.2)).2
    obtain ⟨⟨c, -, -, -, d⟩, -⟩ := P 7 (by omega) 2 ends.2
    have e := mul_le_mul_of_nonneg_left c d.le
    have f : rate 7 ≤ 23 := by unfold rate; linarith
    have := mul_le_mul (show ratio radial σ N 7 (r.getD 7 []) 2 ≤ 2 * κ by linarith) f (rate_pos 7).le (by linarith)
    rw [fall_last] at a
    linarith
  have B := barrier (q := fun i w => Q (at' (r.getD i []) w)) k0.le (by positivity) (fun i hi w hw => by
    refine ((t _ fun e => one_pos.trans_le ((P i hi w hw).1.2.2.2.1 e)).comp w (at_der hσ _ w)).congr_deriv ?_
    rw [← back]; linear_combination -(dens radial N (at' (r.getD i []) w) * slope σ (r.getD i []) w) * s2) near
    (fun i hi => congrArg Q (J i hi).1) ⟨last.1, last.2.trans far⟩
  refine ⟨k0, fun i hi w hw => ⟨(B i hi w hw).trans (by linarith), ?_⟩⟩
  obtain ⟨⟨-, c, -, -, d⟩, -⟩ := P i hi w hw
  have a := back i w
  have b := (abs_le.1 (near i hi w hw)).1
  have e := mul_le_mul_of_nonneg_left c d.le
  have f := fall_pos i w
  have g : κ * (99 / 100) * (2 ^ i * (69 / 400) * fall i w) ≤ ratio radial σ N i (r.getD i []) w * (rate i * fall i w) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by unfold rate; nlinarith [pow_pos (two_pos (α := ℝ)) i]) f.le)
      (by positivity) (by linarith)
  refine le_of_mul_le_mul_left ?_ (pow_pos (two_pos (α := ℝ)) i)
  nlinarith [mul_pos (mul_pos k0 f) (pow_pos (two_pos (α := ℝ)) i)]

/-- The density changes little within 2^-85. -/
theorem dens_near (hN : 0 < N) {p y : ℝ} (hp : |p| ≤ 32) (h1 : radial → 1 ≤ p) (h : |y - p| ≤ 1 / 2 ^ 85) :
    dens radial N p / 2 ≤ dens radial N y := by
  obtain ⟨l, u⟩ := abs_le.1 h
  obtain ⟨l', u'⟩ := abs_le.1 hp
  have e : exp (-p ^ 2 / 2) * (3 / 4) ≤ exp (-y ^ 2 / 2) := by
    rw [show -y ^ 2 / 2 = -p ^ 2 / 2 + (p - y) * (p + y) / 2 by ring, exp_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _)) (exp_pos _).le
    nlinarith
  unfold dens
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have := exp_pos (-p ^ 2 / 2)
  cases radial
  · simp only [Bool.false_eq_true, if_false, pow_zero]; linarith
  · have p1 := h1 rfl
    have b := one_add_mul_le_pow (a := (-(1 / 2 ^ 85) : ℝ)) (by norm_num) 256
    have c : (p * (1 + -(1 / 2 ^ 85))) ^ 256 ≤ y ^ 256 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    rw [mul_pow] at c
    have d : p ^ 256 * (3 / 4) ≤ y ^ 256 := (mul_le_mul_of_nonneg_left (le_trans (by norm_num) b) (by positivity)).trans c
    have := mul_le_mul d e (by positivity) (le_trans (by positivity) d)
    have : 0 < p ^ 256 * exp (-p ^ 2 / 2) := by positivity
    simp only [if_true]; linarith
/-- A chance near c has its quantile within 2^-85 of p. -/
theorem close (hσ : σ * σ = 1) (hN : 0 < N) {Q} (t : Tail radial σ N Q) {p κ c c' : ℝ} (hp : |p| ≤ 32) (h1 : radial → 1 ≤ p)
    (hκ : |κ - 1| ≤ 1 / 2 ^ 91) (hc : 1 / 2 ^ 128 ≤ c) (hc' : |c' - c| ≤ 1 / 2 ^ 100 * c)
    (a : |Q p - κ * c| ≤ 1 / 2 ^ 93 * κ * c + κ / 2 ^ 240) (b : κ * c / 6 ≤ dens radial N p) :
    Q (p + σ * (1 / 2 ^ 85)) < c' ∧ c' < Q (p + σ * -(1 / 2 ^ 85)) := by
  have s2 : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have s1 : |(σ : ℝ)| = 1 := by rcases mul_self_eq_one_iff.1 s2 with e | e <;> simp [e]
  have n (x) (hx : x ∈ Icc (-(1 / 2 ^ 85) : ℝ) (1 / 2 ^ 85)) : |p + σ * x - p| ≤ 1 / 2 ^ 85 := by
    rw [add_sub_cancel_left, abs_mul, s1, one_mul]; exact abs_le.2 hx
  have d (x) (hx : x ∈ Icc (-(1 / 2 ^ 85) : ℝ) (1 / 2 ^ 85)) : HasDerivAt (fun x => Q (p + σ * x) + dens radial N p / 2 * x)
      (dens radial N p / 2 - dens radial N (p + σ * x)) x := by
    refine (((t _ fun e => by linarith [h1 e, (abs_le.1 (n x hx)).1]).comp x
      (((hasDerivAt_id' x).const_mul (σ : ℝ)).const_add p)).fun_add ((hasDerivAt_id' x).const_mul _)).congr_deriv ?_
    linear_combination -dens radial N (p + σ * x) * s2
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonpos.2 (dens_near hN hp h1 (n x (interior_subset hx))))
  have u := m (a := 0) (b := 1 / 2 ^ 85) (by norm_num) (by norm_num) (by norm_num)
  have v := m (a := -(1 / 2 ^ 85)) (b := 0) (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_zero, add_zero] at u v
  obtain ⟨k1, k2⟩ := abs_le.1 hκ
  have c0 : 0 < c := by linarith
  have := mul_le_mul_of_nonneg_right k1 c0.le; have := mul_le_mul_of_nonneg_right k2 c0.le
  have := abs_le.1 a; have := abs_le.1 hc'
  constructor <;> linarith

end Refine.Glaze.Tb
