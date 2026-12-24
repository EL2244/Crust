import Model.Smooth.ThetaNum1
set_option linter.unusedSectionVars false
namespace Sm.TN
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp th G eps

def Sc : Nat := 2 ^ 1100
def L25 : Nat := thLo Sc 520 25 1 135
def H25 : Nat := thHi Sc 520 25 1 135
def H16 : Nat := thHi Sc 520 16 1 108
def H1 : Nat := thHi Sc 200 1 1 12
def H0 : Nat := thHi Sc 100 4 25 4
def E1 : Nat := negLo Sc 100 19739208801 1000000000
def E16 : Nat := negLo Sc 100 (16 * 19739208801) 1000000000

theorem Sc_pos : 0 < Sc := Nat.two_pow_pos _
theorem tails : 2 * (hiT Sc 520 25 1 135).2.1 ≤ Sc ∧ 2 * (hiT Sc 520 16 1 108).2.1 ≤ Sc ∧
    2 * (hiT Sc 200 1 1 12).2.1 ≤ Sc ∧ 2 * (hiT Sc 100 4 25 4).2.1 ≤ Sc := by decide +kernel
theorem chk : 25 * Sc ≤ 2 * L25 ∧ 100 * H1 ≤ 251 * Sc ∧
    5 * (2 ^ 25 + 1) * 2 ^ 24 * H1 ≤ 1 * 2 ^ 25 * (2 ^ 24 + 1) * L25 ∧
    5 * (2 ^ 600 + 1) * 2 ^ 27 * H1 ≤ 1 * 2 ^ 600 * (2 ^ 27 + 1) * L25 ∧
    25 * (2 ^ 600 + 1) * 10000 * H0 ≤ 2 * 2 ^ 600 * (10000 + 851) * L25 ∧
    5 * (2 ^ 600 + 1) * H1 ≤ 1 * 2 ^ 600 * (L25 * (Sc + 2 * E1) / Sc) ∧
    5 * (2 ^ 600 + 1) * H16 ≤ 4 * 2 ^ 600 * (L25 * (Sc + 2 * E16) / Sc) ∧
    100000000 * H25 ≤ 5 * 250662828 * Sc ∧
    5 * 250662827 * (2 ^ 600 + 1) * Sc ≤ 100000000 * 2 ^ 600 * L25 := by decide +kernel
theorem chk_ln2 : 2 * negHi (2 ^ 200) 40 6932 10000 ≤ 1 * 2 ^ 200 := by decide +kernel

attribute [local irreducible] Sc L25 H25 H16 H1 H0 E1 E16

theorem cmp {S a b xl xh yl yh : Nat} {x y : ℝ} (hS : 0 < S) (hx : Enc S x xl xh) (hy : Enc S y yl yh)
    (h : a * xh ≤ b * yl) : (a : ℝ) * x ≤ (b : ℝ) * y := by
  have h0 := cast_le (K := ℝ) h
  rw [cast_mul, cast_mul] at h0
  have h1 := Noise.mul_le_left (cast_nonneg (K := ℝ) a) hx.2
  have h2 := Noise.mul_le_left (cast_nonneg (K := ℝ) b) hy.1
  apply Noise.le_of_mul_le (cast_pos (K := ℝ) hS)
  grind

theorem enc_one (S : Nat) : Enc S (1 : ℝ) S S := ⟨by grind, by grind⟩

theorem enc_lin {S l h : Nat} {x : ℝ} (hx : Enc S x l h) : Enc S (1 + 2 * x) (S + 2 * l) (S + 2 * h) := by
  have a := hx.1
  have b := hx.2
  constructor <;> rw [cast_add, cast_mul, cast_ofNat 2] <;> grind

theorem enc25 : Enc Sc (th 25 0) L25 H25 := by
  have h := enc_th (k := 520) (a := 25) (b := 1) (K := 135) Sc_pos (by omega) (by omega) (by decide +kernel) tails.1
  rw [cast_ofNat 25, cast_one, show (25 : ℝ) / 1 = 25 by grind] at h
  unfold L25 H25; exact h
theorem enc16 : Enc Sc (th 16 0) (thLo Sc 520 16 1 108) H16 := by
  have h := enc_th (k := 520) (a := 16) (b := 1) (K := 108) Sc_pos (by omega) (by omega) (by decide +kernel) tails.2.1
  rw [cast_ofNat 16, cast_one, show (16 : ℝ) / 1 = 16 by grind] at h
  unfold H16; exact h
theorem enc1 : Enc Sc (th 1 0) (thLo Sc 200 1 1 12) H1 := by
  have h := enc_th (k := 200) (a := 1) (b := 1) (K := 12) Sc_pos (by omega) (by omega) (by decide +kernel) tails.2.2.1
  rw [cast_one, show (1 : ℝ) / 1 = 1 by grind] at h
  unfold H1; exact h
theorem enc0 : Enc Sc (th (4 / 25) 0) (thLo Sc 100 4 25 4) H0 := by
  have h := enc_th (k := 100) (a := 4) (b := 25) (K := 4) Sc_pos (by omega) (by omega) (by decide +kernel) tails.2.2.2
  rw [cast_ofNat 4, cast_ofNat 25] at h
  unfold H0; exact h

theorem th_sq {h t : ℝ} (hh : 0 < h) (e : h * h = t) : th t 0 = h * G 1 * (1 + eps t) := by
  have a := G_scale (t := 1) hh (by grind)
  rw [show h * h * 1 = t by grind] at a
  rw [th_zero (show 0 < t by have := Noise.mul_pos' hh hh; grind), a]

theorem th25 : th 25 0 = 5 * G 1 * (1 + eps 25) := th_sq (by grind) (by grind)
theorem g_pos : 0 < G 1 := G_pos (by grind)

theorem step {W T e h a b V u : ℝ} (hW : eps 25 * W ≤ 1) (W0 : 0 < W) (hT : T = h * G 1 * (1 + e))
    (hab : a * h = 5 * b) (b0 : 0 < b) (V0 : 0 < V) (u0 : 0 ≤ u)
    (H : a * (W + 1) * V * T ≤ b * W * ((V + u) * th 25 0)) : e * V ≤ u := by
  have g0 := g_pos
  have a1 := Noise.mul_le_left (show (0 : ℝ) ≤ 5 * G 1 by grind) hW
  have a2 : W * th 25 0 ≤ 5 * G 1 * (W + 1) := by rw [th25]; grind
  have a3 := Noise.mul_le_left (Noise.mul_nonneg' (Std.le_of_lt b0) (show 0 ≤ V + u by grind)) a2
  have c0 : 0 < 5 * b * (W + 1) * G 1 :=
    Noise.mul_pos' (Noise.mul_pos' (show 0 < 5 * b by grind) (show 0 < W + 1 by grind)) g0
  have e1 : a * (W + 1) * V * T = 5 * b * (W + 1) * G 1 * (V + e * V) := by rw [hT, ← hab]; grind
  have e2 : b * (V + u) * (5 * G 1 * (W + 1)) = 5 * b * (W + 1) * G 1 * (V + u) := by grind
  have e3 : b * W * ((V + u) * th 25 0) = b * (V + u) * (W * th 25 0) := by grind
  rw [e1, e3] at H
  rw [e2] at a3
  have := Noise.le_of_mul_le c0 (Std.le_trans H a3)
  grind

theorem stepN {W V u a b xl xh : Nat} {T e h : ℝ} (hW : eps 25 * (W : ℝ) ≤ 1) (W0 : 0 < W) (hx : Enc Sc T xl xh)
    (hT : T = h * G 1 * (1 + e)) (hab : (a : ℝ) * h = 5 * (b : ℝ)) (b0 : 0 < b) (V0 : 0 < V)
    (H : a * (W + 1) * V * xh ≤ b * W * (V + u) * L25) : e * (V : ℝ) ≤ (u : ℝ) := by
  have c := cmp Sc_pos hx enc25 H
  rw [cast_mul, cast_mul, cast_mul, cast_mul, cast_add, cast_add, cast_one] at c
  exact step hW (cast_pos W0) hT hab (cast_pos b0) (cast_pos V0) (cast_nonneg u) (by grind)

theorem stepE {W a b xl xh El Eh : Nat} {T e h E : ℝ} (hW : eps 25 * (W : ℝ) ≤ 1) (W0 : 0 < W) (hx : Enc Sc T xl xh)
    (hT : T = h * G 1 * (1 + e)) (hab : (a : ℝ) * h = 5 * (b : ℝ)) (b0 : 0 < b) (hE : Enc Sc E El Eh) (E0 : 0 ≤ E)
    (H : a * (W + 1) * xh ≤ b * W * (L25 * (Sc + 2 * El) / Sc)) : e ≤ 2 * E := by
  have c := cmp Sc_pos hx (Enc.mul Sc_pos enc25 (enc_lin hE)) H
  rw [cast_mul, cast_mul, cast_add, cast_one] at c
  have := step (V := 1) (u := 2 * E) hW (cast_pos W0) hT hab (cast_pos b0) (by grind) (by grind) (by grind)
  grind

theorem pow_bound {e : ℝ} (e0 : 0 ≤ e) {m : Nat} (h : e * ((2 ^ m : Nat) : ℝ) ≤ 1) (n : Nat) :
    e ^ n * ((2 ^ (m * n) : Nat) : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero, Nat.mul_zero, Nat.pow_zero, cast_one]; grind
  | succ n ih =>
    have a := Noise.mul_le_mul4 (Noise.mul_nonneg' (pow_nonneg' e0 n) (cast_nonneg _)) ih
      (Noise.mul_nonneg' e0 (cast_nonneg _)) h
    rw [Semiring.pow_succ, Nat.mul_succ, Nat.pow_add, cast_mul]
    generalize ((2 ^ (m * n) : Nat) : ℝ) = x at *
    generalize ((2 ^ m : Nat) : ℝ) = y at *
    grind

theorem eps_pow {t : ℝ} {m : Nat} (h : eps 1 * ((2 ^ m : Nat) : ℝ) ≤ 1) (n : Nat) (hn : ((n + 1 : Nat) : ℝ) ≤ t) :
    eps t * ((2 ^ (m * (n + 1)) : Nat) : ℝ) ≤ 1 := by
  have a := eps_nat_mul (s := 1) (t := t) (by grind) n (by grind)
  exact Std.le_trans (Noise.mul_le_right (cast_nonneg _) a) (pow_bound (eps_nonneg (by grind)) h (n + 1))

theorem th1 : th 1 0 = 1 * G 1 * (1 + eps 1) := th_sq (by grind) (by grind)

theorem eps1_half : eps 1 * ((2 ^ 1 : Nat) : ℝ) ≤ 1 := by
  have a := (G_near (t := 1) (by grind) (N := 5) (by omega) 0).1
  rw [cast_ofNat 5, show (5 : ℝ) * 5 * 1 = 25 by grind] at a
  have b := cmp Sc_pos (enc_one Sc) enc25 chk.1
  have c := cmp Sc_pos enc1 (enc_one Sc) chk.2.1
  rw [cast_ofNat 25, cast_ofNat 2] at b
  rw [cast_ofNat 100, cast_ofNat 251, th1] at c
  rw [show 2 ^ 1 = 2 from rfl, cast_ofNat 2]
  apply Noise.le_of_mul_le g_pos
  grind

theorem c25 : ((24 + 1 : Nat) : ℝ) ≤ 25 := by rw [show 24 + 1 = 25 from rfl, cast_ofNat 25]; exact Std.le_refl _

theorem eps25 : eps 25 * ((2 ^ 600 : Nat) : ℝ) ≤ 1 := by
  have a := eps_pow eps1_half 24 c25
  rw [show 1 * (24 + 1) = 25 from rfl] at a
  have b := stepN (a := 5) (b := 1) a (Nat.two_pow_pos _) enc1 th1 (by rw [cast_ofNat 5, cast_one]) (by omega)
    (Nat.two_pow_pos 24) chk.2.2.1
  rw [cast_one] at b
  have c := eps_pow b 24 c25
  rwa [show 24 * (24 + 1) = 600 from rfl] at c

theorem eps1_pow : eps 1 * ((2 ^ 27 : Nat) : ℝ) ≤ 1 := by
  have b := stepN (a := 5) (b := 1) eps25 (Nat.two_pow_pos _) enc1 th1 (by rw [cast_ofNat 5, cast_one]) (by omega)
    (Nat.two_pow_pos 27) chk.2.2.2.1
  rwa [cast_one] at b

theorem eps_four25 : eps (4 / 25) ≤ (851 : ℝ) / 10000 := by
  have b := stepN (a := 25) (b := 2) eps25 (Nat.two_pow_pos _) enc0 (th_sq (h := 2 / 5) (by grind) (by grind))
    (by rw [cast_ofNat 25, cast_ofNat 2]; grind) (by omega) (by omega) chk.2.2.2.2.1
  rw [cast_ofNat 10000, cast_ofNat 851] at b
  grind

noncomputable def a' : ℝ := ((19739208801 : Nat) : ℝ) / ((1000000000 : Nat) : ℝ)

theorem good1 : eps 1 ≤ 2 * exp (-(a' * 1)) := by
  have e := enc_neg isExp' (S := Sc) (k := 100) (a := 19739208801) (b := 1000000000) Sc_pos (by omega) (by decide +kernel)
  have h : negLo Sc 100 19739208801 1000000000 = E1 := by unfold E1; rfl
  rw [h] at e
  rw [Semiring.mul_one]
  exact stepE (a := 5) (b := 1) eps25 (Nat.two_pow_pos _) enc1 th1 (by rw [cast_ofNat 5, cast_one]) (by omega) e
    (Std.le_of_lt (exp_pos _)) chk.2.2.2.2.2.1

theorem good16 : eps 16 ≤ 2 * exp (-(a' * 16)) := by
  have e := enc_neg isExp' (S := Sc) (k := 100) (a := 16 * 19739208801) (b := 1000000000) Sc_pos (by omega)
    (by decide +kernel)
  have h : negLo Sc 100 (16 * 19739208801) 1000000000 = E16 := by unfold E16; rfl
  have x : ((16 * 19739208801 : Nat) : ℝ) / ((1000000000 : Nat) : ℝ) = a' * 16 := by
    unfold a'; rw [cast_mul, cast_ofNat 16]; simp only [Field.div_eq_mul_inv]; grind
  rw [h, x] at e
  exact stepE (a := 5) (b := 4) eps25 (Nat.two_pow_pos _) enc16 (th_sq (h := 4) (by grind) (by grind))
    (by rw [cast_ofNat 5, cast_ofNat 4]) (by omega) e (Std.le_of_lt (exp_pos _)) chk.2.2.2.2.2.2.1

theorem g_bounds : (250662827 : ℝ) / 100000000 ≤ G 1 ∧ G 1 ≤ (250662828 : ℝ) / 100000000 := by
  have g0 := g_pos
  have e0 := Noise.mul_nonneg' (Std.le_of_lt g0) (eps_nonneg (t := 25) (by grind))
  have a := cmp Sc_pos enc25 (enc_one Sc) chk.2.2.2.2.2.2.2.1
  have b := cmp Sc_pos (enc_one Sc) enc25 chk.2.2.2.2.2.2.2.2
  have W0 := cast_pos (K := ℝ) (Nat.two_pow_pos 600)
  have w := Noise.mul_le_left (Std.le_of_lt g0) eps25
  rw [cast_mul, cast_ofNat 100000000, cast_ofNat 5, cast_ofNat 250662828, th25] at a
  rw [cast_mul, cast_mul, cast_mul, cast_add, cast_one, cast_ofNat 100000000, cast_ofNat 5, cast_ofNat 250662827, th25] at b
  generalize ((2 ^ 600 : Nat) : ℝ) = W at *
  constructor
  · have : (W + 1) * 250662827 ≤ (W + 1) * (100000000 * G 1) := by grind
    have := Noise.le_of_mul_le (show 0 < W + 1 by grind) this
    grind
  · grind

theorem half_ge : 2 * exp (-((6932 : ℝ) / 10000)) ≤ 1 := by
  have e := enc_neg isExp' (S := 2 ^ 200) (k := 40) (a := 6932) (b := 10000) (Nat.two_pow_pos _) (by omega) (by decide +kernel)
  have c := cmp (Nat.two_pow_pos 200) e (enc_one _) chk_ln2
  rw [cast_ofNat 2, cast_one, cast_ofNat 6932, cast_ofNat 10000] at c
  grind

end Sm.TN
