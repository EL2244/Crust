import Model.Lighter.TeTD
/-! The tail lemma from a check. -/
set_option exponentiation.threshold 500
namespace Lighter.TeT
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Sig.Noise (SC SC_pos Iv le_of_mul_le avgVec_le avgVec_mul_left avgVec_congr)
noncomputable def ez (x : ℝ) (k : Int) : ℝ := exp ((k : ℝ) * x)
theorem ez_add (x : ℝ) (a b : Int) : ez x (a + b) = ez x a * ez x b := by
  unfold ez; rw [← exp_add, Ring.intCast_add]; exact congrArg exp (by grind)
theorem ez_nat (x : ℝ) (n : Nat) : ez x n = exp x ^ n := by unfold ez; rw [Ring.intCast_natCast, exp_nat_mul]
theorem ez_pos (x : ℝ) (k : Int) : 0 < ez x k := exp_pos _
theorem one_le_ez {x : ℝ} (hx : 0 ≤ x) {k : Int} (hk : 0 ≤ k) : 1 ≤ ez x k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have := add_one_le_exp x
  rw [ez_nat]; exact Noise.one_le_pow' (by grind) n
theorem ez_pow (x : ℝ) (k : Int) (n : Nat) : ez x k ^ n = ez x (n * k) := by
  unfold ez; rw [← exp_nat_mul, Ring.intCast_mul, Ring.intCast_natCast]; exact congrArg exp (by grind)
theorem key (x : ℝ) (e : Int) (a b c : Nat) : ez x (-((((a + b + c : Nat) : Int) - e) / 8388608) * (-8388608))
    = ez x (-e) * ez x (-8388607) * (exp x ^ a * exp x ^ b * exp x ^ c * pf 𝐒 (exp x) (e - 1 - a - b - c)) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (e - 1 - a - b - c) (show (8388608 : Int) ≠ 0 by decide))
  rw [pf_of (k := k) hk, ← ez_nat, ← ez_nat, ← ez_nat, ← ez_nat, ← ez_add, ← ez_add, ← ez_add, ← ez_add, ← ez_add]
  exact congrArg _ (by omega)
theorem mean_ez (x : ℝ) (e : Int) : avgVec 𝐒 3 (fun v => ez x (-((((v 0 + v 1 + v 2 : Nat) : Int) - e) / 8388608) * (-8388608)))
    = ez x (-e) * ez x (-8388607) * avg 𝐒 fun s => cv 𝐒 (exp x) s * cv 𝐒 (exp x) (e - 1 - s) := by
  rw [avgVec_congr 3 fun v _ => key x e (v 0) (v 1) (v 2), avgVec_mul_left, ← four (e - 1)]
  rfl

variable {R : Row} {x : ℝ} {cu cl : Nat}
theorem up_of (h : R.Ok) (hG : ∀ n : Int, ((2 ^ 100 : Nat) : ℝ) * Gr R n ≤ (cu : ℝ) * ez x (n * (-8388608))) {ku : Nat}
    (hk : ((10 ^ 22 : Nat) : ℝ) * ((cu : ℝ) * ez x (-8388607) * QQ 𝐒 (exp x)) ≤ ((ku * 2 ^ 100 : Nat) : ℝ)) (e : Int) :
    ((10 ^ 22 : Nat) : ℝ) * R.tail e ≤ (ku : ℝ) * ez x (-e) := by
  have a := avgVec_le (N := 𝐒) 3 fun v _ => hG (-((((v 0 + v 1 + v 2 : Nat) : Int) - e) / 8388608))
  rw [avgVec_mul_left, avgVec_mul_left, ← tail_eq h, mean_ez] at a
  have b := mul_le_left (mul_nonneg' (Noise.cast_nonneg (K := ℝ) cu) (Std.le_of_lt (mul_pos' (ez_pos x (-e)) (ez_pos x (-8388607)))))
    (smooth (μ := exp x) (S := 𝐒) (by decide) (e - 1)).2
  have c := mul_le_left (Std.le_of_lt (ez_pos x (-e))) hk
  have p := Noise.cast_pos (K := ℝ) (a := 10 ^ 22) (by decide)
  have a' := mul_le_left (Std.le_of_lt p) a
  have b' := mul_le_left (Std.le_of_lt p) b
  rw [Noise.cast_mul] at c
  apply le_of_mul_le (Noise.cast_pos (K := ℝ) (a := 2 ^ 100) (by decide))
  generalize ((2 ^ 100 : Nat) : ℝ) = T at *
  generalize ((10 ^ 22 : Nat) : ℝ) = D at *
  generalize avg 𝐒 (fun s => cv 𝐒 (exp x) s * cv 𝐒 (exp x) (e - 1 - s)) = J at *
  grind
theorem low_of (h : R.Ok) (hG : ∀ n : Int, 0 ≤ n → n ≤ 16 * (R.nhi : Int) → (cl : ℝ) * ez x (n * (-8388608)) ≤ ((2 ^ 100 : Nat) : ℝ) * Gr R n) {kl : Nat}
    (hk : ((kl * 2 ^ 100 : Nat) : ℝ) ≤ ((10 ^ 22 : Nat) : ℝ) * ((cl : ℝ) * ez x (-8388607) *
      (2 * (mm 𝐒 (exp x) * mm 𝐒 (exp x) * (mm 𝐒 (exp x) * mm 𝐒 (exp x))) - QQ 𝐒 (exp x)))) (e : Int)
    (h1 : 25165824 ≤ e) (h2 : e ≤ (R.nhi : Int) * 134217728) : (kl : ℝ) * ez x (-e) ≤ ((10 ^ 22 : Nat) : ℝ) * R.tail e := by
  have a := avgVec_le (N := 𝐒) 3 fun v hv => hG (-((((v 0 + v 1 + v 2 : Nat) : Int) - e) / 8388608))
    (by have := hv 0 (by decide); have := hv 1 (by decide); have := hv 2 (by decide); omega) (by omega)
  rw [avgVec_mul_left, avgVec_mul_left, ← tail_eq h, mean_ez] at a
  have b := mul_le_left (mul_nonneg' (Noise.cast_nonneg (K := ℝ) cl) (Std.le_of_lt (mul_pos' (ez_pos x (-e)) (ez_pos x (-8388607)))))
    (smooth (μ := exp x) (S := 𝐒) (by decide) (e - 1)).1
  have c := mul_le_left (Std.le_of_lt (ez_pos x (-e))) hk
  have p := Noise.cast_pos (K := ℝ) (a := 10 ^ 22) (by decide)
  have a' := mul_le_left (Std.le_of_lt p) a
  have b' := mul_le_left (Std.le_of_lt p) b
  rw [Noise.cast_mul] at c
  apply le_of_mul_le (Noise.cast_pos (K := ℝ) (a := 2 ^ 100) (by decide))
  generalize ((2 ^ 100 : Nat) : ℝ) = T at *
  generalize ((10 ^ 22 : Nat) : ℝ) = D at *
  generalize avg 𝐒 (fun s => cv 𝐒 (exp x) s * cv 𝐒 (exp x) (e - 1 - s)) = J at *
  generalize 2 * (mm 𝐒 (exp x) * mm 𝐒 (exp x) * (mm 𝐒 (exp x) * mm 𝐒 (exp x))) - QQ 𝐒 (exp x) = W at *
  grind
theorem GN_zero (F A : List Nat) {n : Nat} (hn : 16 * F.length ≤ n) : GN F A n = 0 := by
  have z : ∀ m, F.length ≤ m → F.getD m 0 = 0 := fun m hm => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm]; rfl
  unfold GN; rw [z _ (by omega), z _ (by omega), Nat.zero_mul, Nat.zero_mul]
theorem G_up (h : R.Ok) (hx : 0 ≤ x) (h0 : R.F.getD 0 0 * 2 ^ 100 ≤ cu * 𝐔)
    (hn : ∀ n : Nat, n < 16 * R.F.length → ((2 ^ 100 : Nat) : ℝ) * Gr R n ≤ (cu : ℝ) * ez x (n * (-8388608))) (n : Int) :
    ((2 ^ 100 : Nat) : ℝ) * Gr R n ≤ (cu : ℝ) * ez x (n * (-8388608)) := by
  have pU := Noise.cast_pos (K := ℝ) (a := 𝐔) (by decide)
  by_cases c : n ≤ 0
  · have a := Gr_neg h c
    have b := Noise.cast_le (K := ℝ) h0
    have d := mul_le_left (mul_nonneg' (Noise.cast_nonneg (K := ℝ) cu) (Std.le_of_lt pU)) (one_le_ez hx (k := n * (-8388608)) (by omega))
    rw [Noise.cast_mul, Noise.cast_mul, ← a] at b
    apply le_of_mul_le pU
    generalize ((2 ^ 100 : Nat) : ℝ) = T at *
    generalize ((𝐔 : Nat) : ℝ) = U at *
    grind
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    by_cases d : k < 16 * R.F.length
    · exact hn k d
    · have a := Gr_nat h k
      rw [GN_zero _ _ (by omega), Noise.cast_zero] at a
      have b := mul_nonneg' (Noise.cast_nonneg (K := ℝ) cu) (Std.le_of_lt (ez_pos x (k * (-8388608))))
      have e : Gr R k = 0 := by
        have := Noise.cast_ne (K := ℝ) (a := 𝐔) (by decide)
        generalize ((𝐔 : Nat) : ℝ) = U at *
        grind
      rw [e]; grind
theorem div_of {D y k z : ℝ} (hD : 0 < D) : (D * y ≤ k * z → y ≤ k / D * z) ∧ (k * z ≤ D * y → k / D * z ≤ y) := by
  have : D ≠ 0 := fun e => by rw [e] at hD; grind
  have e : D * (k / D * z) = k * z := by grind
  exact ⟨fun h => le_of_mul_le hD (by rw [e]; exact h), fun h => le_of_mul_le hD (by rw [e]; exact h)⟩
theorem tab_alg {f g y U : ℝ} (hU : U = 2 ^ 50) (h : 2 * f ≤ 2 * g * y + 1) : f / 2 ^ 50 ≤ g / U * y + 1 / 2 ^ 51 := by
  subst hU; grind

theorem tail_of (h : R.Ok) {a b ku kl : Nat} (hL : R.Lp = (a : Rat) / (b : Rat)) (c : chk R.F R.A.reverse a b cu cl ku kl = true) :
    R.Tail ((ku : Rat) / ((10 ^ 22 : Nat) : Rat)) ((kl : Rat) / ((10 ^ 22 : Nat) : Rat)) := by
  unfold chk at c
  simp only [fI_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  have ha : 0 < a := by omega
  have na := Noise.cast_ne (K := ℝ) ha
  have nb := Noise.cast_ne (K := ℝ) c1
  have hx : (0 : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
    rw [Field.div_eq_mul_inv]; exact mul_nonneg' (Noise.cast_nonneg b) (Noise.inv_nonneg' (Noise.cast_nonneg a))
  have pw : ∀ k : Int, R.pw (k : ℝ) = ez ((b : ℝ) / (a : ℝ)) k := fun k => by
    unfold Row.pw ez; rw [hL, Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]; exact congrArg exp (by grind)
  have neg : ∀ n : Nat, exp (-(((n * b : Nat) : ℝ) / (a : ℝ))) = ez ((b : ℝ) / (a : ℝ)) (-(n : Int)) := fun n => by
    unfold ez; rw [Ring.intCast_neg, Ring.intCast_natCast, Noise.cast_mul]; exact congrArg exp (by grind)
  have hu := ePos_mem ha (show b < a by omega)
  have hl := ePos_mem ha c2
  have hr := eNeg_mem ha c2
  have hh := eNeg_mem ha (show 8388607 * b < a by omega)
  rw [neg, show -((8388608 : Nat) : Int) = -8388608 from rfl] at hr
  rw [neg, show -((8388607 : Nat) : Int) = -8388607 from rfl] at hh
  rw [Noise.cast_mul, show ((𝐒 : Nat) : ℝ) * (b : ℝ) / (a : ℝ) = ((𝐒 : Nat) : ℝ) * ((b : ℝ) / (a : ℝ)) by grind, exp_nat_mul] at hl
  have cl' := closed_spec hu hl hh c5
  have g : ∀ n : Nat, n < 16 * R.F.length →
      ((2 ^ 100 : Nat) : ℝ) * Gr R n ≤ (cu : ℝ) * ez ((b : ℝ) / (a : ℝ)) (n * (-8388608)) ∧
      (n ≤ 16 * (R.F.length - 1) → (cl : ℝ) * ez ((b : ℝ) / (a : ℝ)) (n * (-8388608)) ≤ ((2 ^ 100 : Nat) : ℝ) * Gr R n) ∧
      (n % 16 = 0 → 2 * ((R.F.getD (n / 16) 0 : Nat) : ℝ) ≤ 2 * ((R.F.getD 0 0 : Nat) : ℝ) * ez ((b : ℝ) / (a : ℝ)) (n * (-8388608)) + 1) := fun n hn => by
    obtain ⟨J, h1, h2⟩ := go_spec hr (16 * R.F.length) 0 Iv.one (by rw [Semiring.pow_zero]; exact Iv.one_mem) c4 n (Nat.zero_le _) (by omega)
    rw [ez_pow] at h1
    exact okn_spec h1 h2 (Gr_nat h n)
  have hlen := h.tables.2.2.2.1
  have pD := Noise.cast_pos (K := ℝ) (a := 10 ^ 22) (by decide)
  refine ⟨fun e => ?_, fun e h1 h2 => ?_, fun m hm => ?_⟩
  · rw [← Ring.intCast_neg, pw, Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]
    exact (div_of pD).1 (up_of h (G_up h hx c3 fun n hn => (g n hn).1) cl'.1 e)
  · rw [← Ring.intCast_neg, pw, Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast]
    refine (div_of pD).2 (low_of h (fun n n0 n1 => ?_) cl'.2 e (by omega) (by omega))
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le n0
    unfold Row.nhi at n1
    exact (g k (by omega)).2.1 (by omega)
  · unfold Row.nhi at hm
    have := (g (16 * m) (by omega)).2.2 (by omega)
    rw [show 16 * m / 16 = m by omega] at this
    rw [← Ring.intCast_natCast (m * 𝐠), ← Ring.intCast_neg, pw, show -((m * 𝐠 : Nat) : Int) = ((16 * m : Nat) : Int) * (-8388608) by omega]
    unfold Row.c0
    rw [Real.ofRat_div, Real.ofRat_natCast]
    exact tab_alg ((Real.ofRat_ofNat 1125899906842624).trans (by grind)) this
end Lighter.TeT
