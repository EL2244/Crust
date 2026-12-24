import Model.Lighter.AsDef
/-! The constants as real numbers. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

structure RF (C : Num) : Prop where
  eps : 0 ≤ ofRat C.eps ∧ ofRat C.eps ≤ ofRat C.mu0 ∧ ofRat C.mu0 ≤ ofRat C.mu1 ∧ ofRat C.mu1 ≤ 1 / 2048
  pmax : 1 / 2 ≤ ofRat C.pmax ∧ ofRat C.pmax ≤ 4 / 5 ∧ ofRat C.psi * (1 - ofRat C.pmax) = ofRat C.pmax ∧ 1 ≤ ofRat C.psi ∧ ofRat C.psi ≤ 4
  mu : ofRat C.mu0 = ofRat C.eps * ofRat C.psi + ofRat C.d0 ∧ ofRat C.mu1 = ofRat C.eps * ofRat C.psi * (1 + ofRat C.xt) + ofRat C.d1 ∧ 0 ≤ ofRat C.xt
  w : 1 + 2 * ofRat C.mu1 ≤ ofRat C.w ∧ 1 + ofRat C.psi * ofRat C.psi * ofRat C.xt ≤ (ofRat C.w - 2 * ofRat C.mu1) * (ofRat C.w - 2 * ofRat C.mu1) ∧
    ofRat C.w ≤ 1 + 1 / 1024
  X0 : ∀ k : Nat, k ≤ 32 → ofRat (C.X0 k) = ((k : ℝ) * ofRat C.eps + (32 - (k : ℝ)) * ofRat C.mu0) * (1 + 2 * ofRat C.mu0) ^ 31 ∧
    0 ≤ ofRat (C.X0 k) ∧ ofRat (C.X0 k) ≤ ofRat (C.X0 0)
  X1 : ofRat C.X1 = 32 * ofRat C.mu1 * ofRat C.w ^ 31 ∧ 0 ≤ ofRat C.X1 ∧ ofRat C.X1 ≤ 1 / 50 ∧ ofRat (C.X0 0) ≤ 1 / 50
  om : ∀ k : Nat, k ≤ 32 → 0 ≤ ofRat (C.om k) ∧ ofRat (C.om k) ≤ ofRat (C.om 0) ∧ ofRat (C.om 0) ≤ 1 / 16 ∧
    (1 + ofRat C.psi * ofRat C.psi * ofRat C.xt) ^ (32 - k) - 1 ≤ ofRat (C.om k) * ofRat (C.om k)
  part : ∀ i, 0 ≤ ofRat (C.Bt i) ∧ 0 ≤ ofRat (C.f i) ∧ 0 ≤ ofRat (C.r i) ∧ 0 ≤ ofRat (C.z i) ∧ 0 ≤ ofRat (C.ro i) ∧
    ofRat (C.l' i) * (ofRat (C.r i) * ofRat (C.r i)) + ofRat (C.κ i false) * ofRat (C.κ i false) * ofRat (C.m' i) ≤ ofRat (C.ro i) * ofRat (C.ro i)
  lev : ∀ i l, 0 ≤ ofRat (C.κ i l) ∧ ofRat (C.κ i l) ≤ 1 / 100 ∧ 0 ≤ ofRat (C.τ i l) ∧ ofRat (C.τ i l) ≤ 1 / 2 ^ 40 ∧
    0 ≤ ofRat (C.m i l) ∧ ofRat (C.m i l) ≤ 1 / 2 ^ 40 ∧ ofRat (C.l i l) ≤ 2 ^ 20
  fj : 0 ≤ ofRat C.fj ∧ ofRat (C.f false) * ofRat (C.f false) + ofRat (C.f true) * ofRat (C.f true) ≤ ofRat C.fj * ofRat C.fj
  sj : ∀ k : Nat, k ≤ 32 → 0 ≤ ofRat (C.s false k) ∧ 0 ≤ ofRat (C.s true k) ∧ 0 ≤ ofRat (C.sj k) ∧ ofRat (C.sj k) ≤ ofRat (C.sj 32) ∧
    ofRat (C.s false k) * ofRat (C.s false k) + ofRat (C.s true k) * ofRat (C.s true k) + 2 * (ofRat (C.z false) * ofRat (C.z true))
      ≤ ofRat (C.sj k) * ofRat (C.sj k)
  th : ∀ l, ofRat (C.th l) = (1 + ofRat (C.κ false l)) * (1 + ofRat (C.κ true l)) - 1 ∧ 0 ≤ ofRat (C.th l) ∧ ofRat (C.th l) ≤ 201 / 10000
  be : ∀ l, ofRat (C.be l) = (ofRat (C.l false l) + 1) * ofRat (C.τ false l) + ofRat (C.m false l)
    + ((ofRat (C.l true l) + 1) * ofRat (C.τ true l) + ofRat (C.m true l))
  B : ∀ l, ofRat (C.B l) * (1 - ofRat (C.th l) - ofRat Num.e1)
    = ofRat (C.X0 0) + (2 + ofRat C.X1 + ofRat (C.om 0)) * ofRat (C.th l) + ofRat Num.e1 ∧ 0 ≤ ofRat (C.B l)
  e1 : ofRat Num.e1 = 1073741824 * e0 ∧ 0 < e0 ∧ e0 ≤ 1 / 2 ^ 100
  oth : ofRat C.oth = (2 + ofRat C.X1 + ofRat (C.om 0)) * (ofRat (C.ro false) + ofRat (C.ro true)
    + ofRat (C.κ false false) * (ofRat C.fj + ofRat (C.sj 32) + ofRat (C.ro true)))
  g : ∀ k : Nat, k ≤ 32 → ofRat (C.g k) = ofRat (C.X0 k) + ofRat (C.sj k) + (ofRat C.fj + ofRat (C.sj k)) * (ofRat (C.om k) + ofRat C.X1)
    + ofRat C.oth + ofRat Num.e1 ∧ ofRat (C.g k) * ofRat (C.g k) ≤ ofRat C.cA - ofRat C.cB * (k : ℝ)
  small : ofRat C.fj ≤ 1 ∧ ofRat (C.sj 32) ≤ 1 ∧ (∀ i, ofRat (C.ro i) ≤ 1 ∧ ofRat (C.z i) ≤ 1) ∧ 0 ≤ ofRat C.cB ∧ 0 ≤ ofRat C.epsW ∧ 0 ≤ ofRat C.dW

scoped macro "qle " h:term : term => `(by
  have hq := Real.ofRat_le.2 $h
  try simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_sub, Real.ofRat_div, Real.ofRat_pow] at hq
  exact hq)
scoped macro "qeq " h:term : term => `(by
  have hq := congrArg ofRat $h
  try simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_sub, Real.ofRat_div, Real.ofRat_pow] at hq
  exact hq)

theorem e0_facts : ofRat Num.e1 = 1073741824 * e0 ∧ 0 < e0 ∧ e0 ≤ 1 / 2 ^ 100 := by
  have a : (Num.e1 : Rat) = 1073741824 * (1 / 2 ^ 420) := by decide +kernel
  have b : (0 : Rat) < 1 / 2 ^ 420 := by decide +kernel
  have c : (1 / 2 ^ 420 : Rat) ≤ 1 / 2 ^ 100 := by decide +kernel
  refine ⟨qeq a, ?_, qle c⟩
  have hq := Real.ofRat_lt.2 b
  simp only [Real.ofRat_div, Real.ofRat_pow] at hq
  exact hq

theorem pow31 {w : ℝ} (h0 : 0 ≤ w) (h : w ≤ 1 + 1 / 1024) : w ^ 31 ≤ 17 / 16 := by
  have a := pow_le_pow_left' h0 h 31
  have b := one_add_pow_le (x := 1 / 1024) (by grind) 31 (by rw [Noise.cast_lit]; grind)
  rw [Noise.cast_lit] at b
  grind

theorem rf_a {C : Num} (h : C.Fits) :
    (0 ≤ ofRat C.eps ∧ ofRat C.eps ≤ ofRat C.mu0 ∧ ofRat C.mu0 ≤ ofRat C.mu1 ∧ ofRat C.mu1 ≤ 1 / 2048) ∧
    (1 / 2 ≤ ofRat C.pmax ∧ ofRat C.pmax ≤ 4 / 5 ∧ ofRat C.psi * (1 - ofRat C.pmax) = ofRat C.pmax ∧ 1 ≤ ofRat C.psi ∧ ofRat C.psi ≤ 4) ∧
    (ofRat C.mu0 = ofRat C.eps * ofRat C.psi + ofRat C.d0 ∧ ofRat C.mu1 = ofRat C.eps * ofRat C.psi * (1 + ofRat C.xt) + ofRat C.d1 ∧ 0 ≤ ofRat C.xt) ∧
    (1 + 2 * ofRat C.mu1 ≤ ofRat C.w ∧ 1 + ofRat C.psi * ofRat C.psi * ofRat C.xt ≤ (ofRat C.w - 2 * ofRat C.mu1) * (ofRat C.w - 2 * ofRat C.mu1) ∧
    ofRat C.w ≤ 1 + 1 / 1024) := by
  obtain ⟨⟨a1, _, a3, a4, a5, a6, _, a8, _, _, _, _, _, a14, a15, a16, _⟩, _⟩ := h
  have b1 : 0 ≤ ofRat C.eps := qle a1
  have b3 : 1 / 2 ≤ ofRat C.pmax := qle a3
  have b4 : ofRat C.pmax ≤ 4 / 5 := qle a4
  have b5 : 0 ≤ ofRat C.d0 := qle a5
  have b6 : ofRat C.d0 ≤ ofRat C.d1 := qle a6
  have b8 : 0 ≤ ofRat C.xt := qle a8
  have b14 : 1 + 2 * ofRat C.mu1 ≤ ofRat C.w := qle a14
  have b15 : 1 + ofRat C.psi ^ 2 * ofRat C.xt ≤ (ofRat C.w - 2 * ofRat C.mu1) ^ 2 := qle a15
  have b16 : ofRat C.w ≤ 1 + 1 / 2 ^ 10 := qle a16
  have m0 : ofRat C.mu0 = ofRat C.eps * ofRat C.psi + ofRat C.d0 := qeq (show C.mu0 = C.eps * C.psi + C.d0 from rfl)
  have m1 : ofRat C.mu1 = ofRat C.eps * ofRat C.psi * (1 + ofRat C.xt) + ofRat C.d1 := qeq (show C.mu1 = C.eps * C.psi * (1 + C.xt) + C.d1 from rfl)
  have p0 : ofRat C.psi = ofRat C.pmax / (1 - ofRat C.pmax) := qeq (show C.psi = C.pmax / (1 - C.pmax) from rfl)
  have p1 : ofRat C.psi * (1 - ofRat C.pmax) = ofRat C.pmax := by rw [p0]; exact Field.div_mul_cancel (by grind)
  have p2 : 1 ≤ ofRat C.psi := Noise.le_of_mul_le (c := 1 - ofRat C.pmax) (by grind) (by grind)
  have p3 : ofRat C.psi ≤ 4 := Noise.le_of_mul_le (c := 1 - ofRat C.pmax) (by grind) (by grind)
  have q1 := mul_le_left b1 p2
  have q2 := mul_nonneg' (mul_nonneg' b1 (show 0 ≤ ofRat C.psi by grind)) b8
  rw [Semiring.pow_two, Semiring.pow_two] at b15
  exact ⟨⟨b1, by grind, by grind, by grind⟩, ⟨b3, b4, p1, p2, p3⟩, ⟨m0, m1, b8⟩, b14, b15, by grind⟩

theorem rf_X {C : Num} (h : C.Fits) :
    (∀ k : Nat, k ≤ 32 → ofRat (C.X0 k) = ((k : ℝ) * ofRat C.eps + (32 - (k : ℝ)) * ofRat C.mu0) * (1 + 2 * ofRat C.mu0) ^ 31 ∧
      0 ≤ ofRat (C.X0 k) ∧ ofRat (C.X0 k) ≤ ofRat (C.X0 0)) ∧
    (ofRat C.X1 = 32 * ofRat C.mu1 * ofRat C.w ^ 31 ∧ 0 ≤ ofRat C.X1 ∧ ofRat C.X1 ≤ 1 / 50 ∧ ofRat (C.X0 0) ≤ 1 / 50) := by
  obtain ⟨⟨e0', e1, e2, e3⟩, _, _, w1, _, w3⟩ := rf_a h
  have x0 : ∀ k : Nat, ofRat (C.X0 k) = ((k : ℝ) * ofRat C.eps + (32 - (k : ℝ)) * ofRat C.mu0) * (1 + 2 * ofRat C.mu0) ^ 31 := fun k =>
    qeq (show C.X0 k = (k * C.eps + (32 - k) * C.mu0) * (1 + 2 * C.mu0) ^ 31 from rfl)
  have x1 : ofRat C.X1 = 32 * ofRat C.mu1 * ofRat C.w ^ 31 := qeq (show C.X1 = 32 * C.mu1 * C.w ^ 31 from rfl)
  have z : ((0 : Nat) : ℝ) = 0 := Semiring.natCast_zero
  have pa := pow_nonneg' (show 0 ≤ 1 + 2 * ofRat C.mu0 by grind) 31
  have pb := pow31 (show 0 ≤ 1 + 2 * ofRat C.mu0 by grind) (by grind)
  have pc := pow_nonneg' (show 0 ≤ ofRat C.w by grind) 31
  have pd := pow31 (show 0 ≤ ofRat C.w by grind) w3
  refine ⟨fun k hk => ⟨x0 k, ?_, ?_⟩, x1, ?_, ?_, ?_⟩
  · have k0 := Noise.cast_nonneg (K := ℝ) k
    have k1 := Noise.cast_le (K := ℝ) hk
    rw [Noise.cast_lit 32] at k1
    rw [x0]
    exact mul_nonneg' (by
      have := mul_nonneg' k0 e0'
      have := mul_nonneg' (show 0 ≤ 32 - (k : ℝ) by grind) (show 0 ≤ ofRat C.mu0 by grind)
      grind) pa
  · have k0 := Noise.cast_nonneg (K := ℝ) k
    rw [x0, x0, z]
    exact mul_le_right pa (by have := mul_le_left k0 e1; grind)
  · rw [x1]; exact mul_nonneg' (by grind) pc
  · rw [x1]
    have := Noise.mul_le_mul4 (show 0 ≤ 32 * ofRat C.mu1 by grind) (show 32 * ofRat C.mu1 ≤ 1 / 64 by grind) pc pd
    grind
  · rw [x0, z]
    have := Noise.mul_le_mul4 (show 0 ≤ 0 * ofRat C.eps + (32 - 0) * ofRat C.mu0 by grind)
      (show 0 * ofRat C.eps + (32 - 0) * ofRat C.mu0 ≤ 1 / 64 by grind) pa pb
    grind

theorem rf_lev {C : Num} (h : C.Fits) (i l : Bool) : 0 ≤ ofRat (C.κ i l) ∧ ofRat (C.κ i l) ≤ 1 / 100 ∧ 0 ≤ ofRat (C.τ i l) ∧
    ofRat (C.τ i l) ≤ 1 / 2 ^ 40 ∧ 0 ≤ ofRat (C.m i l) ∧ ofRat (C.m i l) ≤ 1 / 2 ^ 40 ∧ ofRat (C.l i l) ≤ 2 ^ 20 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := (h.2.1 i).2.2.2.2.2.2.2.2 l
  exact ⟨qle a1, qle a2, qle a3, qle a4, qle a5, qle a6, qle a7⟩

theorem rf_th {C : Num} (h : C.Fits) (l : Bool) : ofRat (C.th l) = (1 + ofRat (C.κ false l)) * (1 + ofRat (C.κ true l)) - 1 ∧
    0 ≤ ofRat (C.th l) ∧ ofRat (C.th l) ≤ 201 / 10000 := by
  have e : ofRat (C.th l) = (1 + ofRat (C.κ false l)) * (1 + ofRat (C.κ true l)) - 1 :=
    qeq (show C.th l = (1 + C.κ false l) * (1 + C.κ true l) - 1 from rfl)
  obtain ⟨a1, a2, _⟩ := rf_lev h false l
  obtain ⟨b1, b2, _⟩ := rf_lev h true l
  have c := mul_nonneg' a1 b1
  have d := Noise.mul_le_mul4 a1 a2 b1 b2
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;> grind

theorem rf_om {C : Num} (h : C.Fits) (k : Nat) (hk : k ≤ 32) : 0 ≤ ofRat (C.om k) ∧ ofRat (C.om k) ≤ ofRat (C.om 0) ∧ ofRat (C.om 0) ≤ 1 / 16 ∧
    (1 + ofRat C.psi * ofRat C.psi * ofRat C.xt) ^ (32 - k) - 1 ≤ ofRat (C.om k) * ofRat (C.om k) := by
  obtain ⟨_, _, _, _, a5, a6, _, a8, _⟩ := h.2.2 k (by omega)
  have a := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have b : ofRat (C.om 0) ≤ 1 / 2 ^ 4 := qle a
  have c : (1 + ofRat C.psi ^ 2 * ofRat C.xt) ^ (32 - k) - 1 ≤ ofRat (C.om k) ^ 2 := qle a8
  rw [Semiring.pow_two, Semiring.pow_two] at c
  exact ⟨qle a5, qle a6, by grind, c⟩

theorem rf_B {C : Num} (h : C.Fits) (l : Bool) : ofRat (C.B l) * (1 - ofRat (C.th l) - ofRat Num.e1)
    = ofRat (C.X0 0) + (2 + ofRat C.X1 + ofRat (C.om 0)) * ofRat (C.th l) + ofRat Num.e1 ∧ 0 ≤ ofRat (C.B l) := by
  have e : ofRat (C.B l) = (ofRat (C.X0 0) + (2 + ofRat C.X1 + ofRat (C.om 0)) * ofRat (C.th l) + ofRat Num.e1) / (1 - ofRat (C.th l) - ofRat Num.e1) :=
    qeq (show C.B l = (C.X0 0 + (2 + C.X1 + C.om 0) * C.th l + Num.e1) / (1 - C.th l - Num.e1) from rfl)
  have s : (Num.e1 : Rat) ≤ 1 / 100 ∧ (0 : Rat) ≤ Num.e1 := by decide +kernel
  have s1 : ofRat Num.e1 ≤ 1 / 100 := qle s.1
  have s0 : 0 ≤ ofRat Num.e1 := qle s.2
  obtain ⟨_, t0, t1⟩ := rf_th h l
  have x0 := ((rf_X h).1 0 (by omega)).2.1
  have x1 := (rf_X h).2.2.1
  have o := (rf_om h 0 (by omega)).1
  have n := mul_nonneg' (show 0 ≤ 2 + ofRat C.X1 + ofRat (C.om 0) by grind) t0
  rw [e]
  refine ⟨Field.div_mul_cancel (by grind), ?_⟩
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg' (by grind) (Noise.inv_nonneg' (by grind))

theorem rf {C : Num} (h : C.Fits) : RF C where
  eps := (rf_a h).1
  pmax := (rf_a h).2.1
  mu := (rf_a h).2.2.1
  w := (rf_a h).2.2.2
  X0 := (rf_X h).1
  X1 := (rf_X h).2
  om := rf_om h
  part i := by
    obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := h.2.1 i
    have b : ofRat (C.l' i) * ofRat (C.r i) ^ 2 + ofRat (C.κ i false) ^ 2 * ofRat (C.m' i) ≤ ofRat (C.ro i) ^ 2 := qle a6
    simp only [Semiring.pow_two] at b
    exact ⟨qle a1, qle a2, qle a3, qle a4, qle a5, b⟩
  lev := rf_lev h
  fj := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, a13, _, _, _, a17, _⟩, _⟩ := h
    have b : ofRat (C.f false) ^ 2 + ofRat (C.f true) ^ 2 ≤ ofRat C.fj ^ 2 := qle a17
    simp only [Semiring.pow_two] at b
    exact ⟨qle a13, b⟩
  sj k hk := by
    obtain ⟨a1, a2, a3, a4, _, _, a7, _⟩ := h.2.2 k (by omega)
    have b : ofRat (C.s false k) ^ 2 + ofRat (C.s true k) ^ 2 + 2 * ofRat (C.z false) * ofRat (C.z true) ≤ ofRat (C.sj k) ^ 2 := qle a7
    simp only [Semiring.pow_two] at b
    exact ⟨qle a1, qle a2, qle a3, qle a4, by grind⟩
  th := rf_th h
  be l := qeq (show C.be l = (C.l false l + 1) * C.τ false l + C.m false l + ((C.l true l + 1) * C.τ true l + C.m true l) from rfl)
  B := rf_B h
  e1 := e0_facts
  oth := qeq (show C.oth = (2 + C.X1 + C.om 0) * (C.ro false + C.ro true + C.κ false false * (C.fj + C.sj 32 + C.ro true)) from rfl)
  g k hk := by
    obtain ⟨_, _, _, _, _, _, _, _, a9⟩ := h.2.2 k (by omega)
    have b : ofRat (C.g k) ^ 2 ≤ ofRat C.cA - ofRat C.cB * (k : ℝ) := qle a9
    rw [Semiring.pow_two] at b
    exact ⟨qeq (show C.g k = C.X0 k + C.sj k + (C.fj + C.sj k) * (C.om k + C.X1) + C.oth + Num.e1 from rfl), b⟩
  small := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, a10, a11, a12, _, _, _, _, _, _, a19, a20⟩, hp, _⟩ := h
    exact ⟨qle a19, qle a20, fun i => ⟨qle (hp i).2.2.2.2.2.2.1, qle (hp i).2.2.2.2.2.2.2.1⟩, qle a12, qle a10, qle a11⟩

theorem sumN_le (n : Nat) (f : Nat → Nat) (h : ∀ a, f a ≤ 1) : sumTo n f ≤ n := by
  induction n with
  | zero => unfold sumTo; omega
  | succ n ih => unfold sumTo; have := h n; omega
theorem cnt_le (b : Pat) : cnt b ≤ 32 := sumN_le 32 _ (fun a => by split <;> omega)
end Lighter.As
