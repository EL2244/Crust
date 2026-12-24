import Aggregate.Kernel.Proof.ProductDefs
import Aggregate.Outer.Proof.Fields.Irreducible

set_option Elab.async false

namespace Aggregate.Iop.Fidelity.Kernel

open Polynomial
open Aggregate.Circuit (ev ev_xor ev_two_mul ev_two_mul_add_one ev_shiftLeft ev_bit)

def cm (a b : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0 (fun t _ r => (if t then a else 0) ^^^ 2 * r) b

@[simp] theorem cm_zero (a : ℕ) : cm a 0 = 0 := by simp [cm]

theorem cm_bit (a : ℕ) (t : Bool) (n : ℕ) : cm a (Nat.bit t n) = (if t then a else 0) ^^^ 2 * cm a n := by
  unfold cm
  rw [Nat.binaryRec_eq]
  left; simp

theorem ev_cm {R : Type} [CommRing R] [CharP R 2] (x : R) (a b : ℕ) : ev x (cm a b) = ev x a * ev x b := by
  induction b using Nat.binaryRec with
  | zero => simp
  | bit t n ih =>
    rw [cm_bit, ev_xor, ev_two_mul, ih, ev_bit]
    cases t <;> simp <;> ring

theorem ev_X_zero (n : ℕ) (h : ev (X : (ZMod 2)[X]) n = 0) : n = 0 := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit t n ih =>
    rw [ev_bit] at h
    cases t with
    | true => have := congrArg (fun p => p.coeff 0) h; simp at this
    | false =>
      have : n = 0 := ih (by simpa using h)
      simp [this]

theorem ev_inj {a b : ℕ} (h : ev (X : (ZMod 2)[X]) a = ev X b) : a = b :=
  Nat.eq_of_xor_eq_zero (ev_X_zero _ (by rw [ev_xor, h, CharTwo.add_self_eq_zero]))

theorem cm_xor_right (a b b' : ℕ) : cm a (b ^^^ b') = cm a b ^^^ cm a b' :=
  ev_inj (by simp only [ev_cm, ev_xor]; ring)

theorem cm_shift (a b i j : ℕ) : cm (a <<< i) (b <<< j) = cm a b <<< (i + j) :=
  ev_inj (by simp only [ev_cm, ev_shiftLeft]; ring)

theorem cm_lt {a s : ℕ} (ha : a < 2 ^ (s + 1)) : ∀ (t b : ℕ), b < 2 ^ t → cm a b < 2 ^ (s + t)
  | 0, b, h => by
    have : b = 0 := by simpa using h
    simp [this]
  | t + 1, b, h => by
    induction b using Nat.bitCasesOn with
    | bit c n =>
      have hn : n < 2 ^ t := by rw [Nat.bit_val, pow_succ] at h; omega
      have ih := cm_lt ha t n hn
      rw [cm_bit]
      refine Nat.xor_lt_two_pow ?_ (by rw [← add_assoc, pow_succ]; omega)
      have : 2 ^ (s + 1) ≤ 2 ^ (s + (t + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      split_ifs
      · omega
      · positivity

def dg (n u : ℕ) : ℕ := n / 64 ^ u % 64

theorem dg_succ (n u : ℕ) : dg n (u + 1) = dg (n / 64) u := by
  rw [dg, dg, Nat.div_div_eq_div_mul, pow_succ']

theorem dg_add : ∀ (u n d : ℕ), (∀ v, dg n v + dg d v < 64) → dg (n + d) u = dg n u + dg d u
  | 0, n, d, h => by
    have := h 0
    simp only [dg, pow_zero, Nat.div_one] at this ⊢
    omega
  | u + 1, n, d, h => by
    have h0 := h 0
    simp only [dg, pow_zero, Nat.div_one] at h0
    rw [dg_succ, dg_succ, dg_succ, show (n + d) / 64 = n / 64 + d / 64 by omega]
    exact dg_add u _ _ fun v => by rw [← dg_succ, ← dg_succ]; exact h _

theorem bit_dg (n u : ℕ) : n.testBit (6 * u) = decide (dg n u % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, dg, pow_mul]
  congr 1
  norm_num

def Cls (i n : ℕ) : Prop := ∀ p, n.testBit p = true → p % 6 = i

theorem Cls.low {x : ℕ} (h : Cls 0 x) : x % 64 ≤ 1 := by
  have e : ∀ j, j % 6 ≠ 0 → ¬ x / 2 ^ j % 2 = 1 := fun j hj hx =>
    hj (h j (by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using hx))
  have h1 := e 1 (by norm_num); have h2 := e 2 (by norm_num); have h3 := e 3 (by norm_num)
  have h4 := e 4 (by norm_num); have h5 := e 5 (by norm_num)
  omega

theorem Cls.div {x : ℕ} (h : Cls 0 x) : Cls 0 (x / 64) := fun p hp => by
  have := h (p + 6) (by rw [← Nat.testBit_div_two_pow]; exact hp)
  omega

theorem Cls.dg {x : ℕ} (h : Cls 0 x) (u : ℕ) : Kernel.dg x u ≤ 1 := by
  induction u generalizing x with
  | zero => simpa [Kernel.dg] using h.low
  | succ u ih => rw [dg_succ]; exact ih h.div

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => b % 2 + cnt k (b / 64)

theorem cnt_mono : ∀ (k b c : ℕ), (∀ p, b.testBit p = true → c.testBit p = true) → cnt k b ≤ cnt k c
  | 0, _, _, _ => le_rfl
  | k + 1, b, c, h => by
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have := cnt_mono k (b / 64) (c / 64) fun p hp => by
      have e := fun x => Nat.testBit_div_two_pow (n := 6) x p
      exact (e c).trans (h _ ((e b).symm.trans hp))
    simp only [cnt]
    omega

theorem mul_zero_class {a : ℕ} (ha : Cls 0 a) : ∀ (k b : ℕ), b < 64 ^ k → Cls 0 b → cnt k b ≤ 63 →
    (∀ u, dg (a * b) u ≤ cnt k b) ∧ (∀ u, (a * b).testBit (6 * u) = (cm a b).testBit (6 * u)) ∧
      Cls 0 (cm a b)
  | 0, b, h, _, _ => by
    have : b = 0 := by simpa using h
    simp [this, dg, Cls]
  | k + 1, b, h, hb, hc => by
    have hl := hb.low
    simp only [cnt] at hc ⊢
    obtain ⟨d, e, c⟩ := mul_zero_class ha k (b / 64) (by rw [pow_succ] at h; omega) hb.div (by omega)
    have sh : ∀ x : ℕ, x <<< 6 = 64 * x := fun x => by rw [Nat.shiftLeft_eq]; omega
    have dn : ∀ u, dg (64 * (a * (b / 64))) u ≤ cnt k (b / 64) := fun u => by
      cases u with
      | zero => simp [dg]
      | succ u => rw [dg_succ, Nat.mul_div_cancel_left _ (by norm_num)]; exact d u
    have en : ∀ u, (64 * (a * (b / 64))).testBit (6 * u) = (cm a (b / 64) <<< 6).testBit (6 * u) := fun u => by
      rw [← sh, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      cases u with
      | zero => simp
      | succ u => rw [show 6 * (u + 1) - 6 = 6 * u by omega, e]
    have cn : Cls 0 (cm a (b / 64) <<< 6) := fun p hp => by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hp
      have := c _ hp.2
      omega
    have s0 : cm a ((b / 64) <<< 6) = cm a (b / 64) <<< 6 := by simpa using cm_shift a (b / 64) 0 6
    by_cases h0 : b % 2 = 0
    · have eb : b = (b / 64) <<< 6 := by rw [sh]; omega
      have m1 : a * b = 64 * (a * (b / 64)) := by conv_lhs => rw [eb, sh]
                                                  ring
      have m2 : cm a b = cm a (b / 64) <<< 6 := by conv_lhs => rw [eb, s0]
      rw [m1, m2]
      exact ⟨fun u => (dn u).trans (by omega), en, cn⟩
    · have eb : b = 64 * (b / 64) + 1 := by omega
      have ex : b = (b / 64) <<< 6 ^^^ 1 := ev_inj (by
        rw [ev_xor, ev_shiftLeft]
        conv_lhs => rw [show b = 2 * ((b / 64) <<< 5) + 1 by rw [Nat.shiftLeft_eq]; omega]
        rw [ev_two_mul_add_one, ev_shiftLeft]; simp; ring)
      have m1 : a * b = 64 * (a * (b / 64)) + a := by conv_lhs => rw [eb]
                                                      ring
      have m2 : cm a b = cm a (b / 64) <<< 6 ^^^ a := by
        conv_lhs => rw [ex, cm_xor_right, s0]
        congr 1
        exact ev_inj (by rw [ev_cm]; simp)
      have ad := fun u => dg_add u (64 * (a * (b / 64))) a fun v => by
        have := dn v; have := ha.dg v; omega
      rw [m1, m2]
      refine ⟨fun u => ?_, fun u => ?_, fun p hp => ?_⟩
      · have := dn u; have := ha.dg u; rw [ad]; omega
      · rw [Nat.testBit_xor, ← en, bit_dg, bit_dg, bit_dg, ad]
        generalize dg (64 * (a * (b / 64))) u = x
        generalize dg a u = y
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
          simp [Nat.add_mod, hx, hy]
      · rw [Nat.testBit_xor] at hp
        by_cases q : a.testBit p = true
        · exact ha p q
        · exact cn p (by simpa [q] using hp)

theorem Cls.split {i a : ℕ} (h : Cls i a) : a = (a >>> i) <<< i ∧ Cls 0 (a >>> i) := by
  refine ⟨Nat.eq_of_testBit_eq fun p => ?_, fun p hp => ?_⟩
  · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases q : i ≤ p
    · simp [q]
    · by_cases t : a.testBit p = true
      · have := h p t; have := Nat.mod_le p 6; omega
      · simp [q, t]
  · rw [Nat.testBit_shiftRight] at hp
    have := h _ hp
    omega

def Mask (k m : ℕ) : Prop := ∀ p, m.testBit p = decide (p < 1020 ∧ p % 6 = k)

theorem mul_class' {i j k a b m n : ℕ} (ha : Cls i a) (hb : Cls j b) (hm : Mask k m) (hk : (i + j) % 6 = k)
    (top : ∀ p, ¬ p < 1020 → (cm a b).testBit p = false) (lb : b < 64 ^ n) (hc : cnt n (b >>> j) ≤ 63) :
    (a * b) &&& m = cm a b := by
  obtain ⟨ea, ca⟩ := ha.split
  obtain ⟨eb, cb⟩ := hb.split
  have l0 : b >>> j < 64 ^ n := lt_of_le_of_lt (Nat.shiftRight_le _ _) lb
  obtain ⟨-, e, c⟩ := mul_zero_class ca n _ l0 cb hc
  have m1 : a * b = (a >>> i * b >>> j) <<< (i + j) := by
    conv_lhs => rw [ea, eb]
    simp only [Nat.shiftLeft_eq]; ring
  have m2 : cm a b = cm (a >>> i) (b >>> j) <<< (i + j) := by
    conv_lhs => rw [ea, eb, cm_shift]
  refine Nat.eq_of_testBit_eq fun p => ?_
  rw [Nat.testBit_and, hm p]
  by_cases q : p < 1020
  · rw [m1, m2, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases r : i + j ≤ p
    · by_cases s : p % 6 = k
      · obtain ⟨u, hu⟩ : ∃ u, p - (i + j) = 6 * u := ⟨(p - (i + j)) / 6, by omega⟩
        simp [hu, e, q, s]
      · have : ¬ (cm (a >>> i) (b >>> j)).testBit (p - (i + j)) = true := fun t => by
          have := c _ t; omega
        simp [s, this]
    · simp [r]
  · rw [top p q]
    simp [q]

theorem top_bits {a b s t : ℕ} (la : a < 2 ^ (s + 1)) (lb : b < 2 ^ t) (h : s + t ≤ 1020) (p : ℕ)
    (hp : ¬ p < 1020) : (cm a b).testBit p = false :=
  Nat.testBit_lt_two_pow ((cm_lt la t b lb).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))

theorem room : 2 ^ 448 ≤ 64 ^ 75 := by decide +kernel

theorem mul_class {i j k a b m : ℕ} (ha : Cls i a) (hb : Cls j b) (hm : Mask k m) (hk : (i + j) % 6 = k)
    (la : a < 2 ^ 448) (lb : b < 2 ^ 448) (hc : cnt 75 (b >>> j) ≤ 63) : (a * b) &&& m = cm a b :=
  mul_class' ha hb hm hk (top_bits (s := 447) la lb (by decide)) (Nat.lt_of_lt_of_le lb room) hc

theorem mask_of {k m : ℕ} (h : m < 2 ^ 1020 ∧ ∀ p < 1020, m.testBit p = decide (p % 6 = k)) : Mask k m :=
  fun p => by
    by_cases q : p < 1020
    · simp [h.2 p q, q]
    · rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [q]

theorem mask0 : Mask 0 m0 := mask_of (by decide +kernel)
theorem mask1 : Mask 1 m1 := mask_of (by decide +kernel)
theorem mask2 : Mask 2 m2 := mask_of (by decide +kernel)
theorem mask3 : Mask 3 m3 := mask_of (by decide +kernel)
theorem mask4 : Mask 4 m4 := mask_of (by decide +kernel)
theorem mask5 : Mask 5 m5 := mask_of (by decide +kernel)

def full : ℕ := wide (2 ^ 256 - 1)

theorem part {k m a : ℕ} (hm : Mask k m) (la : a < 2 ^ 448) : Cls k (a &&& m) ∧ a &&& m < 2 ^ 448 :=
  ⟨fun p hp => by
    rw [Nat.testBit_and, hm p, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.2.2, lt_of_le_of_lt Nat.and_le_left la⟩

theorem few {j m b : ℕ} (hb : ∀ p, b.testBit p = true → full.testBit p = true)
    (h : cnt 75 ((full &&& m) >>> j) ≤ 63) : cnt 75 ((b &&& m) >>> j) ≤ 63 :=
  (cnt_mono _ _ _ fun p hp => by
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true] at hp ⊢
    exact ⟨hb _ hp.1, hp.2⟩).trans h

theorem parts {a : ℕ} (la : a < 2 ^ 448) :
    a = a &&& m0 ^^^ a &&& m1 ^^^ a &&& m2 ^^^ a &&& m3 ^^^ a &&& m4 ^^^ a &&& m5 := by
  simp only [← Nat.and_xor_distrib_left]
  rw [show m0 ^^^ m1 ^^^ m2 ^^^ m3 ^^^ m4 ^^^ m5 = 2 ^ 1020 - 1 by decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (la.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]

theorem cl_eq {a b : ℕ} (la : a < 2 ^ 448) (hb : ∀ p, b.testBit p = true → full.testBit p = true) :
    cl a b = cm a b := by
  have lb : b < 2 ^ 448 := Nat.lt_pow_two_of_testBit _ fun p hp => by
    by_contra t
    have := hb p (by simpa using t)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : full < 2 ^ 448)
      (Nat.pow_le_pow_right (by norm_num) hp))] at this
    exact absurd this (by simp)
  have a0 := part mask0 la
  have b0 := part mask0 lb
  have c0 : cnt 75 ((b &&& m0) >>> 0) ≤ 63 := few hb (by decide +kernel)
  have a1 := part mask1 la
  have b1 := part mask1 lb
  have c1 : cnt 75 ((b &&& m1) >>> 1) ≤ 63 := few hb (by decide +kernel)
  have a2 := part mask2 la
  have b2 := part mask2 lb
  have c2 : cnt 75 ((b &&& m2) >>> 2) ≤ 63 := few hb (by decide +kernel)
  have a3 := part mask3 la
  have b3 := part mask3 lb
  have c3 : cnt 75 ((b &&& m3) >>> 3) ≤ 63 := few hb (by decide +kernel)
  have a4 := part mask4 la
  have b4 := part mask4 lb
  have c4 : cnt 75 ((b &&& m4) >>> 4) ≤ 63 := few hb (by decide +kernel)
  have a5 := part mask5 la
  have b5 := part mask5 lb
  have c5 : cnt 75 ((b &&& m5) >>> 5) ≤ 63 := few hb (by decide +kernel)
  have r : cm a b = cm (a &&& m0 ^^^ a &&& m1 ^^^ a &&& m2 ^^^ a &&& m3 ^^^ a &&& m4 ^^^ a &&& m5)
      (b &&& m0 ^^^ b &&& m1 ^^^ b &&& m2 ^^^ b &&& m3 ^^^ b &&& m4 ^^^ b &&& m5) := by
    rw [← parts la, ← parts lb]
  rw [r]
  simp only [cl, cl6, Nat.land_eq, Nat.xor_eq, Nat.mul_eq, Nat.and_xor_distrib_right]
  rw [mul_class a0.1 b0.1 mask0 rfl a0.2 b0.2 c0,
    mul_class a0.1 b1.1 mask1 rfl a0.2 b1.2 c1,
    mul_class a0.1 b2.1 mask2 rfl a0.2 b2.2 c2,
    mul_class a0.1 b3.1 mask3 rfl a0.2 b3.2 c3,
    mul_class a0.1 b4.1 mask4 rfl a0.2 b4.2 c4,
    mul_class a0.1 b5.1 mask5 rfl a0.2 b5.2 c5,
    mul_class a1.1 b0.1 mask1 rfl a1.2 b0.2 c0,
    mul_class a1.1 b1.1 mask2 rfl a1.2 b1.2 c1,
    mul_class a1.1 b2.1 mask3 rfl a1.2 b2.2 c2,
    mul_class a1.1 b3.1 mask4 rfl a1.2 b3.2 c3,
    mul_class a1.1 b4.1 mask5 rfl a1.2 b4.2 c4,
    mul_class a1.1 b5.1 mask0 rfl a1.2 b5.2 c5,
    mul_class a2.1 b0.1 mask2 rfl a2.2 b0.2 c0,
    mul_class a2.1 b1.1 mask3 rfl a2.2 b1.2 c1,
    mul_class a2.1 b2.1 mask4 rfl a2.2 b2.2 c2,
    mul_class a2.1 b3.1 mask5 rfl a2.2 b3.2 c3,
    mul_class a2.1 b4.1 mask0 rfl a2.2 b4.2 c4,
    mul_class a2.1 b5.1 mask1 rfl a2.2 b5.2 c5,
    mul_class a3.1 b0.1 mask3 rfl a3.2 b0.2 c0,
    mul_class a3.1 b1.1 mask4 rfl a3.2 b1.2 c1,
    mul_class a3.1 b2.1 mask5 rfl a3.2 b2.2 c2,
    mul_class a3.1 b3.1 mask0 rfl a3.2 b3.2 c3,
    mul_class a3.1 b4.1 mask1 rfl a3.2 b4.2 c4,
    mul_class a3.1 b5.1 mask2 rfl a3.2 b5.2 c5,
    mul_class a4.1 b0.1 mask4 rfl a4.2 b0.2 c0,
    mul_class a4.1 b1.1 mask5 rfl a4.2 b1.2 c1,
    mul_class a4.1 b2.1 mask0 rfl a4.2 b2.2 c2,
    mul_class a4.1 b3.1 mask1 rfl a4.2 b3.2 c3,
    mul_class a4.1 b4.1 mask2 rfl a4.2 b4.2 c4,
    mul_class a4.1 b5.1 mask3 rfl a4.2 b5.2 c5,
    mul_class a5.1 b0.1 mask5 rfl a5.2 b0.2 c0,
    mul_class a5.1 b1.1 mask0 rfl a5.2 b1.2 c1,
    mul_class a5.1 b2.1 mask1 rfl a5.2 b2.2 c2,
    mul_class a5.1 b3.1 mask2 rfl a5.2 b3.2 c3,
    mul_class a5.1 b4.1 mask3 rfl a5.2 b4.2 c4,
    mul_class a5.1 b5.1 mask4 rfl a5.2 b5.2 c5]
  refine ev_inj ?_
  simp only [ev_cm, ev_xor]
  ring

end Aggregate.Iop.Fidelity.Kernel
