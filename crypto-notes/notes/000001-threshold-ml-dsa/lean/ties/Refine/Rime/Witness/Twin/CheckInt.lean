import Refine.Rime.Witness.Twin.Base
/-! # Polynomials over the integers as natural numbers

A polynomial is held as its value at 2^80 modulo 2^20480 + 1, so a product of numbers is the product of polynomials under
X^256 = -1. Small coefficients are read back as digits. -/
namespace RimeTwin.Check
open Common Finset Fips204.Twin Fips204.Pack
open ShortLived.Packed (sumN sumN_eq)
open Rime (times conj)

@[irreducible] def modulus : ℕ := 2 ^ (80 * 256) + 1
@[irreducible] noncomputable def ones : ℕ := mk 80 (fun _ => 1) 256
/-- The number of the polynomial with the coefficients g k - o, for E = ones. -/
noncomputable def wide (E o : ℕ) (g : ℕ → ℕ) : ℕ := Nat.add (mk 80 g 256) (Nat.shiftLeft (Nat.mul o E) (80 * 256))
/-- The digits of the result are the coefficients plus h, for M = modulus and E = ones. -/
def lift (M E h P : ℕ) : ℕ := Nat.mod (Nat.add P (Nat.mul h E)) M
def signed (R h m : ℕ) : ℤ := Int.subNatNat (dig 80 R m) h
/-- Evaluates x once, and fails if it is negative. -/
def nowZ (x : ℤ) (k : ℕ → Bool) : Bool := x.casesOn (fun n => now n k) fun _ => false
noncomputable def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ := n.rec 0 fun i r => Int.add r (f i)
/-- Row l of a piece, with the factor f, and its conjugate. -/
noncomputable def rowN (E S f l : ℕ) : ℕ := now (dig 1024 S l) fun a => wide E (4 * f) fun k => Nat.mul f (dig 4 a k)
noncomputable def conjN (E S f l : ℕ) : ℕ := now (dig 1024 S l) fun a =>
  wide E (11 * f) fun k => Nat.mul f (cond (Nat.beq k 0) (Nat.add (dig 4 a 0) 7) (Nat.sub 15 (dig 4 a (Nat.sub 256 k))))

theorem nowZ_spec {x : ℤ} {k : ℕ → Bool} (h : nowZ x k = true) : ∃ n : ℕ, x = n ∧ k n = true := by
  cases x with
  | ofNat n => exact ⟨n, rfl, (now_eq n k).symm.trans h⟩
  | negSucc _ => cases h
theorem sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem dig_lt (c N i : ℕ) : dig c N i < 2 ^ c := by rw [dig_eq]; exact Nat.mod_lt _ (by positivity)
theorem dig_row (w N l k : ℕ) {c : ℕ} (hc : c = w * 256) (h : k < 256) : dig w (dig c N l) k = dig w N (256 * l + k) := by
  subst hc
  simp only [dig_eq]
  refine Nat.eq_of_testBit_eq fun z => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : z < w
  · rw [decide_eq_true (show z + w * k < w * 256 by nlinarith), Bool.true_and]; congr 2; ring
  · simp [c]

/-! ## Polynomials at the point 2^80, modulo 2^20480 + 1 -/
theorem modulus_eq : modulus = 2 ^ (80 * 256) + 1 := by delta modulus; rfl
noncomputable def base : ZMod modulus := 2 ^ 80
theorem cast_pow (k : ℕ) : ((2 ^ (80 * k) : ℕ) : ZMod modulus) = base ^ k := by rw [Nat.cast_pow, pow_mul]; rfl
theorem base_pow : base ^ 256 = -1 := by
  have (m n : ℕ) (h : m = n + 1) : (n : ZMod m) = -1 := eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_succ, Nat.succ_eq_add_one, ← h, ZMod.natCast_self])
  rw [← cast_pow]; exact this _ _ modulus_eq
/-- The number N stands for the polynomial a. -/
def Ev (N : ℕ) (a : Fin 256 → ℤ) : Prop := (N : ZMod modulus) = ∑ k, (a k : ZMod modulus) * base ^ k.val
theorem Ev.add {N N' a a'} (h : Ev N a) (h' : Ev N' a') : Ev (N + N') (a + a') := by
  rw [Ev, Nat.cast_add, h, h', ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [Pi.add_apply, Int.cast_add, add_mul]
theorem Ev.smul {N a} (n : ℕ) (h : Ev N a) : Ev (n * N) fun k => n * a k := by
  rw [Ev, Nat.cast_mul, h, mul_sum]
  exact sum_congr rfl fun k _ => by rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
theorem Ev.sum {n : ℕ} {f : ℕ → ℕ} {a : Fin n → Fin 256 → ℤ} (h : ∀ l : Fin n, Ev (f l) (a l)) : Ev (sumN n f) fun k => ∑ l, a l k := by
  rw [Ev, sumN_eq, sum_range, Nat.cast_sum, sum_congr rfl fun l _ => h l, sum_comm]
  exact sum_congr rfl fun k _ => by rw [Int.cast_sum, sum_mul]
theorem Ev.mul {N N' a b} (h : Ev N a) (h' : Ev N' b) : Ev (Nat.mul N N') (times a b) := by
  rw [Ev, Nat.mul_eq, Nat.cast_mul, h, h', sum_mul_sum, sum_comm]
  simp only [times, Int.cast_sum, Int.cast_mul, sum_mul, apply_ite (Int.cast : ℤ → ZMod modulus), Int.cast_neg]
  rw [sum_comm (s := univ) (t := univ) (f := fun k e : Fin 256 => (if e ≤ k then (a (k - e) : ZMod modulus) else -a (k - e)) * b e * base ^ k.val)]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e) fun k : Fin 256 => (if e ≤ k then (a (k - e) : ZMod modulus) else -a (k - e)) * b e * base ^ k.val]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_right_comm _ (b e : ZMod modulus), Negacyclic.shift_pow base_pow]
  ring
theorem cast_joined (g : ℕ → ℕ) : (joined 80 g 256 : ZMod modulus) = ∑ k : Fin 256, (g k : ZMod modulus) * base ^ k.val := by
  rw [joined, sum_range, Nat.cast_sum]
  exact sum_congr rfl fun k _ => by rw [Nat.cast_mul, cast_pow]
theorem cast_mk (g : ℕ → ℕ) : (mk 80 g 256 : ZMod modulus) = ∑ k : Fin 256, (g k : ZMod modulus) * base ^ k.val :=
  (congrArg _ (mk_eq ..)).trans (cast_joined g)
theorem cast_ones : (ones : ZMod modulus) = ∑ k : Fin 256, ((1 : ℕ) : ZMod modulus) * base ^ k.val := by
  delta ones; exact cast_mk _
theorem cast_shift (x y n : ℕ) : (Nat.add x (Nat.shiftLeft y n) : ZMod modulus) = x + y * (2 ^ n : ℕ) := by
  rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.shiftLeft_eq]; rfl
attribute [local irreducible] Fips204.Twin.mk
theorem ev_wide {o : ℕ} {g : ℕ → ℕ} {a : Fin 256 → ℤ} (h : ∀ k : Fin 256, a k = g k - o) : Ev (wide ones o g) a := by
  refine (cast_shift ..).trans ?_
  rw [cast_pow, base_pow, Nat.mul_eq, Nat.cast_mul, cast_ones, cast_mk, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [h]; push_cast; ring
theorem Ev.signed {P h : ℕ} {c} (e : Ev P c) (hh : h ≤ 2 ^ 79) (b : ∀ k, (c k).natAbs < h) (k : Fin 256) :
    signed (lift modulus ones h P) h k = c k := by
  let g (i : ℕ) : ℕ := (c (.ofNat 256 i) + h).toNat
  have hg (i : Fin 256) : (g i : ℤ) = c i + h := by have := b i; simp only [g, Fin.ofNat_val_eq_self]; omega
  have lt (i : ℕ) : g i < 2 ^ 80 := by have := b (.ofNat 256 i); simp only [g]; omega
  have small : joined 80 g 256 < modulus := (Fips204.joined_lt 256 fun i _ => lt i).trans ((Nat.lt_add_one _).trans_eq modulus_eq.symm)
  have : lift modulus ones h P = joined 80 g 256 := by
    rw [← Nat.mod_eq_of_lt small]
    refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
    rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, e, cast_ones, cast_joined, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← Int.cast_natCast (g k), hg]; push_cast; ring
  rw [Check.signed, this, dig_eq, Fips204.joined_digit (fun i _ => lt i) k.isLt, Int.subNatNat_eq_coe, hg, add_sub_cancel_right]
theorem times_le {a b : Fin 256 → ℤ} {A B : ℕ} (ha : ∀ k, (a k).natAbs ≤ A) (hb : ∀ k, (b k).natAbs ≤ B) (k) :
    (times a b k).natAbs ≤ 256 * (A * B) := by
  refine (Int.natAbs_sum_le ..).trans ((sum_le_card_nsmul _ _ (A * B) fun e _ => ?_).trans (by simp))
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (by split_ifs <;> simp [ha]) (hb e)
theorem conj_le {a : Fin 256 → ℤ} {A : ℕ} (ha : ∀ k, (a k).natAbs ≤ A) (k) : (conj a k).natAbs ≤ A := by
  unfold conj; split_ifs <;> simp [ha]

/-! ## The rows of a piece -/
theorem part_ints (n w o N a : ℕ) (l : Fin n) (k : Fin 256) : part (ints n w o N (256 * a)) l k = (dig w N (256 * (a + l) + k) : ℤ) - o := by
  rw [part, ints, finProdFinEquiv_apply_val]; congr 3; dsimp only; ring
/-- Row l of the piece, times f. -/
def rowOf (S f l : ℕ) (k : Fin 256) : ℤ := f * ((dig 4 S (256 * l + k) : ℤ) - 4)
theorem rowOf_le (S f l : ℕ) (k) : (rowOf S f l k).natAbs ≤ f * 11 := by
  have := dig_lt 4 S (256 * l + k)
  rw [rowOf, Int.natAbs_mul]; exact Nat.mul_le_mul le_rfl (by omega)
theorem part_first (S : ℕ) (l : Fin 5) : part (Rime.scaled (pieceOf S)).1 l = rowOf S 1 l := funext fun k => by
  have := part_ints 5 4 4 S 0 l k
  rw [zero_add] at this
  exact this.trans (by simp [rowOf])
theorem part_second (S : ℕ) (l : Fin 6) : part (Rime.scaled (pieceOf S)).2 l = rowOf S 4 (5 + l) := funext fun k =>
  congrArg (4 * ·) (part_ints 6 4 4 S 5 l k)
theorem ev_row (S f l : ℕ) : Ev (rowN ones S f l) (rowOf S f l) := by
  rw [rowN, now_eq]
  exact ev_wide fun k => by rw [dig_row 4 _ _ _ rfl k.isLt, rowOf, Nat.mul_eq]; push_cast; ring
theorem ev_conj (S f l : ℕ) : Ev (conjN ones S f l) (conj (rowOf S f l)) := by
  rw [conjN, now_eq]
  refine ev_wide fun k => ?_
  simp only [conj, rowOf, Bool.cond_eq_ite, Nat.beq_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Fin.ext_iff, Fin.val_zero]
  split_ifs with c
  · rw [dig_row 4 _ _ _ rfl (by omega)]; push_cast; ring
  · have e : (-k).val = 256 - k.val := by rw [Fin.val_neg, if_neg fun h => c (congrArg Fin.val h)]
    have := dig_lt 4 S (256 * l + (256 - k.val))
    rw [dig_row 4 _ _ _ rfl (by omega), e, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
end RimeTwin.Check
