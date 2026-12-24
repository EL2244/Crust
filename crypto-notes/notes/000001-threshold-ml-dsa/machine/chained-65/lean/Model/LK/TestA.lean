import Model.Sign.Bounds
import Model.Sign.CircBits
/-! Bounds on sums of autocorrelations, and sums of bits. -/
namespace LK.Tst
open Lean.Grind Sig Sig.NP
attribute [local irreducible] sumTo

theorem le_of_sq {S b : Int} (hb : 0 ≤ b) (h : S * S ≤ b * b) : S ≤ b := by
  refine Classical.byContradiction fun c => ?_
  have := Int.mul_le_mul (show b + 1 ≤ S by omega) (show b + 1 ≤ S by omega) (by omega) (by omega)
  have e : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
  omega
theorem triangle {x y u v A B : Int} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : x * x + y * y ≤ A * A) (h2 : u * u + v * v ≤ B * B) :
    (x + u) * (x + u) + (y + v) * (y + v) ≤ (A + B) * (A + B) := by
  have n1 : 0 ≤ u * u + v * v := by have := mul_self_nonneg' u; have := mul_self_nonneg' v; omega
  have p := Int.mul_le_mul h1 h2 n1 (mul_self_nonneg' A)
  have q := mul_self_nonneg' (x * v - y * u)
  have e : (x * x + y * y) * (u * u + v * v) = (x * u + y * v) * (x * u + y * v) + (x * v - y * u) * (x * v - y * u) := by grind
  have e' : A * A * (B * B) = A * B * (A * B) := by grind
  have t : x * u + y * v ≤ A * B := le_of_sq (Int.mul_nonneg hA hB) (by omega)
  have a : (x + u) * (x + u) + (y + v) * (y + v) = (x * x + y * y) + 2 * (x * u + y * v) + (u * u + v * v) := by grind
  have b : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by grind
  omega

def acs (n : Nat) (w : Nat → Int) (s : Nat → NP Int) : NP Int := sumTo n fun i => C (w i) * (s i * (s i).conj)
theorem acs_f (n : Nat) (w : Nat → Int) (s : Nat → NP Int) (k : Int) :
    (acs n w s).f k = sumTo n fun i => w i * (s i * (s i).conj).f k := by
  unfold acs; rw [sumTo_f]; exact sumTo_congr fun i _ => C_mul_f _ _ _
theorem acs_zero (n : Nat) (w : Nat → Int) (s : Nat → NP Int) : (acs n w s).coeff 0 = sumTo n fun i => w i * ip (s i) (s i) := by
  rw [coeff, acs_f]; exact sumTo_congr fun i _ => by rw [ip_eq]; rfl
theorem acs_conj (n : Nat) (w : Nat → Int) (s : Nat → NP Int) : (acs n w s).conj = acs n w s := by
  unfold acs; rw [conj_sumTo]
  exact sumTo_congr fun i _ => by rw [conj_mul, conj_C, conj_mul, conj_conj, NP.mul_comm (s i).conj]
theorem acs_pair (n : Nat) (w : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i) (s : Nat → NP Int) (k : Int) :
    (acs n w s).f k * (acs n w s).f k + (acs n w s).f (k + 128) * (acs n w s).f (k + 128) ≤
      (acs n w s).coeff 0 * (acs n w s).coeff 0 := by
  rw [acs_zero, acs_f, acs_f]
  induction n with
  | zero => simp only [sumTo_zero]; omega
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ]
    have w0 := hw n (by omega)
    refine triangle (sumTo_nonneg fun i hi => Int.mul_nonneg (hw i (by omega)) (ip_self_nonneg _))
      (Int.mul_nonneg w0 (ip_self_nonneg _)) (ih fun i hi => hw i (by omega)) ?_
    have b := bessel_pair (s n) (s n).conj k
    have e : ip (s n).conj (s n).conj = ip (s n) (s n) := by rw [ip_eq, ip_eq, conj_conj, NP.mul_comm (s n).conj]
    rw [e] at b
    have := Int.mul_le_mul_of_nonneg_left b (Int.mul_nonneg w0 w0)
    generalize (s n * (s n).conj).f k = x at *
    generalize (s n * (s n).conj).f (k + 128) = y at *
    generalize ip (s n) (s n) = z at *
    have e1 : w n * x * (w n * x) + w n * y * (w n * y) = w n * w n * (x * x + y * y) := by grind
    have e2 : w n * z * (w n * z) = w n * w n * (z * z) := by grind
    omega
theorem acs_pair' (n : Nat) (w : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i) (s : Nat → NP Int) {m : Nat} (hm : m ≤ 128) :
    (acs n w s).coeff m * (acs n w s).coeff m + (acs n w s).coeff (128 - m) * (acs n w s).coeff (128 - m) ≤
      (acs n w s).coeff 0 * (acs n w s).coeff 0 := by
  have h := acs_pair n w hw s m
  have e : (acs n w s).coeff (128 - m) = - (acs n w s).f (m + 128) := by
    rw [coeff, ← congrArg (fun a => a.f ((128 - m : Nat) : Int)) (acs_conj n w s), conj_f,
      show -((128 - m : Nat) : Int) = (m : Int) + 128 - 256 by omega, anti']
  rw [e, Int.neg_mul_neg]; exact h
theorem acs_127 (n : Nat) (w : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i) (s : Nat → NP Int) :
    sum127 (acs n w s) (acs n w s) ≤ 64 * ((acs n w s).coeff 0 * (acs n w s).coeff 0) := by
  have h : ip (acs n w s) (acs n w s) ≤ 128 * ((acs n w s).coeff 0 * (acs n w s).coeff 0) := (autocorr_normSq n w hw s).2
  rw [ip_selfconj (acs_conj n w s) (acs_conj n w s)] at h
  have a := mul_self_nonneg' ((acs n w s).coeff 0)
  have b := mul_self_nonneg' ((acs n w s).coeff 128)
  unfold sum127
  omega
theorem ip_short {a : NP Int} (h : ∀ j, j < 256 → -4 ≤ a.coeff j ∧ a.coeff j ≤ 4) : ip a a ≤ 4096 := by
  have := (sumTo_abs_le (n := 256) (f := fun j => a.coeff j * a.coeff j) (b := 16) fun j hj => by
    have := h j hj
    generalize a.coeff j = x at this
    have : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide).2
  exact Int.le_trans this (by decide)
theorem acs_zero_le {n : Nat} (hn : n ≤ 11) (w : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i ∧ w i ≤ 9) (s : Nat → NP Int)
    (h : ∀ i, i < n → ∀ j, j < 256 → -4 ≤ (s i).coeff j ∧ (s i).coeff j ≤ 4) :
    0 ≤ (acs n w s).coeff 0 ∧ (acs n w s).coeff 0 ≤ 405504 := by
  rw [acs_zero]
  have p : ∀ i, i < n → 0 ≤ w i * ip (s i) (s i) := fun i hi => Int.mul_nonneg (hw i hi).1 (ip_self_nonneg _)
  refine ⟨sumTo_nonneg p, ?_⟩
  have := (sumTo_abs_le (n := n) (f := fun i => w i * ip (s i) (s i)) (b := 36864) fun i hi => by
    have := Int.mul_le_mul (hw i hi).2 (ip_short (h i hi)) (ip_self_nonneg _) (by omega)
    have := p i hi
    omega).2
  omega

theorem part_le {n a b : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) (hab : a + b ≤ n) :
    sumTo b (fun j => f (a + j)) ≤ sumTo n f := by
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + c := ⟨n - (a + b), by omega⟩
  rw [sumTo_split, sumTo_split]
  have x : 0 ≤ sumTo a f := sumTo_nonneg fun i hi => h i (by omega)
  have y : 0 ≤ sumTo c fun i => f (a + b + i) := sumTo_nonneg fun i hi => h _ (by omega)
  omega
theorem one_le {n a : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) (ha : a < n) : f a ≤ sumTo n f := by
  have := part_le (a := a) (b := 1) h (by omega)
  rw [sumTo_succ, sumTo_zero] at this
  simpa using this
theorem fold127 (g : Nat → Int) :
    sumTo 127 (fun j => g (j + 1)) = sumTo 64 fun j => g (j + 1) + if j + 1 < 64 then g (128 - (j + 1)) else 0 := by
  rw [sumTo_add, sumTo_split 64 63, sumTo_succ 63 fun j => if j + 1 < 64 then g (128 - (j + 1)) else 0, if_neg (by omega),
    ← sumTo_rev 63 fun i => g (64 + i + 1),
    sumTo_congr (n := 63) (f := fun j => if j + 1 < 64 then g (128 - (j + 1)) else 0) (g := fun i => g (64 + (63 - 1 - i) + 1))
      fun j hj => by rw [if_pos (by omega)]; congr 1; omega]
  omega
theorem split64 (f : Nat → Int) : sumTo 64 f = sumTo 15 (fun j => f (0 + j)) + sumTo 15 (fun j => f (15 + j)) +
    sumTo 15 (fun j => f (30 + j)) + sumTo 15 (fun j => f (45 + j)) + sumTo 4 (fun j => f (60 + j)) := by
  rw [sumTo_split 60 4, sumTo_split 45 15, sumTo_split 30 15, sumTo_split 15 15]
  simp only [Nat.zero_add]

theorem count (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    0 ≤ sumTo n (fun i => (iv (p i) : Int)) ∧ sumTo n (fun i => (iv (p i) : Int)) ≤ n ∧
      (sumTo n (fun i => (iv (p i) : Int)) = n ↔ ∀ i, i < n → p i) := by
  induction n with
  | zero => rw [sumTo_zero]; exact ⟨by omega, by omega, fun _ i hi => absurd hi (by omega), fun _ => rfl⟩
  | succ n ih =>
    rw [sumTo_succ]
    obtain ⟨a, b, c⟩ := ih
    by_cases h : p n
    · rw [show (iv (p n) : Int) = 1 from if_pos h]
      refine ⟨by omega, by omega, fun e i hi => ?_, fun e => ?_⟩
      · by_cases x : i = n
        · exact x ▸ h
        · exact c.1 (by omega) i (by omega)
      · have := c.2 fun i hi => e i (by omega)
        omega
    · rw [show (iv (p n) : Int) = 0 from if_neg h]
      exact ⟨by omega, by omega, fun e => by omega, fun e => absurd (e n (by omega)) h⟩
end LK.Tst
