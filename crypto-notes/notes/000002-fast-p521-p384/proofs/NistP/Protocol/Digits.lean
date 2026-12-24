import NistP.Protocol.DigitsExec
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Signed digits add up to the scalar

The width-`w` NAF (Solinas 1997 and 2000; Miyaji, Ono and Cohen 1997; as credited by Möller 2001), Booth windows of any widths (sliding ones from the
low end give the digits of the NAF: Okeya, Schmidt-Samoa, Spahn and Takagi, ePrint 2004/195; the
coincidence is not used or proved here), joint digits of two
numbers (in the spirit of Solinas' joint sparse form, 2001, with digits up to 3), and the form in
which every digit is `±1` (Hamburg, ePrint 2012/309).
-/
namespace NistP.Vartime

/-! ## Radix `2^w` -/

@[simp] theorem length_radixDigits (w len z : ℕ) : (radixDigits w len z).length = len := by
  induction len generalizing z with
  | zero => rfl
  | succ l ih => simp [radixDigits, ih]

theorem lt_of_mem_radixDigits {w len z b : ℕ} (h : b ∈ radixDigits w len z) : b < 2 ^ w := by
  induction len generalizing z with
  | zero => simp [radixDigits] at h
  | succ l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.mod_lt _ (by positivity)
    · exact ih h

theorem evalDigits_radixDigits (w len z : ℕ) :
    evalDigits w ((radixDigits w len z).map fun (b : ℕ) => (b : ℤ)) = (z % 2 ^ (w * len) : ℕ) := by
  induction len generalizing z with
  | zero => simp [radixDigits, evalDigits, Nat.mod_one]
  | succ l ih =>
    rw [radixDigits, List.map_cons, evalDigits, ih, Nat.mul_succ, Nat.add_comm, pow_add,
      Nat.mod_mul]
    push_cast; ring

theorem radixDigits_inj {w len z z' : ℕ} (hz : z < 2 ^ (w * len)) (hz' : z' < 2 ^ (w * len))
    (h : radixDigits w len z = radixDigits w len z') : z = z' := by
  have := evalDigits_radixDigits w len z
  rw [h, evalDigits_radixDigits, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] at this
  exact_mod_cast this.symm

/-- An affine map of the digits. -/
theorem evalDigits_map_affine (w : ℕ) (a c : ℤ) (ds : List ℤ) :
    evalDigits w (ds.map fun d => a * d + c)
      = a * evalDigits w ds + c * evalDigits w (List.replicate ds.length 1) := by
  induction ds with
  | nil => simp [evalDigits]
  | cons d ds ih => simp only [List.map_cons, evalDigits, ih, List.length_cons, List.replicate_succ]; ring

theorem evalDigits_replicate_one (w m : ℕ) :
    (2 ^ w - 1) * evalDigits w (List.replicate m 1) = 2 ^ (w * m) - 1 := by
  induction m with
  | zero => simp [evalDigits]
  | succ m ih =>
    rw [List.replicate_succ, evalDigits, Nat.mul_succ, pow_add]
    linear_combination 2 ^ w * ih

/-- Digits that differ by at most `M`, place by place, have values that differ by at most
`M (2^(w m) - 1) / (2^w - 1)`. -/
theorem abs_evalDigits_sub_le {w : ℕ} {M : ℤ} {ds ds' : List ℤ}
    (h : List.Forall₂ (fun d d' => |d - d'| ≤ M) ds ds') :
    |evalDigits w ds - evalDigits w ds'| ≤ M * evalDigits w (List.replicate ds.length 1) := by
  induction h with
  | nil => simp [evalDigits]
  | @cons d d' ds ds' hd _ ih =>
    rw [List.length_cons, List.replicate_succ, evalDigits, evalDigits, evalDigits]
    have h2 : (0 : ℤ) < 2 ^ w := by positivity
    calc _ = |(d - d') + 2 ^ w * (evalDigits w ds - evalDigits w ds')| := by ring_nf
      _ ≤ |d - d'| + 2 ^ w * |evalDigits w ds - evalDigits w ds'| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos h2]
      _ ≤ _ := by nlinarith

/-- STATUS: Two lists of digits in radix `2^w` that differ by less than `2^w`, place by place, and
have the same value are equal. -/
theorem evalDigits_inj {w : ℕ} {M : ℤ} (hM : M < 2 ^ w) {ds ds' : List ℤ}
    (h : List.Forall₂ (fun d d' => |d - d'| ≤ M) ds ds')
    (he : evalDigits w ds = evalDigits w ds') : ds = ds' := by
  induction h with
  | nil => rfl
  | @cons d d' ds ds' hd _ ih =>
    rw [evalDigits, evalDigits] at he
    have h2 : (0 : ℤ) < 2 ^ w := by positivity
    have h0 : d - d' = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨evalDigits w ds' - evalDigits w ds, by linear_combination he⟩ (hd.trans_lt hM)
    obtain rfl : d = d' := sub_eq_zero.1 h0
    rw [ih (mul_left_cancel₀ h2.ne' (add_left_cancel he))]

/-! ## The width-`w` NAF -/

private theorem bmod_facts {w : ℕ} (hw : 1 ≤ w) (k : ℤ) :
    (2 : ℤ) ^ w ∣ k - k.bmod (2 ^ w) ∧ -2 ^ (w - 1) ≤ k.bmod (2 ^ w) ∧
      k.bmod (2 ^ w) < 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h0 : 0 < 2 ^ (v + 1) := by positivity
  have h1 := Int.le_bmod (x := k) h0
  have h2 := Int.bmod_lt (x := k) h0
  have h3 := Int.dvd_self_sub_bmod (x := k) (m := 2 ^ (v + 1))
  push_cast [pow_succ] at h1 h2 h3 ⊢
  exact ⟨h3, by omega, by omega⟩

/-- STATUS: For `w ≥ 2` and `0 ≤ k ≤ 2^l`, the `l + 1` digits of the width-`w` NAF add up to `k`. -/
theorem evalDigits_wnaf {w : ℕ} (hw : 2 ≤ w) {l : ℕ} {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 ^ l) :
    evalDigits 1 (wnaf w (l + 1) k) = k := by
  induction l generalizing k with
  | zero =>
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
    have : (1 : ℤ).bmod (2 ^ (v + 2)) = 1 := by
      have : (0 : ℤ) < 2 ^ v := by positivity
      apply Int.bmod_eq_of_le <;> push_cast [pow_succ] <;> omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> simp [wnaf, evalDigits, this]
  | succ l ih =>
    rw [wnaf, evalDigits]
    obtain ⟨hd, hlo, hhi⟩ := bmod_facts (by omega : 1 ≤ w) k
    split
    · rw [ih (by omega) (by rw [pow_succ] at h1; omega)]; omega
    · generalize k.bmod (2 ^ w) = d at *
      have hw2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
      have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
      have he : (2 : ℤ) ∣ k - d := (Dvd.intro _ hw2.symm).trans hd
      have hge : 0 ≤ k - d := by
        by_contra hneg
        have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 hd)
        omega
      have hle : k - d ≤ 2 ^ (l + 1) := by
        by_contra hgt
        rcases le_or_gt w (l + 1) with hl | hl
        · have := Int.le_of_dvd (by omega) (Int.dvd_sub hd (pow_dvd_pow 2 hl))
          omega
        · have h3 : (2 : ℤ) ^ (l + 1) ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h4 := Int.le_of_dvd (by omega) hd
          have h5 : (2 : ℤ) ^ (l + 1) = 2 * 2 ^ l := by ring
          omega
      rw [ih (by omega) (by rw [pow_succ] at hle; omega)]; omega

/-- STATUS: Every digit of the width-`w` NAF is zero, or odd and below `2^(w-1)` in size. -/
theorem wnaf_digit {w : ℕ} (hw : 2 ≤ w) {len : ℕ} {k d : ℤ} (h : d ∈ wnaf w len k) :
    d = 0 ∨ (d % 2 = 1 ∧ |d| < 2 ^ (w - 1)) := by
  induction len generalizing k with
  | zero => simp [wnaf] at h
  | succ l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · split
      · exact .inl rfl
      · right
        obtain ⟨hd, hlo, hhi⟩ := bmod_facts (by omega : 1 ≤ w) k
        have hw2 : (2 : ℤ) ^ (w - 1) = 2 * 2 ^ (w - 2) := by rw [← pow_succ']; congr 1; omega
        have he : (2 : ℤ) ∣ k - k.bmod (2 ^ w) := (dvd_pow_self 2 (by omega)).trans hd
        rw [abs_lt]; omega
    · exact ih h

private theorem wnaf_zeros (w : ℕ) {m len : ℕ} {k : ℤ} (h : (2 : ℤ) ^ m ∣ k) {i : ℕ} (hi : i < m) :
    (wnaf w len k).getD i 0 = 0 := by
  induction len generalizing k m i with
  | zero => simp [wnaf]
  | succ l ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    obtain ⟨c, rfl⟩ := h
    have e : (2 : ℤ) ^ (m + 1) * c = 2 * (2 ^ m * c) := by ring
    have h2 : (2 : ℤ) ^ (m + 1) * c % 2 = 0 := by omega
    rw [wnaf, ite_eq_left h2]
    cases i with
    | zero => rfl
    | succ i => exact ih (m := m) ⟨c, by omega⟩ (by omega)

/-- STATUS: In the width-`w` NAF a non-zero digit is followed by `w - 1` zeros. -/
theorem wnaf_sparse {w : ℕ} (hw : 1 ≤ w) {len : ℕ} {k : ℤ} {i j : ℕ}
    (hi : (wnaf w len k).getD i 0 ≠ 0) (hij : i < j) (hj : j < i + w) :
    (wnaf w len k).getD j 0 = 0 := by
  induction len generalizing k i j with
  | zero => simp [wnaf]
  | succ l ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    rw [wnaf] at hi ⊢
    cases i with
    | succ i => exact ih hi (by omega) (by omega)
    | zero =>
      have hk : ¬ k % 2 = 0 := fun h => hi (by simp [h])
      rw [ite_eq_right hk]
      obtain ⟨c, hc⟩ := (bmod_facts hw k).1
      have e : (2 : ℤ) ^ w * c = 2 * (2 ^ (w - 1) * c) := by
        rw [← mul_assoc, ← pow_succ']; congr 2; omega
      exact wnaf_zeros w (m := w - 1) ⟨c, by omega⟩ (by omega)

/-! ## All digits `±1` -/

/-- STATUS: An odd `k` below `2^len` in size is `Σ e_j 2^j` for the `len` signs `e_j = ±1` that
`allSigns` gives, and for no other signs. -/
theorem allSigns_spec {len : ℕ} {k : ℤ} (hk : k % 2 = 1) (hl : 1 ≤ len) (h : |k| < 2 ^ len) :
    evalDigits 1 (allSigns len k) = k ∧ (allSigns len k).length = len ∧
    (∀ e ∈ allSigns len k, e = 1 ∨ e = -1) ∧
    ∀ es : List ℤ, es.length = len → (∀ e ∈ es, e = 1 ∨ e = -1) → evalDigits 1 es = k →
      es = allSigns len k := by
  have hone : evalDigits 1 (List.replicate len 1) = 2 ^ len - 1 := by
    simpa using evalDigits_replicate_one 1 len
  have h2 : (2 : ℤ) ^ len = 2 * 2 ^ (len - 1) := by rw [← pow_succ']; congr 1; omega
  rw [abs_lt] at h
  have hval : evalDigits 1 (allSigns len k) = k := by
    have := evalDigits_map_affine 1 2 (-1)
      ((radixDigits 1 len ((k + 2 ^ len - 1) / 2).toNat).map fun (b : ℕ) => (b : ℤ))
    rw [List.map_map, evalDigits_radixDigits, List.length_map, length_radixDigits, hone, one_mul,
      Nat.mod_eq_of_lt (by zify; rw [Int.toNat_of_nonneg (by omega)]; omega),
      Int.toNat_of_nonneg (by omega)] at this
    exact this.trans (by omega)
  have hlen : (allSigns len k).length = len := by simp [allSigns]
  have hs : ∀ e ∈ allSigns len k, e = 1 ∨ e = -1 := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    have := lt_of_mem_radixDigits hb
    omega
  refine ⟨hval, hlen, hs, fun es h1 h3 h4 => ?_⟩
  have key : ∀ a b : List ℤ, a.length = b.length → (∀ e ∈ a, e = 1 ∨ e = -1) →
      (∀ e ∈ b, e = 1 ∨ e = -1) → evalDigits 1 a = evalDigits 1 b → a = b := by
    intro a
    induction a with
    | nil => intro b hb _ _ _; exact (List.length_eq_zero_iff.1 hb.symm).symm
    | cons x a ih =>
      intro b hb ha hb' he
      obtain _ | ⟨y, b⟩ := b
      · simp at hb
      have par : ∀ c : List ℤ, (∀ e ∈ c, e = 1 ∨ e = -1) →
          evalDigits 1 c % 2 = if c.length = 0 then 0 else 1 := by
        rintro (_ | ⟨z, c⟩) hc
        · rfl
        · have := hc z (by simp)
          simp only [evalDigits, List.length_cons]; simp; omega
      have ha' : ∀ e ∈ a, e = 1 ∨ e = -1 := fun e h => ha e (by simp [h])
      have hb'' : ∀ e ∈ b, e = 1 ∨ e = -1 := fun e h => hb' e (by simp [h])
      have hl : a.length = b.length := by simpa using hb
      have p1 := par a ha'; have p2 := par b hb''
      rw [hl, ← p2] at p1
      have hx := ha x (by simp); have hy := hb' y (by simp)
      simp only [evalDigits, pow_one] at he
      obtain rfl : x = y := by omega
      rw [ih b hl ha' hb'' (by omega)]
  exact key _ _ (h1.trans hlen.symm) h3 hs (h4.trans hval.symm)

/-! ## Booth windows -/

theorem boothRest_step (a x : ℕ) :
    (boothRest x : ℤ) = windowDigit a x + 2 ^ a * boothRest (x / 2 ^ a) := by
  have h1 : x / 2 = 2 ^ a * (x / 2 ^ a / 2) + x / 2 % 2 ^ a := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ a) 2, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  simp only [boothRest, windowDigit]
  generalize x / 2 % 2 ^ a = r at *
  rw [h1]; push_cast; ring

/-- The Booth digits and what is left above them add up to the number. -/
theorem evalWindows_boothWindows (as : List ℕ) (x : ℕ) :
    evalWindows (boothWindows as x) + 2 ^ as.sum * boothRest (x / 2 ^ as.sum) = boothRest x := by
  induction as generalizing x with
  | nil => simp [boothWindows, evalWindows]
  | cons a as ih =>
    rw [boothWindows, evalWindows, boothRest_step a x, ← ih (x / 2 ^ a), List.sum_cons, pow_add, pow_add,
      Nat.div_div_eq_div_mul]
    ring

/-- STATUS: For windows of any widths that add up to more than the length of `k`, the Booth digits
add up to `k`. -/
theorem evalWindows_boothWindows_eq {as : List ℕ} {k : ℕ}
    (hk : 2 * k < 2 ^ as.sum) : evalWindows (boothWindows as (2 * k)) = k := by
  have := evalWindows_boothWindows as (2 * k)
  rw [Nat.div_eq_of_lt hk] at this
  simpa [boothRest] using this

/-- A window's digit is at most `2^(a-1)` in size; it is odd exactly if the two lowest bits differ. -/
theorem windowDigit_spec {a : ℕ} (ha : 1 ≤ a) (x : ℕ) :
    |windowDigit a x| ≤ 2 ^ (a - 1) ∧
      (windowDigit a x % 2 = 1 ↔ x % 2 ≠ x / 2 % 2) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h1 : x / 2 % 2 ^ (b + 1) = x / 2 % 2 ^ b + 2 ^ b * (x / 2 ^ (b + 1) % 2) := by
    rw [pow_succ, Nat.mod_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2]
  have h2 : x / 2 % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  have h3 : x / 2 % 2 ^ (b + 1) % 2 = x / 2 % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
  simp only [windowDigit, Nat.add_sub_cancel, abs_le]
  have h4 : (2 : ℤ) ^ b = (2 ^ b : ℕ) := by push_cast; rfl
  rw [pow_succ (2 : ℤ), h4]
  generalize x / 2 % 2 ^ (b + 1) = r at *
  generalize x / 2 % 2 ^ b = r' at *
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (b + 1)) with h | h <;> rw [h] at h1 ⊢ <;>
    generalize 2 ^ b = t at * <;> omega

private theorem windowDigit_one {x : ℕ} (h : x % 2 = x / 2 % 2) : windowDigit 1 x = 0 := by
  simp only [windowDigit]; omega

private theorem lt_two_pow_add {x a s : ℕ} (h : x / 2 ^ a < 2 ^ s) : x < 2 ^ (a + s) := by
  rwa [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add] at h

/-- STATUS: Sliding Booth windows of `a ≥ 2` bit positions write every `k` with digits that are zero, or
odd and below `2^(a-1)` in size, each followed by `a - 1` empty bit positions. -/
theorem slidingWindows_spec {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    evalWindows (boothWindows (slidingWidths a (2 * k)) (2 * k)) = k ∧
    ∀ e ∈ boothWindows (slidingWidths a (2 * k)) (2 * k),
      e = (1, 0) ∨ (e.1 = a ∧ e.2 % 2 = 1 ∧ |e.2| < 2 ^ (a - 1)) := by
  have hw : ∀ x, x < 2 ^ (slidingWidths a x).sum ∧ ∀ e ∈ boothWindows (slidingWidths a x) x,
        e = (1, 0) ∨ (e.1 = a ∧ e.2 % 2 = 1 ∧ |e.2| < 2 ^ (a - 1)) := by
    intro x
    fun_induction slidingWidths a x with
    | case1 x h => exact ⟨by simp; omega, by simp [boothWindows]⟩
    | case2 x _ h ih =>
      simp only [boothWindows, List.forall_mem_cons, List.sum_cons, pow_one]
      exact ⟨lt_two_pow_add (by simpa using ih.1), .inl (by rw [windowDigit_one h]), ih.2⟩
    | case3 x _ h ih =>
      simp only [boothWindows, List.forall_mem_cons, List.sum_cons]
      refine ⟨lt_two_pow_add ih.1, .inr ?_, ih.2⟩
      obtain ⟨h1, h2⟩ := windowDigit_spec (by omega : 1 ≤ a) x
      have h3 := h2.2 h
      have : (2 : ℤ) ^ (a - 1) = 2 * 2 ^ (a - 2) := by rw [← pow_succ']; congr 1; omega
      refine ⟨trivial, h3, ?_⟩
      rw [abs_le] at h1; rw [abs_lt]; omega
  exact ⟨evalWindows_boothWindows_eq (hw _).1, (hw _).2⟩

/-! ## Joint digits -/

private theorem windowDigit_mod (a : ℕ) (ha : a ≤ 3) (x : ℕ) :
    windowDigit a x = windowDigit a (x % 16) := by
  interval_cases a <;> simp only [windowDigit] <;> omega

/-- A joint digit is `(0, 0)` at a single bit position, or a pair in `-3 … 3`, not both even, that covers
two or three bit positions. -/
def JointOk (e : ℕ × ℤ × ℤ) : Prop :=
  e = (1, 0, 0) ∨ ((e.1 = 2 ∨ e.1 = 3) ∧ |e.2.1| ≤ 3 ∧ |e.2.2| ≤ 3 ∧ (e.2.1 % 2 = 1 ∨ e.2.2 % 2 = 1))

instance : DecidablePred JointOk := fun e => by unfold JointOk; infer_instance

private theorem jointOk (x y : ℕ) :
    JointOk (jointWidth x y, windowDigit (jointWidth x y) x, windowDigit (jointWidth x y) y) := by
  have h : ∀ x < 16, ∀ y < 16,
      JointOk (jointWidth x y, windowDigit (jointWidth x y) x, windowDigit (jointWidth x y) y) := by
    decide +kernel
  have e : jointWidth x y = jointWidth (x % 16) (y % 16) := by
    simp only [jointWidth, ← windowDigit_mod 3 le_rfl]
    rw [show x % 16 % 2 = x % 2 by omega, show x % 16 / 2 % 2 = x / 2 % 2 by omega,
      show y % 16 % 2 = y % 2 by omega, show y % 16 / 2 % 2 = y / 2 % 2 by omega]
  have l : jointWidth x y ≤ 3 := by unfold jointWidth; split_ifs <;> omega
  rw [windowDigit_mod _ l x, windowDigit_mod _ l y, e]
  exact h _ (by omega) _ (by omega)

/-- STATUS: The joint digits of `u` and `v` add up to `u` and to `v`; each is `(0, 0)`, or a pair
in `-3 … 3`, not both even, followed by one or two empty bit positions. -/
theorem jointDigits_spec (u v : ℕ) :
    let ds := jointDigits (2 * u) (2 * v)
    evalWindows (ds.map fun e => (e.1, e.2.1)) = u ∧
    evalWindows (ds.map fun e => (e.1, e.2.2)) = v ∧ ∀ e ∈ ds, JointOk e := by
  have hw : ∀ x y, ∃ as : List ℕ, x < 2 ^ as.sum ∧ y < 2 ^ as.sum ∧
      (jointDigits x y).map (fun e => (e.1, e.2.1)) = boothWindows as x ∧
      (jointDigits x y).map (fun e => (e.1, e.2.2)) = boothWindows as y ∧
      ∀ e ∈ jointDigits x y, JointOk e := by
    intro x y
    fun_induction jointDigits x y with
    | case1 x y h => exact ⟨[], by simp [boothWindows, h.1, h.2]⟩
    | case2 x y _ ih =>
      obtain ⟨as, h1, h2, h3, h4, h5⟩ := ih
      exact ⟨jointWidth x y :: as, lt_two_pow_add h1, lt_two_pow_add h2, by simp [boothWindows, h3], by simp [boothWindows, h4],
        List.forall_mem_cons.2 ⟨jointOk x y, h5⟩⟩
  obtain ⟨as, h1, h2, h3, h4, h5⟩ := hw (2 * u) (2 * v)
  exact ⟨h3 ▸ evalWindows_boothWindows_eq h1, h4 ▸ evalWindows_boothWindows_eq h2, h5⟩

end NistP.Vartime
