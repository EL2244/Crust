import NistP.Field.Ifma

/-!
# Ten limbs of 52 bits for `2^521 - 1`

Ten full limbs hold 520 bits. Bit 520 is either a sign (sign and magnitude) or a top digit handled
by masked additions. An element `a` is held as `u = a / 2`, so the product of `2u` and `2v` is held as `2 u v`, whose upper columns
fold onto the lower ones with weight 1.
-/
namespace NistP.Limbs
open Finset

set_option exponentiation.threshold 1100

theorem tenLayout_aux (x : ℕ → ℤ) (c : ℤ) :
    valAt 10 (fun i => 52 * i) (ripple tenWidth x c) + rippleIn tenWidth x c 10 * 2 ^ 521
      = valAt 10 (fun i => 52 * i) x + c := by
  have H : Layout (fun i => if i ≤ 9 then 52 * i else 521 + 52 * (i - 10)) tenWidth :=
    ⟨rfl, fun i => by unfold tenWidth; split_ifs <;> omega⟩
  have := valAt_ripple H x c 10
  simpa [valAt, sumTo] using this

/-- STATUS: For numbers `u`, `v` of ten 52-bit limbs, twice the lower columns plus the upper columns is `2 u v` modulo
`2^521 - 1`, and column `k` is at most `(2 k + 21)(2^52 - 1)`. -/
theorem tenCol_spec {u v : ℕ → ℕ} (hu : ∀ i < 10, u i < 2 ^ 52) (hv : ∀ i < 10, v i < 2 ^ 52) :
    valAt 10 (fun i => 52 * i) (tenCol u v)
      ≡ 2 * (valAt 10 (fun i => 52 * i) (up u) * valAt 10 (fun i => 52 * i) (up v))
        [ZMOD 2 ^ 521 - 1] ∧
    ∀ k < 10, 0 ≤ tenCol u v k ∧ tenCol u v k ≤ (2 * k + 21) * (2 ^ 52 - 1) := by
  constructor
  · rw [← valAt_schoolCol le_rfl (by norm_num) hu hv]
    have : valAt (2 * 10) (fun i => 52 * i) (schoolCol 52 10 u v)
        = valAt 10 (fun i => 52 * i) (schoolCol 52 10 u v)
          + 2 ^ 520 * valAt 10 (fun i => 52 * i) fun k => schoolCol 52 10 u v (k + 10) := by
      rw [valAt_eq, two_mul, sum_range_add, valAt_eq, valAt_eq, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [add_comm i, mul_add, pow_add, show 52 * 10 = 520 from rfl]
        generalize (2 : ℤ) ^ 520 = H; ring
    rw [this]
    unfold tenCol
    rw [valAt_add, valAt_smul]
    generalize valAt 10 (fun i => 52 * i) (schoolCol 52 10 u v) = A
    generalize (valAt 10 (fun i => 52 * i) fun k => schoolCol 52 10 u v (k + 10)) = B
    exact Int.modEq_iff_dvd.2 ⟨B, by ring⟩
  · have cnt : ∀ (f : ℕ → ℕ → ℕ), (∀ a b, f a b < 2 ^ 52) → ∀ k,
        let s : ℤ := sumTo 10 fun i => if i ≤ k ∧ k - i < 10 then (f (u i) (v (k - i)) : ℕ) else 0
        0 ≤ s ∧ s ≤ schoolMul 10 (fun _ => (1 : ℤ)) (fun _ => 2 ^ 52 - 1) k := fun f hf k => by
      refine ⟨sumTo_nonneg fun i _ => by split_ifs <;> positivity, (le_abs_self _).trans
        (abs_sumTo_le fun i _ => ?_)⟩
      have := hf (u i) (v (k - i))
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; dsimp only; omega
      · simp
    let n := schoolMul 10 (fun _ => (1 : ℤ)) (fun _ => 2 ^ 52 - 1)
    have hn : ∀ k < 10, 2 * (n k + if k = 0 then 0 else n (k - 1)) + (n (k + 10) + n (k + 10 - 1))
        ≤ (2 * k + 21) * (2 ^ 52 - 1) := by decide +kernel
    intro k hk
    have := hn k hk
    have a1 := cnt lo52 lo52_lt k
    have a2 := cnt hi52 hi52_lt (k - 1)
    have a3 := cnt lo52 lo52_lt (k + 10)
    have a4 := cnt hi52 hi52_lt (k + 10 - 1)
    simp only [tenCol, schoolCol, schoolLo, schoolHi, n] at *
    rw [ite_eq_right (by omega : ¬ k + 10 = 0)]
    split_ifs at this ⊢ <;> simp only [Nat.sub_self, pow_zero, mul_one] <;> constructor <;> linarith

/-- STATUS: A top digit at `2^520` costs masked additions only: for `u = u₀ + 2^520 d` and
`v = v₀ + 2^520 e`, `2 u v ≡ 2 u₀ v₀ + d v + e u₀`. With digits 0, 1, 2 a copy of the other factor is
added after or before the doubling of the columns. -/
theorem top_digit (u₀ v₀ d e : ℤ) :
    2 * ((u₀ + 2 ^ 520 * d) * (v₀ + 2 ^ 520 * e))
      ≡ 2 * (u₀ * v₀) + d * (v₀ + 2 ^ 520 * e) + e * u₀ [ZMOD 2 ^ 521 - 1] :=
  (Int.modEq_iff_dvd.2 ⟨d * (v₀ + 2 ^ 520 * e) + e * u₀, by ring⟩).symm

/-- STATUS: Sign and magnitude: a number below `2^521` with bit 520 set is minus the complement of its
low 520 bits, so every residue is a sign and ten full limbs. -/
theorem sign_magnitude {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 521) :
    let m := if 2 ^ 520 ≤ x then 2 ^ 520 - 1 - (x - 2 ^ 520) else x
    0 ≤ m ∧ m < 2 ^ 520 ∧ (if 2 ^ 520 ≤ x then -m else m) ≡ x [ZMOD 2 ^ 521 - 1] := by
  dsimp only
  split_ifs
  · exact ⟨by omega, by omega, Int.modEq_iff_dvd.2 ⟨1, by ring⟩⟩
  · exact ⟨h0, by omega, rfl⟩

/-- The quotient found with a guess that is off by at most one is the quotient of the corrected sum. -/
theorem quotient_stable {H V g y : ℤ} (hH : 0 < H) (hV : V + g = g * (2 * H) + y) (h0 : -H < y)
    (h1 : y < 3 * H) : (V + (V + g) / (2 * H)) / (2 * H) = (V + g) / (2 * H) := by
  have hq : (V + g) / (2 * H) = g + y / (2 * H) := by
    rw [hV, add_comm, Int.add_mul_ediv_right _ _ (by omega), add_comm]
  have e : V + (g + y / (2 * H)) = y + y / (2 * H) + g * (2 * H) := by linarith
  rw [hq, e, Int.add_mul_ediv_right _ _ (by omega), add_comm g]
  congr 1
  have dv : ∀ z q : ℤ, q * (2 * H) ≤ z → z < (q + 1) * (2 * H) → z / (2 * H) = q := fun z q a b =>
    le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul (by omega) b))
      (Int.le_ediv_of_mul_le (by omega) a)
  rcases lt_or_ge y 0 with c | c
  · rw [dv y (-1) (by omega) (by omega), dv _ (-1) (by omega) (by omega)]
  · rcases lt_or_ge y (2 * H) with c' | c'
    · rw [dv y 0 (by omega) (by omega), add_zero, dv y 0 (by omega) (by omega)]
    · rw [dv y 1 (by omega) (by omega), dv _ 1 (by omega) (by omega)]

/-- STATUS: For columns of at most `2^63 - 2^12` in size and a first carry of at most `2^11`, all sums of a
ripple fit signed 64-bit lanes, and the carry out is again at most `2^11`. -/
theorem ten_ripple_fits {x : ℕ → ℤ} (h : ∀ i < 10, |x i| ≤ 2 ^ 63 - 2 ^ 12) {c : ℤ} (hc : |c| ≤ 2 ^ 11) :
    (∀ i < 10, -2 ^ 63 ≤ x i + rippleIn tenWidth x c i ∧ x i + rippleIn tenWidth x c i < 2 ^ 63) ∧
    |rippleIn tenWidth x c 10| ≤ 2 ^ 11 := by
  have hB : ∀ n ≤ 10, -2 ^ 11 ≤ rippleIn tenWidth (fun _ => -(2 ^ 63 - 2 ^ 12)) (-2 ^ 11) n ∧
      rippleIn tenWidth (fun _ => 2 ^ 63 - 2 ^ 12) (2 ^ 11) n ≤ 2 ^ 11 := by decide +kernel
  have r : ∀ n ≤ 10, |rippleIn tenWidth x c n| ≤ 2 ^ 11 := fun n hn => abs_le.2
    ⟨(hB n hn).1.trans (rippleIn_mono (abs_le.1 hc).1 fun i hi => (abs_le.1 (h i (by omega))).1),
      (rippleIn_mono (abs_le.1 hc).2 fun i hi => (abs_le.1 (h i (by omega))).2).trans (hB n hn).2⟩
  refine ⟨fun i hi => ?_, r 10 le_rfl⟩
  have := abs_le.1 (r i hi.le); have := abs_le.1 (h i hi)
  constructor <;> linarith

/-- STATUS: Two full carry chains normalise ten signed columns exactly: digits of 52 bits (53 at the top) with the
same value modulo `2^521 - 1`; no carry is lost. (On integers; `ten_ripple_fits` says when the sums fit
64-bit lanes.) -/
theorem tenNorm_spec {x : ℕ → ℤ} (h : ∀ i < 10, |x i| ≤ 2 ^ 63) :
    valAt 10 (fun i => 52 * i) (tenNorm x) ≡ valAt 10 (fun i => 52 * i) x [ZMOD 2 ^ 521 - 1] ∧
    ∀ i, 0 ≤ tenNorm x i ∧ tenNorm x i < 2 ^ tenWidth i := by
  refine ⟨?_, fun i => ripple_range _ _ _⟩
  have range : ∀ c, 0 ≤ valAt 10 (fun i => 52 * i) (ripple tenWidth x c) ∧
      valAt 10 (fun i => 52 * i) (ripple tenWidth x c) < 2 ^ 521 := fun c => by
    have a := valAt_mono (L := 10) (e := fun i => 52 * i) (x := fun _ => 0)
      fun i _ => (ripple_range (w := tenWidth) x c i).1
    have b := valAt_mono (L := 10) (e := fun i => 52 * i) (y := fun i => 2 ^ tenWidth i - 1)
      fun i _ => Int.le_sub_one_of_lt (ripple_range (w := tenWidth) x c i).2
    exact ⟨le_trans (by decide +kernel) a, b.trans_lt (by decide +kernel)⟩
  have quo : ∀ c, rippleIn tenWidth x c 10 = (valAt 10 (fun i => 52 * i) x + c) / (2 * 2 ^ 520) :=
    fun c => by
      rw [← tenLayout_aux x c, ← pow_succ', Int.add_mul_ediv_right _ _ (by positivity),
        Int.ediv_eq_zero_of_lt (range c).1 (range c).2, zero_add]
  have low : |valAt 9 (fun i => 52 * i) x| ≤ 2 ^ 480 :=
    (abs_valAt_le (b := fun _ => 2 ^ 63) fun i hi => h i (by omega)).trans (by decide +kernel)
  have h9 := abs_le.1 (h 9 (by norm_num))
  have st := quotient_stable (H := 2 ^ 520) (V := valAt 10 (fun i => 52 * i) x) (g := x 9 / 2 ^ 53)
    (y := valAt 9 (fun i => 52 * i) x + x 9 % 2 ^ 53 * 2 ^ 468 + x 9 / 2 ^ 53) (by positivity)
    (by rw [valAt_succ, emod_two_pow]; ring)
    (by have := abs_le.1 low; omega) (by have := abs_le.1 low; omega)
  have e := tenLayout_aux x (rippleIn tenWidth x (x 9 / 2 ^ 53) 10)
  rw [quo (rippleIn ..), quo, st, ← quo] at e
  unfold tenNorm
  exact Int.modEq_iff_dvd.2 ⟨rippleIn tenWidth x (x 9 / 2 ^ 53) 10, by linear_combination -e⟩

/-- STATUS: With a top digit one full carry chain is enough: what column 9 has above 53 bits goes to column 0, nine
carries follow, and limb 9 keeps the last one; it stays below `3 · 2^52`, and all sums fit 64 bits. -/
theorem tenTidy_spec {x : ℕ → ℤ} (h : ∀ i < 10, 0 ≤ x i ∧ x i ≤ 2 ^ 64 - 2 ^ 13) :
    valAt 10 (fun i => 52 * i) (tenTidy x) ≡ valAt 10 (fun i => 52 * i) x [ZMOD 2 ^ 521 - 1] ∧
    (∀ i < 9, 0 ≤ tenTidy x i ∧ tenTidy x i < 2 ^ 52) ∧ (0 ≤ tenTidy x 9 ∧ tenTidy x 9 < 3 * 2 ^ 52) ∧
    ∀ i < 9, x i + rippleIn (fun _ => 52) x (x 9 / 2 ^ 53) i < 2 ^ 64 := by
  have h9 := h 9 (by norm_num)
  have hc : 0 ≤ x 9 / 2 ^ 53 ∧ x 9 / 2 ^ 53 ≤ 2 ^ 11 := by omega
  have lo : 0 ≤ rippleIn (fun _ => 52) x (x 9 / 2 ^ 53) 9 :=
    (rippleIn_zero (w := fun _ => 52) 9).ge.trans (rippleIn_mono hc.1 fun i hi => (h i (by omega)).1)
  have hi : rippleIn (fun _ => 52) x (x 9 / 2 ^ 53) 9 ≤ 2 ^ 12 :=
    (rippleIn_mono hc.2 fun i hi => (h i (by omega)).2).trans (by decide +kernel)
  refine ⟨?_, fun i hi => ?_, ?_, fun i h' => ?_⟩
  · have := valAt_ripple (uniformLayout 52) x (x 9 / 2 ^ 53) 9
    rw [valAt_succ, valAt_congr (y := ripple (fun _ => 52) x (x 9 / 2 ^ 53))
      fun i hi => by rw [tenTidy, ite_eq_right hi.ne], valAt_succ 9]
    simp only [tenTidy, ite_true, emod_two_pow]
    exact Int.modEq_iff_dvd.2 ⟨x 9 / 2 ^ 53, by linear_combination -this⟩
  · rw [tenTidy, ite_eq_right hi.ne]; exact ripple_range (w := fun _ => 52) x _ i
  · simp only [tenTidy, ite_true]; omega
  · have hB : ∀ n < 9, rippleIn (fun _ => 52) (fun _ => 2 ^ 64 - 2 ^ 13) (2 ^ 11) n ≤ 2 ^ 12 := by
      decide +kernel
    have := (rippleIn_mono (w := fun _ => 52) hc.2 fun j hj => (h j (by omega)).2).trans (hB i h')
    have := h i (by omega)
    omega

/-- STATUS: The closed table for ten limbs with a top digit: for `U`, `V` given by ten digits of 52 bits and
top digits `d, e ≤ 2` at `2^520`, the columns with the added copies, normalised by one full carry chain, are again
nine digits and a limb below `3 · 2^52`, with the value `2 U V` modulo `2^521 - 1`. -/
theorem ten_mul {u v : ℕ → ℕ} (hu : ∀ i < 10, u i < 2 ^ 52) (hv : ∀ i < 10, v i < 2 ^ 52) {d e : ℤ}
    (hd : 0 ≤ d ∧ d ≤ 2) (he : 0 ≤ e ∧ e ≤ 2) :
    let val := valAt 10 fun i => 52 * i
    let col := fun k => tenCol u v k + d * (v k + if k = 9 then e * 2 ^ 52 else 0) + e * u k
    (∀ k < 10, 0 ≤ col k ∧ col k < 47 * 2 ^ 52) ∧
    (∀ i < 9, 0 ≤ tenTidy col i ∧ tenTidy col i < 2 ^ 52) ∧ (0 ≤ tenTidy col 9 ∧ tenTidy col 9 < 3 * 2 ^ 52) ∧
    val (tenTidy col) ≡ 2 * ((val (up u) + 2 ^ 520 * d) * (val (up v) + 2 ^ 520 * e))
      [ZMOD 2 ^ 521 - 1] := by
  intro val col
  obtain ⟨c1, c2⟩ := tenCol_spec hu hv
  have hc : ∀ k < 10, 0 ≤ col k ∧ col k < 47 * 2 ^ 52 := fun k hk => by
    have := c2 k hk; have := hu k hk; have := hv k hk
    obtain ⟨d0, d2⟩ := hd
    obtain ⟨e0, e2⟩ := he
    simp only [col]
    interval_cases d <;> interval_cases e <;> split_ifs <;> omega
  obtain ⟨t1, t2, t3, -⟩ := tenTidy_spec (x := col) fun k hk => by have := hc k hk; omega
  refine ⟨hc, t2, t3, t1.trans (Int.ModEq.trans ?_ (top_digit _ _ d e).symm)⟩
  have e1 : valAt 10 (fun i => 52 * i) (fun k => if k = 9 then e * 2 ^ 52 else 0) = 2 ^ 520 * e := by
    simp [valAt, sumTo]; ring
  simp only [col]
  rw [valAt_add, valAt_add, valAt_smul, valAt_smul, valAt_add, e1]
  exact (c1.add_right _).add_right _

/-- STATUS: A sign on one factor of a sum of products: with `D = 2^520 - 1 - A`, the complement of the
magnitude, `2 U D + U ≡ -2 U A`. -/
theorem complement_factor (U A : ℤ) :
    2 * (U * (2 ^ 520 - 1 - A)) + U ≡ -(2 * (U * A)) [ZMOD 2 ^ 521 - 1] :=
  (Int.modEq_iff_dvd.2 ⟨U, by ring⟩).symm

/-- One full carry chain from the guessed quotient is not enough: here the carry out differs from the guess. -/
example : let x : ℕ → ℤ := fun i => if i = 9 then 2 ^ 53 - 1 else if i = 8 then 2 ^ 52 else 0
    valAt 10 (fun i => 52 * i) (ripple tenWidth x (x 9 / 2 ^ 53)) = 0 ∧
    valAt 10 (fun i => 52 * i) (tenNorm x) = 1 := by decide +kernel

end NistP.Limbs
