import NistP.Field.Variants
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# More closed tables and layouts for `2^521 - 1`
-/
namespace NistP.Limbs
open Finset

set_option exponentiation.threshold 1100

variable {N L : ℕ}

/-! ## From nine limbs to canonical words -/

/-- STATUS: Nine limbs, each any 64-bit word less a small margin: after one fold and one full carry chain the limbs
don't overlap and their value `v` is congruent and below `2p`; `v + 1 - 2^521` if that is not negative,
else `v`, is the canonical residue. -/
theorem tidy9_spec {x : ℕ → ℤ} (h : ∀ i < 9, 0 ≤ x i ∧ x i ≤ 2 ^ 64 - 2 ^ 8) :
    let v := valAt 9 (fun i => 58 * i) (tidy9 x)
    (∀ i < 8, 0 ≤ tidy9 x i ∧ tidy9 x i < 2 ^ 58) ∧ (0 ≤ tidy9 x 8 ∧ tidy9 x 8 < 2 ^ 57 + 2 ^ 6) ∧
    (∀ i < 8, x i + rippleIn (fun _ => 58) x (x 8 / 2 ^ 57) i < 2 ^ 64) ∧
    (if 2 ^ 521 ≤ v + 1 then v + 1 - 2 ^ 521 else v)
      = valAt 9 (fun i => 58 * i) x % (2 ^ 521 - 1) := by
  intro v
  have h8 := h 8 (by norm_num)
  have hc : 0 ≤ x 8 / 2 ^ 57 ∧ x 8 / 2 ^ 57 ≤ 127 := by omega
  have lo : ∀ n ≤ 8, 0 ≤ rippleIn (fun _ => 58) x (x 8 / 2 ^ 57) n := fun n hn =>
    (rippleIn_zero (w := fun _ => 58) n).ge.trans (rippleIn_mono hc.1 fun i hi => (h i (by omega)).1)
  have hi : ∀ n ≤ 8, rippleIn (fun _ => 58) x (x 8 / 2 ^ 57) n
      ≤ rippleIn (fun _ => 58) (fun _ => 2 ^ 64 - 2 ^ 8) 127 n := fun n hn =>
    rippleIn_mono hc.2 fun i hi => (h i (by omega)).2
  have hB : ∀ n ≤ 8, rippleIn (fun _ => 58) (fun _ => 2 ^ 64 - 2 ^ 8) 127 n ≤ if n = 0 then 127 else 63 := by
    decide +kernel
  have hv : v = valAt 8 (fun i => 58 * i) x + x 8 / 2 ^ 57 + x 8 % 2 ^ 57 * 2 ^ 464 := by
    have := valAt_ripple (uniformLayout 58) x (x 8 / 2 ^ 57) 8
    simp only [v]
    rw [valAt_succ, valAt_congr (y := ripple (fun _ => 58) x (x 8 / 2 ^ 57))
      fun i hi => by simp [tidy9, hi.ne]]
    simp only [tidy9, ite_true]
    linear_combination this
  have a := valAt_mono (L := 8) (e := fun i => 58 * i) (x := fun _ => 0) fun i hi => (h i (by omega)).1
  have b := valAt_mono (L := 8) (e := fun i => 58 * i) (y := fun _ => 2 ^ 64 - 2 ^ 8)
    fun i hi => (h i (by omega)).2
  have a' : valAt 8 (fun i => 58 * i) (fun _ => 0) = 0 := by decide +kernel
  have b' : valAt 8 (fun i => 58 * i) (fun _ => 2 ^ 64 - 2 ^ 8) < 2 ^ 471 := by decide +kernel
  refine ⟨fun i hi => ?_, ?_, fun i h' => ?_, ?_⟩
  · rw [tidy9, ite_eq_right hi.ne]; exact ripple_range (w := fun _ => 58) x (x 8 / 2 ^ 57) i
  · have := lo 8 le_rfl; have := hi 8 le_rfl; have := hB 8 le_rfl
    simp only [tidy9, ite_true]; omega
  · have := hi i (by omega); have := hB i (by omega); have := h i (by omega)
    split_ifs at * <;> omega
  · rw [valAt_succ]
    split_ifs <;> omega

/-- STATUS: Limbs that don't overlap are packed into nine words at `64 i` by shifts, with the same value
(that they are words is `pack9_range`). -/
theorem pack9_spec {y : ℕ → ℤ} (h : ∀ i < 8, 0 ≤ y i ∧ y i < 2 ^ 58) :
    valAt 9 (fun i => 64 * i) (pack9 y) = valAt 9 (fun i => 58 * i) y := by
  have step : ∀ n ≤ 8, valAt n (fun i => 64 * i) (pack9 y) + y n / 2 ^ (6 * n) * 2 ^ (64 * n)
      = valAt (n + 1) (fun i => 58 * i) y := by
    intro n hn
    induction n with
    | zero => simp [valAt, sumTo]
    | succ n ih =>
      rw [valAt_succ, valAt_succ (n + 1), ← ih (by omega)]
      have := h n (by omega)
      have key : pack9 y n + y (n + 1) / 2 ^ (6 * (n + 1)) * 2 ^ 64
          = y n / 2 ^ (6 * n) + y (n + 1) * 2 ^ (58 - 6 * n) := by
        have hn' : n < 8 := by omega
        interval_cases n <;> simp [pack9] <;> omega
      have e1 : (2 : ℤ) ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [← pow_add]; congr 1; ring
      have e2 : (2 : ℤ) ^ (58 * (n + 1)) = 2 ^ (58 - 6 * n) * 2 ^ (64 * n) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, e2]
      linear_combination 2 ^ (64 * n) * key
  rw [← step 8 le_rfl, valAt_succ]; rfl

/-- The packed words are words, and the two parts of each don't overlap, so the sum is a bitwise or. -/
theorem pack9_range {y : ℕ → ℤ} (h : ∀ i < 8, 0 ≤ y i ∧ y i < 2 ^ 58) (h8 : 0 ≤ y 8 ∧ y 8 < 2 ^ 64)
    {i : ℕ} (hi : i < 9) :
    (0 ≤ pack9 y i ∧ pack9 y i < 2 ^ 64) ∧ (i < 8 → y i / 2 ^ (6 * i) < 2 ^ (58 - 6 * i)) := by
  rcases Nat.lt_or_ge i 8 with h' | h'
  · have := h i h'
    interval_cases i <;> simp [pack9] <;> omega
  · obtain rfl : i = 8 := by omega
    simp [pack9]; omega

/-! ## Nine words in halves, for 32-bit multipliers -/

/-- STATUS: Carrying a product of half limbs in one step keeps the value modulo `2^N - 1`. -/
theorem halvesClose_modEq (hL : 0 < L) {h : ℕ}
    (hw : ∀ i < L, h ≤ mixWidth N L i ∧ mixWidth N L i ≤ 2 * h) (E X O : ℕ → ℤ) :
    mixVal N L (halvesClose N L h E X O)
      ≡ mixVal N L (fun k => E k + 2 ^ h * X k + (2 ^ h) ^ 2 * O k) [ZMOD 2 ^ N - 1] := by
  let w := mixWidth N L
  let prev := fun j => if j = 0 then L - 1 else j - 1
  let t := fun j => E j + X j % 2 ^ (w j - h) * 2 ^ h + O (prev j) * 2 ^ (2 * h - w (prev j))
  have := modEq_move (mixLayout (N := N) hL) hL (mix_wrap hL)
    (fun k => E k + 2 ^ h * X k + (2 ^ h) ^ 2 * O k)
    fun j => O j * 2 ^ (2 * h - w j) + X j / 2 ^ (w j - h) + t j / 2 ^ w j
  unfold mixVal
  refine (valAt_congr fun i hi => ?_) ▸ this
  have e1 : (2 : ℤ) ^ w i = 2 ^ (w i - h) * 2 ^ h := by
    rw [← pow_add, Nat.sub_add_cancel (hw i hi).1]
  have e2 : ((2 : ℤ) ^ h) ^ 2 = 2 ^ (2 * h - w i) * 2 ^ w i := by
    rw [← pow_add, Nat.sub_add_cancel (hw i hi).2, ← pow_mul, mul_comm]
  have e3 : halvesClose N L h E X O i = t i - t i / 2 ^ w i * 2 ^ w i
      + t (prev i) / 2 ^ w (prev i) + X (prev i) / 2 ^ (w (prev i) - h) := by
    rw [← emod_two_pow]; rfl
  have e4 : t i = E i + (X i - X i / 2 ^ (w i - h) * 2 ^ (w i - h)) * 2 ^ h
      + O (prev i) * 2 ^ (2 * h - w (prev i)) := by rw [← emod_two_pow]
  have e5 : (if i = 0 then
        1 * (O (L - 1) * 2 ^ (2 * h - w (L - 1)) + X (L - 1) / 2 ^ (w (L - 1) - h) + t (L - 1) / 2 ^ w (L - 1))
      else O (i - 1) * 2 ^ (2 * h - w (i - 1)) + X (i - 1) / 2 ^ (w (i - 1) - h) + t (i - 1) / 2 ^ w (i - 1))
      = O (prev i) * 2 ^ (2 * h - w (prev i)) + X (prev i) / 2 ^ (w (prev i) - h)
        + t (prev i) / 2 ^ w (prev i) := by simp only [prev]; split_ifs <;> simp
  rw [e3, e5, e2]
  linear_combination -e4 - X i / 2 ^ (w i - h) * e1

/-- The unit for words in halves: `2^w + 2^35`. -/
def unitH (i : ℕ) : ℤ := 2 ^ mixWidth 521 9 i + 2 ^ 35

/-- STATUS: Nine words of 58 bits in halves of 29: for factors of one unit (`2^w + 2^35`) and of up to
two units, doubled sums of halves fit 32 bits; the cross terms `X` and the sums of low and high columns
before the carry lie in `[0, 2^64)`; one carry returns one unit with the right value. The columns of the
sums of halves, from which `X` is taken, may pass 64 bits and are computed modulo `2^64`. -/
theorem halves_nine {a b : ℕ → ℤ} (ha : Mag 9 unitH 1 a) (hb : Mag 9 unitH 2 b) :
    let a₀ := fun i => a i % 2 ^ 29
    let a₁ := fun i => a i / 2 ^ 29
    let b₀ := fun i => b i % 2 ^ 29
    let b₁ := fun i => b i / 2 ^ 29
    let E := mixMul 521 9 a₀ b₀
    let O := mixMul 521 9 a₁ b₁
    let X := fun k => mixMul 521 9 (fun i => a₀ i + a₁ i) (fun i => b₀ i + b₁ i) k - E k - O k
    let r := halvesClose 521 9 29 E X O
    (∀ i < 9, 2 * (a₀ i + a₁ i) < 2 ^ 32 ∧ 2 * (b₀ i + b₁ i) < 2 ^ 32) ∧
    (∀ k < 9, 0 ≤ X k ∧ X k < 2 ^ 64 ∧ 0 ≤ E k ∧ 0 ≤ O k ∧
      E k + 2 ^ 58 + (if k = 0 then 2 * O 8 else O (k - 1)) < 2 ^ 64) ∧
    Mag 9 unitH 1 r ∧ mixVal 521 9 r ≡ mixVal 521 9 a * mixVal 521 9 b [ZMOD 2 ^ 521 - 1] := by
  intro a₀ a₁ b₀ b₁ E O X r
  have hX : ∀ k, X k = mixMul 521 9 a₀ b₁ k + mixMul 521 9 a₁ b₀ k := fun k => by
    simp only [X, E, O, mixMul, sumTo_eq, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hu : ∀ i < 9, unitH i / 2 ^ 29 * 2 ^ 29 = unitH i ∧ unitH i ≤ 2 ^ 58 + 2 ^ 35 := by
    decide +kernel
  let l : ℕ → ℤ := fun _ => 2 ^ 29 - 1
  let u : ℕ → ℤ := fun i => unitH i / 2 ^ 29
  let u2 : ℕ → ℤ := fun i => 2 * (unitH i / 2 ^ 29)
  have h0 : ∀ i < 9, (0 ≤ a₀ i ∧ a₀ i ≤ l i) ∧ (0 ≤ b₀ i ∧ b₀ i ≤ l i) ∧ (0 ≤ a₁ i ∧ a₁ i ≤ u i) ∧
      0 ≤ b₁ i ∧ b₁ i ≤ u2 i := fun i hi => by
    have := ha i hi; have := hb i hi; have := hu i hi
    simp only [a₀, a₁, b₀, b₁, l, u, u2]; omega
  have bd : ∀ {x y X Y : ℕ → ℤ}, (∀ i < 9, 0 ≤ x i ∧ x i ≤ X i) → (∀ i < 9, 0 ≤ y i ∧ y i ≤ Y i) →
      ∀ k, 0 ≤ mixMul 521 9 x y k ∧ mixMul 521 9 x y k ≤ mixMul 521 9 X Y k := fun hx hy k =>
    ⟨mixMul_nonneg (fun i hi => (hx i hi).1) (fun i hi => (hy i hi).1) k,
      (le_abs_self _).trans (abs_mixMul_le (fun i hi => (abs_of_nonneg (hx i hi).1).trans_le (hx i hi).2)
        (fun i hi => (abs_of_nonneg (hy i hi).1).trans_le (hy i hi).2) k)⟩
  have tE : ∀ k < 9, mixMul 521 9 l l k ≤ 136 * 2 ^ 55 ∧
      mixMul 521 9 u u2 k ≤ (if k = 8 then 129 else 241) * 2 ^ 55 ∧
      mixMul 521 9 l u2 k + mixMul 521 9 u l k ≤ (if k = 8 then 205 else 385) * 2 ^ 55 := by
    decide +kernel
  have hE : ∀ k < 9, (0 ≤ E k ∧ E k ≤ 136 * 2 ^ 55) ∧
      (0 ≤ O k ∧ O k ≤ (if k = 8 then 129 else 241) * 2 ^ 55) ∧
      0 ≤ X k ∧ X k ≤ (if k = 8 then 205 else 385) * 2 ^ 55 := fun k hk => by
    have e1 := bd (fun i hi => (h0 i hi).1) (fun i hi => (h0 i hi).2.1) k
    have e2 := bd (fun i hi => (h0 i hi).2.2.1) (fun i hi => (h0 i hi).2.2.2) k
    have e3 := bd (fun i hi => (h0 i hi).1) (fun i hi => (h0 i hi).2.2.2) k
    have e4 := bd (fun i hi => (h0 i hi).2.2.1) (fun i hi => (h0 i hi).2.1) k
    have := tE k hk
    rw [hX]
    simp only [E, O]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have w : ∀ i < 9, mixWidth 521 9 i = if i = 8 then 57 else 58 := by decide
  refine ⟨fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have := h0 i hi; have := hu i hi; simp only [l, u, u2] at *; omega
  · have := hE k hk; have := hE 8 (by norm_num); have := hE (k - 1) (by omega)
    split_ifs at * <;> omega
  · have e0 := hE 0 (by norm_num); have e1 := hE 1 (by norm_num); have e2 := hE 2 (by norm_num)
    have e3 := hE 3 (by norm_num); have e4 := hE 4 (by norm_num); have e5 := hE 5 (by norm_num)
    have e6 := hE 6 (by norm_num); have e7 := hE 7 (by norm_num); have e8 := hE 8 (by norm_num)
    simp only [r]
    clear_value E O X
    clear hE bd tE h0 hX hu ha hb
    interval_cases k <;> simp [halvesClose, unitH, w] at * <;> omega
  · refine (halvesClose_modEq (by norm_num) (by decide) E X O).trans ?_
    have := mixVal_mixMul (N := 521) (L := 9) a b
    rwa [show mixMul 521 9 a b = fun k => E k + 2 ^ 29 * X k + (2 ^ 29) ^ 2 * O k from funext fun k => by
      rw [← mixMul_halves]
      congr 1 <;> ext i <;> simp only [a₀, a₁, b₀, b₁] <;> omega] at this

/-! ## Eleven limbs -/

/-- STATUS: One element of eleven limbs in three four-lane vectors: broadcast limbs times windows of four
neighbouring limbs give the product in `ℤ[t]/(t^11 - 2)`. -/
theorem laneMul11_eq (a b : ℕ → ℤ) {v l : ℕ} (h : 4 * v + l ≤ 10) :
    laneMul11 a b v l = wrapMul 2 11 b a (10 - 4 * v - l) := by
  rw [wrapMul_eq_toep]
  simp only [laneMul11, toep, window11, wrapDiag, sumTo_eq]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_comm, show ((10 - 4 * v - l : ℕ) : ℤ) - f = 10 - 4 * v - f - l by omega]; rfl

/-- The raise, in units of the limbs' widths, by position: 6 for 48 bits, 9 for 47, 12 for the last. -/
def raise11 (i : ℕ) : ℤ := if i = 10 then 12 else if mixWidth 521 11 i = 48 then 6 else 9

/-- STATUS: Raised limbs for the two-way Toeplitz product of eleven limbs: after adding a fixed vector of
value 0 modulo `p` (`mix_raise`), a factor with limbs below `2^w + 2^13` has only non-negative differences `T d - T (d + 6)` of diagonals, and its doubled
limbs still fit 52 bits. Limb `8 f mod 11` is the coefficient of `t^f`. -/
theorem raise11_spec {x : ℕ → ℤ} (h : ∀ i < 11, 0 ≤ x i ∧ x i < 2 ^ mixWidth 521 11 i + 2 ^ 13) :
    let y := fun i => x i + (raise11 i * 2 ^ mixWidth 521 11 i - raise11 (if i = 0 then 10 else i - 1))
    let T := wrapDiag 2 11 fun f => y (8 * f % 11)
    mixVal 521 11 y ≡ mixVal 521 11 x [ZMOD 2 ^ 521 - 1] ∧
    (∀ d : ℤ, -10 ≤ d → d ≤ 4 → T (d + 6) ≤ T d) ∧ ∀ d : ℤ, -10 ≤ d → d ≤ 10 → 0 ≤ T d ∧ T d < 2 ^ 52 := by
  have w : ∀ i < 11, mixWidth 521 11 i = if i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 8 then 48 else 47 := by decide
  have e0 := h 0 (by norm_num); have e1 := h 1 (by norm_num); have e2 := h 2 (by norm_num)
  have e3 := h 3 (by norm_num); have e4 := h 4 (by norm_num); have e5 := h 5 (by norm_num)
  have e6 := h 6 (by norm_num); have e7 := h 7 (by norm_num); have e8 := h 8 (by norm_num)
  have e9 := h 9 (by norm_num); have e10 := h 10 (by norm_num)
  clear h
  refine ⟨mix_raise (by norm_num) raise11 x, fun d h1 h2 => ?_, fun d h1 h2 => ?_⟩ <;>
    interval_cases d <;> simp [wrapDiag, raise11, w] at * <;> omega

/-- The raise for two levels, by position; in the order of the powers of `t` it is
4, 3, 2, 1, 1, 0, 1, 1, 0, 0, 0. -/
def raise11' (i : ℕ) : ℤ := [4, 3, 2, 1, 1, 0, 1, 1, 0, 0, 0].getD (7 * i % 11) 0

/-- STATUS: Raised limbs for two levels of two-way cuts (11 = 6 + 5, then 3 + 3 and 3 + 2) with the
differences on the vector's side: all limbs lie in `[0, 2^52)` and all differences, and their differences,
are non-negative, if the coefficients of `t^9` and `t^10` lie in `[2, 2^w + 2^12]` and the others in
`[2^13, 2^w + 2^15]`. (The lower bounds come from a bias added before the carry; `twoCuts_table` shows
that the product meets bounds of this kind.) -/
theorem raise11'_spec {x : ℕ → ℤ}
    (h : ∀ f < 11, (if f < 9 then 2 ^ 13 else 2) ≤ x (8 * f % 11) ∧
      x (8 * f % 11) ≤ 2 ^ mixWidth 521 11 (8 * f % 11) + if f < 9 then 2 ^ 15 else 2 ^ 12) :
    let y := fun i => x i + (raise11' i * 2 ^ mixWidth 521 11 i - raise11' (if i = 0 then 10 else i - 1))
    let a := fun f => if f < 11 then y (8 * f % 11) else 0
    mixVal 521 11 y ≡ mixVal 521 11 x [ZMOD 2 ^ 521 - 1] ∧ (∀ f < 12, 0 ≤ a f ∧ a f < 2 ^ 52) ∧
    (∀ f < 6, a (f + 6) ≤ a f) ∧
    ∀ f < 3, a (f + 3) ≤ a f ∧ a (f + 9) ≤ a (f + 6) ∧ a (f + 3) - a (f + 9) ≤ a f - a (f + 6) := by
  have w : ∀ i < 11, mixWidth 521 11 i = if i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 8 then 48 else 47 := by decide
  have e0 := h 0 (by norm_num); have e1 := h 1 (by norm_num); have e2 := h 2 (by norm_num)
  have e3 := h 3 (by norm_num); have e4 := h 4 (by norm_num); have e5 := h 5 (by norm_num)
  have e6 := h 6 (by norm_num); have e7 := h 7 (by norm_num); have e8 := h 8 (by norm_num)
  have e9 := h 9 (by norm_num); have e10 := h 10 (by norm_num)
  clear h
  refine ⟨mix_raise (by norm_num) raise11' x, fun f h1 => ?_, fun f h1 => ?_, fun f h1 => ?_⟩ <;>
    interval_cases f <;> simp [raise11', w] at * <;> omega

/-- STATUS: `t^L - 2` is irreducible over the integers (Eisenstein's criterion at 2), so a product in
this ring cannot be split into smaller ones by the Chinese remainder theorem over the integers. -/
theorem irreducible_X_pow_sub_two (hL : 0 < L) :
    Irreducible (Polynomial.X ^ L - Polynomial.C 2 : Polynomial ℤ) := by
  have hm : (Polynomial.X ^ L - Polynomial.C 2 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 2 hL.ne'
  have hd : (Polynomial.X ^ L - Polynomial.C 2 : Polynomial ℤ).natDegree = L :=
    Polynomial.natDegree_X_pow_sub_C
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  refine (hm.isEisensteinAt_of_mem_of_notMem hp.ne_top (fun {n} hn => ?_) ?_).irreducible hp
    hm.isPrimitive (by omega)
  · rw [hd] at hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, Ideal.mem_span_singleton]
    split_ifs <;> omega
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    split_ifs <;> omega

end NistP.Limbs
