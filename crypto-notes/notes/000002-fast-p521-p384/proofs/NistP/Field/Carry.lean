import NistP.Field.MixedRadix

/-!
# Carries, biases and their bounds

Throughout, `e` are the bit positions and `w` the widths of `L` limbs: `e 0 = 0` and
`e (i + 1) = e i + w i`. What leaves the top limb has the weight `2^(e L)`, which is `c` modulo the
modulus (`c = 1` for the mixed radices of `2^521 - 1`, `c = 2` for `t^9 = 2` with nine full limbs).
These steps are standard: see Bernstein's Curve25519 paper (PKC 2006), Chou (ePrint 2015/943) and, for
`2^521 - 1`, Granger and Scott (ePrint 2014/852).
-/
namespace NistP.Limbs
open Finset

/-- Positions `e` and widths `w` fit together. -/
structure Layout (e w : ℕ → ℕ) : Prop where
  zero : e 0 = 0
  succ : ∀ i, e (i + 1) = e i + w i

theorem mixLayout {N L : ℕ} (hL : 0 < L) : Layout (mixPos N L) (mixWidth N L) :=
  ⟨mixPos_zero hL, mixPos_succ⟩

theorem uniformLayout (w : ℕ) : Layout (fun i => w * i) (fun _ => w) :=
  ⟨rfl, fun i => by ring⟩

variable {e w : ℕ → ℕ} {L : ℕ}

theorem valAt_succ (L : ℕ) (e : ℕ → ℕ) (x : ℕ → ℤ) :
    valAt (L + 1) e x = valAt L e x + x L * 2 ^ e L := rfl

/-- STATUS: Whatever numbers `h i` are moved from limb `i` (as `h i 2^(w i)`) to limb `i + 1`, and from
the top limb, times `c`, to limb 0, the value changes by a multiple of `2^(e L) - c` only. -/
theorem valAt_move (H : Layout e w) (hL : 0 < L) (c : ℤ) (x h : ℕ → ℤ) :
    valAt L e (fun i => x i - h i * 2 ^ w i + if i = 0 then c * h (L - 1) else h (i - 1))
      = valAt L e x - h (L - 1) * (2 ^ e L - c) := by
  have key : ∀ (d : ℤ) (n : ℕ),
      valAt (n + 1) e (fun i => x i - h i * 2 ^ w i + if i = 0 then d else h (i - 1))
        = valAt (n + 1) e x - h n * 2 ^ e (n + 1) + d := by
    intro d n
    induction n with
    | zero => simp [valAt, sumTo, H.succ, H.zero]
    | succ n ih =>
      rw [valAt_succ, ih, valAt_succ (n + 1) e x, H.succ (n + 1), pow_add]
      simp; ring
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [key]; simp; ring

theorem modEq_move (H : Layout e w) (hL : 0 < L) {c m : ℤ} (hc : 2 ^ e L ≡ c [ZMOD m])
    (x h : ℕ → ℤ) :
    valAt L e (fun i => x i - h i * 2 ^ w i + if i = 0 then c * h (L - 1) else h (i - 1))
      ≡ valAt L e x [ZMOD m] := by
  rw [valAt_move H hL]
  have := (Int.ModEq.refl (valAt L e x)).sub ((hc.sub_right c).mul_left (h (L - 1)))
  simpa using this

theorem emod_two_pow (x : ℤ) (w : ℕ) : x % 2 ^ w = x - x / 2 ^ w * 2 ^ w := by
  rw [Int.emod_def]; ring

/-- STATUS: A parallel carry (mask, shift, add to the next limb, the top one times `c` to limb 0)
keeps the value modulo any `m` with `2^(e L) ≡ c`. -/
theorem parCarry_modEq (H : Layout e w) (hL : 0 < L) {c m : ℤ} (hc : 2 ^ e L ≡ c [ZMOD m])
    (x : ℕ → ℤ) : valAt L e (parCarry c L w x) ≡ valAt L e x [ZMOD m] := by
  have := modEq_move H hL hc x fun i => x i / 2 ^ w i
  rwa [show parCarry c L w x = _ from funext fun i => by rw [parCarry, emod_two_pow]]

/-- STATUS: The parallel carry with rounding to nearest, for signed limbs, keeps the value modulo any `m`
with `2^(e L) ≡ c`. -/
theorem parCarryC_modEq (H : Layout e w) (hL : 0 < L) {c m : ℤ} (hc : 2 ^ e L ≡ c [ZMOD m])
    (x : ℕ → ℤ) : valAt L e (parCarryC c L w x) ≡ valAt L e x [ZMOD m] :=
  modEq_move H hL hc x fun j => (x j + 2 ^ (w j - 1)) / 2 ^ w j

/-- STATUS: A full carry chain keeps the value exactly, with the carry out at weight `2^(e L)`. -/
theorem valAt_ripple (H : Layout e w) (x : ℕ → ℤ) (c₀ : ℤ) (L : ℕ) :
    valAt L e (ripple w x c₀) + rippleIn w x c₀ L * 2 ^ e L = valAt L e x + c₀ := by
  induction L with
  | zero => simp [valAt, sumTo, rippleIn, H.zero]
  | succ n ih =>
    rw [valAt_succ, valAt_succ, ripple, rippleIn, emod_two_pow, H.succ, pow_add]
    linear_combination ih

theorem ripple_range (x : ℕ → ℤ) (c₀ : ℤ) (i : ℕ) :
    0 ≤ ripple w x c₀ i ∧ ripple w x c₀ i < 2 ^ w i :=
  ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- STATUS: The usual end of a multiplication (full carry chain, carry out times `c` into limb 0, one more carry into
limb 1) keeps the value modulo any `m` with `2^(e L) ≡ c`. -/
theorem closeCarry_modEq (H : Layout e w) (hL : 2 ≤ L) {c m : ℤ} (hc : 2 ^ e L ≡ c [ZMOD m])
    (x : ℕ → ℤ) : valAt L e (closeCarry c L w x) ≡ valAt L e x [ZMOD m] := by
  have key : ∀ n, valAt (n + 2) e (closeCarry c L w x)
      = valAt (n + 2) e (ripple w x 0) + c * rippleIn w x 0 L := by
    intro n
    induction n with
    | zero =>
      simp only [valAt, sumTo, closeCarry, emod_two_pow, H.succ 0, H.zero, zero_add]
      simp; ring
    | succ n ih => rw [valAt_succ, ih, valAt_succ (n + 2)]; simp [closeCarry]; ring
  obtain ⟨n, hn⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  have h1 := key n
  rw [← hn] at h1
  have h2 := valAt_ripple H x 0 L
  rw [h1, ← add_zero (valAt L e x), ← h2, mul_comm c]
  exact (hc.symm.mul_left _).add_left _

/-! ## Bounds -/

theorem ediv_two_pow_mono {x y : ℤ} (h : x ≤ y) (w : ℕ) : x / 2 ^ w ≤ y / 2 ^ w :=
  Int.ediv_le_ediv (by positivity) h

/-- STATUS: After a parallel carry of limbs in `[A i, B i]`, limb `i` lies between the least carry
into it and `2^(w i) - 1` plus the greatest. -/
theorem parCarry_bound (hL : 0 < L) {c : ℤ} (hc : 0 ≤ c) {x A B : ℕ → ℤ}
    (h : ∀ i < L, A i ≤ x i ∧ x i ≤ B i) {i : ℕ} (hi : i < L) :
    parCarryLo c L w A i ≤ parCarry c L w x i ∧ parCarry c L w x i ≤ parCarryHi c L w B i := by
  have h1 : 0 ≤ x i % 2 ^ w i := Int.emod_nonneg _ (by positivity)
  have h2 : x i % 2 ^ w i < 2 ^ w i := Int.emod_lt_of_pos _ (by positivity)
  unfold parCarry parCarryLo parCarryHi
  split_ifs with h0
  · have := h (L - 1) (by omega)
    have a := mul_le_mul_of_nonneg_left (ediv_two_pow_mono this.1 (w (L - 1))) hc
    have b := mul_le_mul_of_nonneg_left (ediv_two_pow_mono this.2 (w (L - 1))) hc
    constructor <;> linarith
  · have := h (i - 1) (by omega)
    have a := ediv_two_pow_mono this.1 (w (i - 1))
    have b := ediv_two_pow_mono this.2 (w (i - 1))
    constructor <;> linarith

theorem round_rem {w : ℕ} (hw : 0 < w) (x : ℤ) :
    -2 ^ (w - 1) ≤ x - (x + 2 ^ (w - 1)) / 2 ^ w * 2 ^ w ∧
      x - (x + 2 ^ (w - 1)) / 2 ^ w * 2 ^ w < 2 ^ (w - 1) := by
  have h1 : 0 ≤ (x + 2 ^ (w - 1)) % 2 ^ w := Int.emod_nonneg _ (by positivity)
  have h2 : (x + 2 ^ (w - 1)) % 2 ^ w < 2 ^ w := Int.emod_lt_of_pos _ (by positivity)
  rw [emod_two_pow] at h1 h2
  have h3 : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    simp [pow_succ]; ring
  constructor <;> linarith

theorem abs_round_le {w : ℕ} (hw : 0 < w) {x B : ℤ} (h : |x| ≤ B) :
    |(x + 2 ^ (w - 1)) / 2 ^ w| ≤ (B + 2 ^ (w - 1)) / 2 ^ w := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine abs_le.2 ⟨?_, ediv_two_pow_mono (by linarith) w⟩
  have a := round_rem hw x
  have b := round_rem hw B
  have h3 : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    simp [pow_succ]; ring
  by_contra hn
  have hp : (0 : ℤ) < 2 ^ w := by positivity
  have : ((x + 2 ^ (w - 1)) / 2 ^ w + (B + 2 ^ (w - 1)) / 2 ^ w) * 2 ^ w ≤ -1 * 2 ^ w :=
    mul_le_mul_of_nonneg_right (by omega) hp.le
  linarith

/-- STATUS: After a rounding parallel carry of limbs with `|x i| ≤ B i`, limb `i` is at most
`2^(w i - 1)` plus the rounded carry of `B (i - 1)` in size. -/
theorem parCarryC_bound (hL : 0 < L) (hw : ∀ i < L, 0 < w i) {c : ℤ} (hc : 0 ≤ c) {x B : ℕ → ℤ}
    (h : ∀ i < L, |x i| ≤ B i) {i : ℕ} (hi : i < L) :
    |parCarryC c L w x i| ≤ parCarryCHi c L w B i := by
  have h1 := round_rem (hw i hi) (x i)
  unfold parCarryC parCarryCHi
  refine (abs_add_le _ _).trans (add_le_add (abs_le.2 ⟨h1.1, h1.2.le⟩) ?_)
  split_ifs with h0
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_round_le (hw _ (by omega)) (h _ (by omega))) hc
  · exact abs_round_le (hw _ (by omega)) (h _ (by omega))

/-- The carries of a full carry chain are monotone, so running the chain on bounds gives bounds. -/
theorem rippleIn_mono {x y : ℕ → ℤ} {c d : ℤ} (hc : c ≤ d) {n : ℕ} (h : ∀ i < n, x i ≤ y i) :
    rippleIn w x c n ≤ rippleIn w y d n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact ediv_two_pow_mono (add_le_add (h n (by omega)) (ih fun i hi => h i (by omega))) _

theorem rippleIn_zero (n : ℕ) : rippleIn w (fun _ => 0) 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rippleIn, ih]

theorem rippleIn_nonneg {x : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, 0 ≤ x i) : 0 ≤ rippleIn w x 0 n :=
  (rippleIn_zero (w := w) n).ge.trans (rippleIn_mono le_rfl h)

/-- STATUS: After the usual end of a multiplication on columns in `[0, B i]`, all limbs are below
`2^(w i)` but limb 1, which exceeds it by at most the carry computed on the bounds; every sum
of the carry chain is at most the same sum formed on the bounds, and the sum in limb 0 is at most `2^(w 0) - 1`
plus `c` times the carry out computed on the bounds. -/
theorem closeCarry_bound {c : ℤ} (hc : 0 ≤ c) {x B : ℕ → ℤ}
    (h : ∀ i < L, 0 ≤ x i ∧ x i ≤ B i) (i : ℕ) :
    (0 ≤ closeCarry c L w x i ∧ closeCarry c L w x i ≤ closeCarryHi c L w B i) ∧
    (i < L → x i + rippleIn w x 0 i ≤ B i + rippleIn w B 0 i) ∧
    ripple w x 0 0 + c * rippleIn w x 0 L ≤ 2 ^ w 0 - 1 + c * rippleIn w B 0 L := by
  have r0 := ripple_range (w := w) x 0 0
  have r1 := ripple_range (w := w) x 0 1
  have ri := ripple_range (w := w) x 0 i
  have a := mul_nonneg hc (rippleIn_nonneg (w := w) fun i hi => (h i hi).1)
  have b := mul_le_mul_of_nonneg_left
    (rippleIn_mono (w := w) (le_refl 0) fun i hi => (h i hi).2) hc
  refine ⟨?_, fun hi => add_le_add (h i hi).2
    (rippleIn_mono le_rfl fun j hj => (h j (by omega)).2), by linarith⟩
  unfold closeCarry closeCarryHi
  dsimp only
  split_ifs with h0 h1
  · subst h0
    exact ⟨Int.emod_nonneg _ (by positivity),
      Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ (by positivity))⟩
  · have c1 := ediv_two_pow_mono
      (show ripple w x 0 0 + c * rippleIn w x 0 L ≤ 2 ^ w 0 - 1 + c * rippleIn w B 0 L by linarith) (w 0)
    have c2 : 0 ≤ (ripple w x 0 0 + c * rippleIn w x 0 L) / 2 ^ w 0 :=
      Int.ediv_nonneg (by linarith) (by positivity)
    constructor <;> linarith
  · constructor <;> linarith

/-! ## Subtraction without borrows -/

/-- Limbs that are all ones have the value `2^(e L) - 1`; for the mixed radices that is `p`. -/
theorem valAt_ones (H : Layout e w) (L : ℕ) : valAt L e (fun i => 2 ^ w i - 1) = 2 ^ e L - 1 := by
  induction L with
  | zero => simp [valAt, sumTo, H.zero]
  | succ n ih => rw [valAt_succ, ih, H.succ, pow_add]; ring

/-- STATUS: Subtraction on unsigned limbs: if the limbs `P` have a value divisible by `m` and bound
the subtrahend, then `x + P - y` limb by limb is `x - y` modulo `m`, with no negative limb. -/
theorem sub_bias {m : ℤ} {P x y X : ℕ → ℤ} (hP : valAt L e P ≡ 0 [ZMOD m])
    (hx : ∀ i < L, 0 ≤ x i ∧ x i ≤ X i) (hy : ∀ i < L, 0 ≤ y i ∧ y i ≤ P i) :
    valAt L e (fun i => x i + P i - y i) ≡ valAt L e x - valAt L e y [ZMOD m] ∧
    ∀ i < L, 0 ≤ x i + P i - y i ∧ x i + P i - y i ≤ X i + P i := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [valAt_sub, valAt_add]
    simpa using (hP.add_left (valAt L e x)).sub_right (valAt L e y)
  · have := hx i hi; have := hy i hi; constructor <;> linarith

/-- STATUS: For `2^N - 1` in a mixed radix, `k (2^(w i) - 1)` are the limbs of `k p`; in particular
complementing every limb negates. -/
theorem mix_bias {N : ℕ} (hL : 0 < L) (k : ℤ) (y : ℕ → ℤ) :
    mixVal N L (fun i => k * (2 ^ mixWidth N L i - 1)) = k * (2 ^ N - 1) ∧
    mixVal N L (fun i => k * (2 ^ mixWidth N L i - 1) - y i) ≡ -mixVal N L y [ZMOD 2 ^ N - 1] := by
  have h : mixVal N L (fun i => k * (2 ^ mixWidth N L i - 1)) = k * (2 ^ N - 1) := by
    rw [mixVal, valAt_smul, valAt_ones (mixLayout hL), mixPos_top hL]
  refine ⟨h, ?_⟩
  rw [mixVal, valAt_sub, ← mixVal, h, ← mixVal]
  exact (Int.modEq_iff_dvd.2 ⟨-k, by ring⟩)

/-- STATUS: Biasing limbs (making them larger without changing the residue): adding `G i 2^(w i) - G (i - 1)` to limb `i` (cyclically) leaves the value
modulo `2^N - 1` as it is, for any numbers `G`. -/
theorem mix_raise {N : ℕ} (hL : 0 < L) (G x : ℕ → ℤ) :
    mixVal N L (fun i => x i + (G i * 2 ^ mixWidth N L i - G (if i = 0 then L - 1 else i - 1)))
      ≡ mixVal N L x [ZMOD 2 ^ N - 1] := by
  have hc : (2 : ℤ) ^ mixPos N L L ≡ 1 [ZMOD 2 ^ N - 1] := by
    rw [mixPos_top hL]; exact (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  have := modEq_move (mixLayout hL) hL hc x fun i => -G i
  rw [mixVal, valAt_congr (y := fun i => x i - -G i * 2 ^ mixWidth N L i
    + if i = 0 then 1 * -G (L - 1) else -G (i - 1)) fun i _ => by split_ifs <;> ring]
  exact this

theorem mix_wrap {N : ℕ} (hL : 0 < L) : (2 : ℤ) ^ mixPos N L L ≡ 1 [ZMOD 2 ^ N - 1] := by
  rw [mixPos_top hL]; exact (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)

example : toList 3 (parCarry 1 3 (mixWidth 7 3) (ofList [21, 9, 14])) = [8, 3, 4] := by decide
example : toList 3 (closeCarry 1 3 (mixWidth 7 3) (ofList [21, 9, 14])) = [1, 4, 0] := by decide

end NistP.Limbs
