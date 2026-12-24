import NistP.Field.Fma
import NistP.Field.Products
import NistP.Spec.Params

/-!
# P-384 in eight doubles of 48 bits

Products of limbs are split by fused multiply-adds, the two parts are read as 64-bit words and
summed by integer additions, and the reduction is done on integers.

What is modelled: the operands are integers taken as exact doubles; the sums of words are taken in `ℤ`
with their constants removed (the raw sums pass 64 bits and are computed modulo `2^64`; the sums without
constants fit); the conversion of the resulting limbs back to doubles is not modelled.
-/
namespace NistP.Limbs
set_option exponentiation.threshold 800

/-- STATUS: from doubles to words. A chain of `n` integer products starts at `1.5 · 2^(52+g)` with the
low part `1.5 · 2^52`, in round to nearest, `∑ |P| + n 2^(g-1) ≤ 2^(51+g)` and `n 2^(g-1) ≤ 2^51`. If
`wh`, `wl` are the words of the two results, then `∑ P = 2^g (wh - BH) + (wl - BL)` as integers,
where `BH`, `BL` are the words of the two constants, and `|wl - BL| ≤ n 2^(g-1)`. -/
theorem chain_words {rnd : ℚ → ℚ} (hr : Nearest rnd) (g : ℕ) (Ps : List ℤ)
    (hsum : ((Ps.map (|·|)).sum : ℚ) + Ps.length * (2 ^ g / 2) ≤ 2 ^ 51 * 2 ^ g)
    (hroom : Ps.length * ((2 : ℚ) ^ g / 2) ≤ 2 ^ 51) {wh wl : ℕ}
    (hh : decodeNormal wh = (fmaChain rnd (3 * 2 ^ 51 * 2 ^ g) (3 * 2 ^ 51) (Ps.map (↑))).1)
    (hl : decodeNormal wl = (fmaChain rnd (3 * 2 ^ 51 * 2 ^ g) (3 * 2 ^ 51) (Ps.map (↑))).2) :
    Ps.sum = 2 ^ g * (wh - (0x4338000000000000 + g * 2 ^ 52 : ℤ)) + (wl - 0x4338000000000000 : ℤ) ∧
    |((wl - 0x4338000000000000 : ℤ) : ℚ)| ≤ Ps.length * (2 ^ g / 2) := by
  have hu : (0 : ℚ) < 2 ^ g := by positivity
  have ea : ((Ps.map ((↑) : ℤ → ℚ)).map (|·|)).sum = ((Ps.map (|·|)).sum : ℤ) := by
    push_cast; simp [List.map_map, Function.comp_def]
  have es : (Ps.map ((↑) : ℤ → ℚ)).sum = (Ps.sum : ℤ) := by push_cast; rfl
  have n0 : (0 : ℚ) ≤ Ps.length * (2 ^ g / 2) := by positivity
  obtain ⟨t1, ⟨kh, t2⟩, ⟨kl, t3⟩, t4⟩ := fmaChain_spec hr.faithful (f := 0) (g := g) (by omega)
    (T := 2 ^ 53 * 2 ^ (g : ℤ)) (ε := 2 ^ (g : ℤ) / 2) (fun x hx => hr.err hx) (Ps.map (↑))
    (H := 3 * 2 ^ 51 * 2 ^ g) (L := 3 * 2 ^ 51) ⟨3 * 2 ^ 51, by norm_num⟩ ⟨3 * 2 ^ 51, by norm_num⟩
    (fun P h => ⟨by obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact Grid.int _, by
      have h1 : |P| ≤ ((Ps.map ((↑) : ℤ → ℚ)).map (|·|)).sum :=
        List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
      rw [zpow_natCast]; linarith⟩)
    (fun k hk => by
      obtain ⟨a, b⟩ := abs_le.1 (abs_sum_take_le (Ps.map (↑)) (k + 1))
      have : (k : ℚ) * (2 ^ g / 2) ≤ Ps.length * (2 ^ g / 2) :=
        mul_le_mul_of_nonneg_right (by rw [List.length_map] at hk; exact_mod_cast hk.le) (by positivity)
      simp only [zpow_natCast]
      constructor <;> linarith)
    (by simp only [List.length_map, zpow_natCast, zpow_zero]; rw [abs_of_pos (by norm_num)]; linarith)
  have sb := abs_sum_take_le (Ps.map ((↑) : ℤ → ℚ)) (Ps.map ((↑) : ℤ → ℚ)).length
  rw [List.take_length, ea] at sb
  rw [← hh] at t1 t2; rw [← hl] at t1 t3 t4
  simp only [List.length_map, zpow_natCast, zpow_zero, mul_one] at t2 t3 t4
  obtain ⟨s1, s2⟩ := abs_le.1 sb
  obtain ⟨l1, l2⟩ := abs_le.1 t4
  have a1 : (2 : ℤ) ^ 52 ≤ kl := by exact_mod_cast (by linarith : (2 : ℚ) ^ 52 ≤ kl)
  have a2 : kl ≤ (2 : ℤ) ^ 53 := by exact_mod_cast (by linarith : (kl : ℚ) ≤ 2 ^ 53)
  have b1 : (2 : ℤ) ^ 52 ≤ kh := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (2 : ℚ) ^ 52 * 2 ^ g ≤ kh * 2 ^ g) hu
  have b2 : kh ≤ (2 : ℤ) ^ 53 := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (kh : ℚ) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g) hu
  lift kl to ℕ using by omega
  lift kh to ℕ using by omega
  have wl' := word_of_binade (w := wl) (E := 1074) (k := kl) (by omega) (by omega) (by simpa using t3)
  have wh' := word_of_binade (w := wh) (E := 1074 + g) (k := kh) (by omega) (by omega)
    (by rw [t2]; push_cast; simp)
  have el : (wl - 0x4338000000000000 : ℤ) = kl - 3 * 2 ^ 51 := by omega
  have eh : (wh - (0x4338000000000000 + g * 2 ^ 52 : ℤ)) = kh - 3 * 2 ^ 51 := by omega
  rw [el, eh]
  refine ⟨?_, by rw [t3] at t4; exact_mod_cast t4⟩
  have : ((Ps.sum : ℤ) : ℚ) = 2 ^ g * (kh - 3 * 2 ^ 51) + (kl - 3 * 2 ^ 51) := by
    rw [t2, t3, es] at t1; push_cast at t1 ⊢; linarith
  exact_mod_cast this

theorem up_down (h : ℤ) : up32 h = 2 ^ 32 * h - 2 ^ 48 * down16 h := by unfold up32 down16; omega

/-- STATUS: the fold of the sixteen integer columns to eight sums keeps the value modulo `p`. -/
theorem dblPre384_modEq (t : ℕ → ℤ) :
    valAt 8 (48 * ·) (dblPre384 t) ≡ valAt 16 (48 * ·) t [ZMOD params384.p] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨valAt 8 (48 * ·) fun j => dblUpper384 t (j + 8), ?_⟩
  simp only [valAt, sumTo, dblPre384, dblUpper384, up_down, params384]
  norm_num
  ring

/-- STATUS: the final parallel carry keeps the value modulo `p`. -/
theorem dblCarry384_modEq (s : ℕ → ℤ) :
    valAt 8 (48 * ·) (dblCarry384 s) ≡ valAt 8 (48 * ·) s [ZMOD params384.p] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨(s 7 + 2 ^ 47) / 2 ^ 48, ?_⟩
  simp only [valAt, sumTo, dblCarry384, Int.emod_def, params384]
  norm_num
  ring

/-- STATUS: for columns of size at most `2^55` the upper columns after the first fold, to which signed
shifts are applied, are below `2^57` in size. -/
theorem dblUpper384_bound {t : ℕ → ℤ} (ht : ∀ i < 16, |t i| ≤ 2 ^ 55) {i : ℕ} (hi : i < 16) :
    |dblUpper384 t i| < 2 ^ 57 := by
  have a := ht i hi
  have a13 := ht 13 (by norm_num); have a14 := ht 14 (by norm_num); have a15 := ht 15 (by norm_num)
  simp only [abs_le, abs_lt] at *
  unfold dblUpper384 up32 down16
  split_ifs <;> subst_vars <;> omega

/-- STATUS: bounds of the integer end for P-384: columns of size at most `B 2^48`, `B ≤ 128`, give
sums below `2^58` (so that a bias of `2^58` makes the shifts unsigned) and limbs of size at most
`2^47 + (3 B + 2) 2^32 + 2^11`; for `B = 128` that is below `1.012 · 2^47`. -/
theorem dbl384_bounds {B : ℤ} (hB : B ≤ 128) {t : ℕ → ℤ} (ht : ∀ i < 16, |t i| ≤ B * 2 ^ 48) :
    ∀ j < 8, |dblPre384 t j| < 2 ^ 58 - 2 ^ 47 ∧
      |dblCarry384 (dblPre384 t) j| ≤ 2 ^ 47 + (3 * B + 2) * 2 ^ 32 + 2 ^ 11 := by
  have u : ∀ h, 0 ≤ up32 h ∧ up32 h < 2 ^ 48 := fun h => by unfold up32; omega
  have d : ∀ h, |h| ≤ 2 ^ 57 → |down16 h| ≤ 2 ^ 41 := fun h => by
    unfold down16; simp only [abs_le]; omega
  simp only [abs_le] at ht d
  have B0 : 0 ≤ B := by have := ht 0 (by norm_num); omega
  have up : ∀ i, 8 ≤ i → i < 16 → -(2 * B * 2 ^ 48 + 2 ^ 49) ≤ dblUpper384 t i ∧
      dblUpper384 t i ≤ 2 * B * 2 ^ 48 + 2 ^ 49 := by
    intro i h1 h2
    have a := ht i h2
    have a13 := ht 13 (by norm_num); have a14 := ht 14 (by norm_num); have a15 := ht 15 (by norm_num)
    have := d (t 13) (by omega); have := d (t 14) (by omega); have := d (t 15) (by omega)
    have := u (t 14); have := u (t 15)
    unfold dblUpper384
    split_ifs <;> subst_vars <;> omega
  have pre : ∀ j < 8, -(5 * B * 2 ^ 48 + 2 ^ 51) ≤ dblPre384 t j ∧
      dblPre384 t j ≤ 5 * B * 2 ^ 48 + 2 ^ 51 := by
    intro j hj
    have := ht j (by omega)
    have := up (j + 8) (by omega) (by omega)
    have := u (dblUpper384 t (j + 8)); have := u (dblUpper384 t (j + 6))
    have : 8 ≤ j + 8 - 1 → _ := fun h => d (dblUpper384 t (j + 8 - 1)) (by have := up (j + 8 - 1) h (by omega); omega)
    have : 8 ≤ j + 6 - 1 → _ := fun h => d (dblUpper384 t (j + 6 - 1)) (by have := up (j + 6 - 1) h (by omega); omega)
    have : 8 ≤ j + 6 → _ := fun h => up (j + 6) h (by omega)
    simp only [dblPre384]
    split_ifs <;> omega
  have top : -(3 * B * 2 ^ 48 + 2 ^ 48 + 2 ^ 42) ≤ dblPre384 t 7 ∧
      dblPre384 t 7 ≤ 3 * B * 2 ^ 48 + 2 ^ 48 + 2 ^ 42 := by
    have a7 := ht 7 (by norm_num); have a12 := ht 12 (by norm_num)
    have a13 := ht 13 (by norm_num); have a14 := ht 14 (by norm_num); have a15 := ht 15 (by norm_num)
    have := d (t 12) (by omega); have := d (t 14) (by omega)
    have := u (t 13); have := u (t 15)
    simp only [dblPre384, dblUpper384]
    norm_num at *
    omega
  intro j hj
  have := pre j hj
  have := pre (j - 1) (by omega)
  have := pre 1 (by norm_num)
  simp only [dblCarry384, abs_lt, abs_le]
  split_ifs <;> omega

/-- STATUS: the integer end of the product for P-384: if each of the 15 schoolbook columns of `a b` has
been split as `2^48 hi + lo` (by `chain_words` and integer sums of words) with `|hi| ≤ (B - 8) 2^48`
and `|lo| ≤ 8 · 2^48`, `B ≤ 128`, the fold and carry give eight limbs of size at most
`2^47 + (3 B + 2) 2^32 + 2^11` that stand for `a b` modulo `p`. -/
theorem dblMul384 {a b hi lo : ℕ → ℤ} {B : ℤ} (hB : B ≤ 128)
    (hs : ∀ c < 15, schoolMul 8 a b c = 2 ^ 48 * hi c + lo c)
    (hh : ∀ c < 15, |hi c| ≤ (B - 8) * 2 ^ 48) (hl : ∀ c < 15, |lo c| ≤ 8 * 2 ^ 48) :
    let t := fun c => (if c < 15 then lo c else 0) + if c = 0 then 0 else hi (c - 1)
    let r := dblCarry384 (dblPre384 t)
    valAt 8 (48 * ·) r ≡ valAt 8 (48 * ·) a * valAt 8 (48 * ·) b [ZMOD params384.p] ∧
      ∀ j < 8, |r j| ≤ 2 ^ 47 + (3 * B + 2) * 2 ^ 32 + 2 ^ 11 := by
  intro t r
  constructor
  · have e : valAt 16 (48 * ·) t = valAt 8 (48 * ·) a * valAt 8 (48 * ·) b := by
      have := schoolMul_ring (L := 8) ((2 : ℤ) ^ 48) a b (n := 15) (by norm_num)
      simp only [Int.cast_id, ← pow_mul, ← valAt_eq] at this
      rw [← this, valAt_congr hs]
      simp only [valAt, sumTo, t]
      norm_num
      ring
    exact e ▸ (dblCarry384_modEq _).trans (dblPre384_modEq t)
  · refine fun j hj => (dbl384_bounds hB (fun i hi' => ?_) j hj).2
    have h0 := hh 0 (by norm_num)
    have h1 := hh (i - 1) (by omega)
    have h2 : i < 15 → _ := hl i
    simp only [t, abs_le] at h0 h1 h2 ⊢
    split_ifs <;> omega

example : valAt 8 (48 * ·) (dblCarry384 (dblPre384 fun i => (-3) ^ i * 2 ^ 30 + 12345)) % params384.p
    = valAt 16 (48 * ·) (fun i => (-3) ^ i * 2 ^ 30 + 12345) % params384.p := by decide +kernel

/-! ## The whole product, from limbs to limbs -/

/-- The sum of `f i j` over `i + j = c`, `i, j < 8`. -/
def colSum (f : ℕ → ℕ → ℤ) (c : ℕ) : ℤ := sumTo 8 fun i => if i ≤ c ∧ c - i < 8 then f i (c - i) else 0

theorem abs_colSum_le {f : ℕ → ℕ → ℤ} {ρ : ℤ} (h : ∀ i < 8, ∀ j < 8, |f i j| ≤ ρ) (c : ℕ) :
    |colSum f c| ≤ 8 * ρ := by
  have h0 := (abs_nonneg _).trans (h 0 (by norm_num) 0 (by norm_num))
  rw [colSum, sumTo_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ρ fun i hi => ?_).trans (by simp))
  split_ifs with c1
  · exact h i (Finset.mem_range.1 hi) _ c1.2
  · simpa using h0

/-- The sixteen columns from high parts `H`, low parts `Lo` and constants `δ`. -/
def cols384 (H Lo : ℕ → ℕ → ℤ) (δ : ℕ → ℤ) (c : ℕ) : ℤ :=
  colSum Lo c + (if c = 0 then 0 else colSum H (c - 1)) + if c < 8 then δ c else 0

theorem cols384_val (H Lo : ℕ → ℕ → ℤ) (δ : ℕ → ℤ) : valAt 16 (48 * ·) (cols384 H Lo δ)
    = valAt 8 (48 * ·) (fun i => valAt 8 (48 * ·) fun j => 2 ^ 48 * H i j + Lo i j)
      + valAt 8 (48 * ·) δ := by
  simp only [valAt, sumTo, cols384, colSum]
  norm_num
  ring

theorem valAt_valAt (x y : ℕ → ℤ) :
    valAt 8 (48 * ·) (fun i => valAt 8 (48 * ·) fun j => x i * y j)
      = valAt 8 (48 * ·) x * valAt 8 (48 * ·) y := by
  simp only [valAt_smul]
  rw [mul_comm, ← valAt_smul]
  exact valAt_congr fun i _ => mul_comm _ _

theorem cols384_end {H Lo : ℕ → ℕ → ℤ} {δ : ℕ → ℤ} {ρ l d B : ℤ} (hB : B ≤ 128)
    (hH : ∀ i < 8, ∀ j < 8, |H i j| ≤ ρ) (hL : ∀ i < 8, ∀ j < 8, |Lo i j| ≤ l) (hδ : ∀ i < 8, |δ i| ≤ d)
    (h : 8 * ρ + 8 * l + d ≤ B * 2 ^ 48) :
    let r := dblCarry384 (dblPre384 (cols384 H Lo δ))
    valAt 8 (48 * ·) r ≡ valAt 16 (48 * ·) (cols384 H Lo δ) [ZMOD params384.p] ∧
      ∀ j < 8, |r j| ≤ 2 ^ 47 + (3 * B + 2) * 2 ^ 32 + 2 ^ 11 := by
  refine ⟨(dblCarry384_modEq _).trans (dblPre384_modEq _), fun j hj =>
    (dbl384_bounds hB (fun c _ => ?_) j hj).2⟩
  have a := abs_colSum_le hH (c - 1)
  have b := abs_colSum_le hL c
  have d0 := (abs_nonneg _).trans (hδ 0 (by norm_num))
  have : c < 8 → _ := hδ c
  simp only [cols384, abs_le] at *
  split_ifs <;> omega

/-- `wh` and `wl` are the words of `h = fma(a, b, K)` and `l = fma(a, b, (K + C) - h)` for the product
`P = a b`, `K = 1.5 · 2^100`, `C = 1.5 · 2^52`. -/
def SplitWords (rnd : ℚ → ℚ) (P : ℤ) (wh wl : ℕ) : Prop :=
  decodeNormal wh = rnd (P + 3 * 2 ^ 99) ∧
  decodeNormal wl = rnd (P + rnd (rnd (3 * 2 ^ 99 + 3 * 2 ^ 51) - rnd (P + 3 * 2 ^ 99)))

theorem word_eq {w : ℕ} {g : ℕ} {x : ℚ} (hw : decodeNormal w = x) (hg : Grid g x)
    (h1 : 2 ^ 52 * 2 ^ g ≤ x) (h2 : x ≤ 2 ^ 53 * 2 ^ g) :
    x = ((w - (1074 + g) * 2 ^ 52 : ℤ) : ℚ) * 2 ^ g := by
  obtain ⟨k, hk⟩ := hg
  rw [zpow_natCast] at hk
  have hu : (0 : ℚ) < 2 ^ g := by positivity
  have b1 : (2 : ℤ) ^ 52 ≤ k := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (2 : ℚ) ^ 52 * 2 ^ g ≤ k * 2 ^ g) hu
  have b2 : k ≤ (2 : ℤ) ^ 53 := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (k : ℚ) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g) hu
  lift k to ℕ using by omega
  have := word_of_binade (w := w) (E := 1074 + g) (k := k) (by omega) (by omega)
    (by rw [hw, hk]; push_cast; simp)
  rw [hk, show (w - (1074 + g) * 2 ^ 52 : ℤ) = k by rw [this]; push_cast; ring]

theorem SplitWords.eq {rnd : ℚ → ℚ} (hr : Faithful rnd) {P : ℤ} {wh wl : ℕ} (h : SplitWords rnd P wh wl)
    (hP : |P| ≤ 2 ^ 99) :
    P = 2 ^ 48 * (wh - 0x4638000000000000 : ℤ) + (wl - 0x4338000000000000 : ℤ) ∧
      |(wl - 0x4338000000000000 : ℤ)| < 2 ^ 48 := by
  have hP' : |(P : ℚ)| ≤ 2 ^ 99 := by exact_mod_cast hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP'
  obtain ⟨e, gh, h1, h2, gl, bl⟩ := split_two_constants hr (K := 3 * 2 ^ 99) (Grid.int P)
    ⟨3 * 2 ^ 51, by norm_num⟩ (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨l1, l2⟩ := abs_lt.1 bl
  have a := word_eq (g := 48) h.1 gh (by linarith) (by linarith)
  have b := word_eq (g := 0) h.2 gl (by linarith) (by linarith)
  rw [b] at l1 l2 e
  rw [a] at e
  push_cast at l1 l2 e
  constructor
  · have : (P : ℚ) = 2 ^ 48 * (wh - 0x4638000000000000) + (wl - 0x4338000000000000) := by linarith
    exact_mod_cast this
  · have x1 : -(2 : ℚ) ^ 48 < wl - 0x4338000000000000 := by linarith
    have x2 : (wl : ℚ) - 0x4338000000000000 < 2 ^ 48 := by linarith
    exact abs_lt.2 ⟨by exact_mod_cast x1, by exact_mod_cast x2⟩

/-- The unit: `2^47 + 131 · 2^32 + 2^11 < 1.004 · 2^47`. -/
def unit384 : ℤ := 2 ^ 47 + 131 * 2 ^ 32 + 2 ^ 11

/-- STATUS: the schoolbook product for P-384 in doubles, from limbs to integer limbs, in any rounding mode.
Each product of limbs is split by two fused multiply-adds, the words are summed as integers (less their
constants), folded and carried. If all `|a i b j|` are at most 17 square units, the result is `a b` modulo
`p` in limbs of at most one unit, `1.004 · 2^47`. The limbs of the factors are taken as exact; the words exist
(`splitWords_exist`). -/
theorem dblMul384_closed {rnd : ℚ → ℚ} (hr : Faithful rnd) {a b : ℕ → ℤ} {wh wl : ℕ → ℕ → ℕ}
    (hab : ∀ i < 8, ∀ j < 8, |a i * b j| ≤ 17 * unit384 ^ 2)
    (hw : ∀ i < 8, ∀ j < 8, SplitWords rnd (a i * b j) (wh i j) (wl i j)) :
    let r := dblCarry384 (dblPre384 (cols384 (fun i j => wh i j - 0x4638000000000000)
      (fun i j => wl i j - 0x4338000000000000) fun _ => 0))
    valAt 8 (48 * ·) r ≡ valAt 8 (48 * ·) a * valAt 8 (48 * ·) b [ZMOD params384.p] ∧
      ∀ j < 8, |r j| ≤ unit384 := by
  have hu : unit384 ^ 2 ≤ 2 ^ 94 + 2 ^ 87 + 2 ^ 83 := by decide +kernel
  have k := fun i hi j hj => (hw i hi j hj).eq hr ((hab i hi j hj).trans (by linarith))
  obtain ⟨e1, e2⟩ := cols384_end (B := 43) (ρ := 35 * 2 ^ 45) (l := 2 ^ 48) (d := 0) (δ := fun _ => 0)
    (H := fun i j => wh i j - 0x4638000000000000) (by norm_num)
    (fun i hi j hj => by
      have := k i hi j hj; have := hab i hi j hj
      simp only [abs_le, abs_lt] at *; omega)
    (fun i hi j hj => (k i hi j hj).2.le) (by simp) (by norm_num)
  refine ⟨e1.trans ?_, e2⟩
  rw [cols384_val, ← valAt_valAt, valAt_congr (y := fun i => valAt 8 (48 * ·) fun j => a i * b j)
    fun i hi => valAt_congr fun j hj => (k i hi j hj).1.symm]
  simp [valAt, sumTo]

/-- STATUS: the P-384 product in doubles for a sum `a b + c d` under one fold and carry: 13 square
units in all give limbs of at most one unit and the right value modulo `p`. The limbs of the factors are taken as
exact. -/
theorem dblMul384_closed2 {rnd : ℚ → ℚ} (hr : Faithful rnd) {a b c d : ℕ → ℤ}
    {wh wl vh vl : ℕ → ℕ → ℕ}
    (hab : ∀ i < 8, ∀ j < 8, |a i * b j| + |c i * d j| ≤ 13 * unit384 ^ 2)
    (hw : ∀ i < 8, ∀ j < 8, SplitWords rnd (a i * b j) (wh i j) (wl i j))
    (hv : ∀ i < 8, ∀ j < 8, SplitWords rnd (c i * d j) (vh i j) (vl i j)) :
    let r := dblCarry384 (dblPre384 (cols384 (fun i j => wh i j + vh i j - 2 * 0x4638000000000000)
      (fun i j => wl i j + vl i j - 2 * 0x4338000000000000) fun _ => 0))
    valAt 8 (48 * ·) r ≡ valAt 8 (48 * ·) a * valAt 8 (48 * ·) b
        + valAt 8 (48 * ·) c * valAt 8 (48 * ·) d [ZMOD params384.p] ∧ ∀ j < 8, |r j| ≤ unit384 := by
  have hu : unit384 ^ 2 ≤ 2 ^ 94 + 2 ^ 87 + 2 ^ 83 := by decide +kernel
  have k := fun i hi j hj => (hw i hi j hj).eq hr
    (by have := hab i hi j hj; have := abs_nonneg (c i * d j); linarith)
  have k' := fun i hi j hj => (hv i hi j hj).eq hr
    (by have := hab i hi j hj; have := abs_nonneg (a i * b j); linarith)
  obtain ⟨e1, e2⟩ := cols384_end (B := 43) (ρ := 27 * 2 ^ 45) (l := 2 ^ 49) (d := 0) (δ := fun _ => 0)
    (H := fun i j => wh i j + vh i j - 2 * 0x4638000000000000)
    (Lo := fun i j => wl i j + vl i j - 2 * 0x4338000000000000) (by norm_num)
    (fun i hi j hj => by
      have := k i hi j hj; have := k' i hi j hj; have := hab i hi j hj
      have := le_abs_self (a i * b j); have := neg_abs_le (a i * b j)
      have := le_abs_self (c i * d j); have := neg_abs_le (c i * d j)
      simp only [abs_le, abs_lt] at *; omega)
    (fun i hi j hj => by
      have := (k i hi j hj).2; have := (k' i hi j hj).2
      simp only [abs_le, abs_lt] at *; omega) (by simp) (by norm_num)
  refine ⟨e1.trans ?_, e2⟩
  have e : valAt 8 (48 * ·) (fun i => valAt 8 (48 * ·) fun j =>
        2 ^ 48 * (wh i j + vh i j - 2 * 0x4638000000000000) + (wl i j + vl i j - 2 * 0x4338000000000000))
      = valAt 8 (48 * ·) a * valAt 8 (48 * ·) b + valAt 8 (48 * ·) c * valAt 8 (48 * ·) d := by
    rw [← valAt_valAt, ← valAt_valAt, ← valAt_add]
    refine valAt_congr fun i hi => ?_
    rw [← valAt_add]
    refine valAt_congr fun j hj => ?_
    linarith [(k i hi j hj).1, (k' i hi j hj).1]
  have z : valAt 8 (48 * ·) (fun _ => 0) = 0 := by decide
  rw [cols384_val, e, z, add_zero]

/-- The hypothesis on the words can be met. -/
example : SplitWords rne (2 ^ 95 + 2 ^ 46 + 5) (0x4638000000000000 + 2 ^ 47)
    (0x4338000000000000 + 2 ^ 46 + 5) := by unfold SplitWords; decide +kernel

/-! ## Limbs with an offset -/

/-- A redundant form of `p` with all limbs near `2^48`; `k` times them is "level `k`", of value 0 modulo `p`. -/
def level384 (i : ℕ) : ℤ :=
  if i = 0 then 2 ^ 48 - 1 + 2 ^ 32 else if i = 2 then 2 ^ 48 - 2 - 2 ^ 32 else 2 ^ 48 - 1

theorem level384_val : valAt 8 (48 * ·) level384 = params384.p := by decide +kernel

/-- `wh`, `wl` are the words of `h = fma(a, b, C)` and `l = fma(-a, b, h)`, `C = 1.5 · 2^52`. -/
def OffsetWords (rnd : ℚ → ℚ) (P : ℤ) (wh wl : ℕ) : Prop :=
  decodeNormal wh = rnd (P + 3 * 2 ^ 51) ∧ decodeNormal wl = rnd (-P + rnd (P + 3 * 2 ^ 51))

theorem OffsetWords.eq {rnd : ℚ → ℚ} (hr : Faithful rnd) {P : ℤ} {wh wl : ℕ}
    (h : OffsetWords rnd P wh wl) (h1 : 2 ^ 100 ≤ P) (h2 : P + 3 * 2 ^ 51 ≤ 2 ^ 101) :
    P + 3 * 2 ^ 51 = 2 ^ 48 * (wh - 1122 * 2 ^ 52 : ℤ) - (wl - 0x4338000000000000 : ℤ) ∧
      |(wl - 0x4338000000000000 : ℤ)| < 2 ^ 48 := by
  have p1 : (2 : ℚ) ^ 100 ≤ P := by exact_mod_cast h1
  have p2 : (P : ℚ) + 3 * 2 ^ 51 ≤ 2 ^ 101 := by exact_mod_cast h2
  obtain ⟨e, gh, a1, a2, gl, bl, b1, b2⟩ := split_offset hr (g := 48) (by norm_num) (by norm_num)
    (Grid.int P) (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)
  rw [zpow_ofNat] at a1 a2 bl
  obtain ⟨l1, l2⟩ := abs_lt.1 bl
  have a := word_eq (g := 48) h.1 gh a1 a2
  have b := word_eq (g := 0) h.2 gl (by linarith) (by linarith)
  rw [b] at l1 l2 e
  rw [a] at e
  push_cast at l1 l2 e
  constructor
  · have : (P : ℚ) + 3 * 2 ^ 51 = 2 ^ 48 * (wh - 1122 * 2 ^ 52) - (wl - 0x4338000000000000) := by
      linarith
    exact_mod_cast this
  · have x1 : -(2 : ℚ) ^ 48 < wl - 0x4338000000000000 := by linarith
    have x2 : (wl : ℚ) - 0x4338000000000000 < 2 ^ 48 := by linarith
    exact abs_lt.2 ⟨by exact_mod_cast x1, by exact_mod_cast x2⟩

/-- The centre of the high parts for two operands at level 5, and the constants that make up for it. -/
def centre55 : ℤ := 101 * 2 ^ 46
def comp55 (i : ℕ) : ℤ :=
  (2 ^ 48 * centre55 - 3 * 2 ^ 51) * valAt 8 (48 * ·) (fun _ => 1) ^ 2 % params384.p / 2 ^ (48 * i) % 2 ^ 48

/-- The unit for this form: `2^47 + 152 · 2^32 + 2^11 < 1.005 · 2^47`. -/
def unit384' : ℤ := 2 ^ 47 + 152 * 2 ^ 32 + 2 ^ 11

/-- STATUS: a whole schoolbook product for P-384 on limbs with an offset, in any rounding mode: operands of
one unit (`1.005 · 2^47`) raised to level 5 have all limb products in the binade of `2^100`; two fused
multiply-adds without a subtraction split each, and after integer sums, fixed constants, fold and carry
the result is `a b` modulo `p` in limbs of one unit. The words exist (`offsetWords_exist`). Other pairs of levels are
not covered. -/
theorem dblMul384_offset {rnd : ℚ → ℚ} (hr : Faithful rnd) {a b : ℕ → ℤ} {wh wl : ℕ → ℕ → ℕ}
    (ha : ∀ i < 8, |a i| ≤ unit384') (hb : ∀ i < 8, |b i| ≤ unit384')
    (hw : ∀ i < 8, ∀ j < 8,
      OffsetWords rnd ((a i + 5 * level384 i) * (b j + 5 * level384 j)) (wh i j) (wl i j)) :
    let r := dblCarry384 (dblPre384 (cols384 (fun i j => wh i j - 1122 * 2 ^ 52 - centre55)
      (fun i j => 0x4338000000000000 - wl i j) comp55))
    valAt 8 (48 * ·) r ≡ valAt 8 (48 * ·) a * valAt 8 (48 * ·) b [ZMOD params384.p] ∧
      ∀ j < 8, |r j| ≤ unit384' := by
  have rg : ∀ x : ℤ, |x| ≤ unit384' → ∀ i, 4605 * 2 ^ 38 ≤ x + 5 * level384 i ∧
      x + 5 * level384 i ≤ 5635 * 2 ^ 38 := fun x hx i => by
    simp only [unit384', level384, abs_le] at *; split_ifs <;> omega
  have pr : ∀ i < 8, ∀ j < 8, 4605 * 2 ^ 38 * (4605 * 2 ^ 38) ≤ (a i + 5 * level384 i) * (b j + 5 * level384 j)
      ∧ (a i + 5 * level384 i) * (b j + 5 * level384 j) ≤ 5635 * 2 ^ 38 * (5635 * 2 ^ 38) :=
    fun i hi j hj => by
      have x := rg _ (ha i hi) i; have y := rg _ (hb j hj) j
      exact ⟨mul_le_mul x.1 y.1 (by norm_num) (by linarith), mul_le_mul x.2 y.2 (by linarith) (by norm_num)⟩
  have k := fun i hi j hj => (hw i hi j hj).eq hr (by linarith [(pr i hi j hj).1])
    (by linarith [(pr i hi j hj).2])
  obtain ⟨e1, e2⟩ := cols384_end (B := 50) (ρ := 41 * 2 ^ 45) (l := 2 ^ 48) (d := 2 ^ 48) (δ := comp55)
    (H := fun i j => wh i j - 1122 * 2 ^ 52 - centre55)
    (Lo := fun i j => 0x4338000000000000 - wl i j) (by norm_num)
    (fun i hi j hj => by
      have := k i hi j hj; have := pr i hi j hj
      simp only [abs_le, abs_lt, centre55] at *; omega)
    (fun i hi j hj => by have := (k i hi j hj).2; simp only [abs_le, abs_lt] at *; omega)
    (by decide +kernel) (by norm_num)
  refine ⟨e1.trans ?_, e2⟩
  have hc : valAt 8 (48 * ·) comp55
      ≡ (2 ^ 48 * centre55 - 3 * 2 ^ 51) * valAt 8 (48 * ·) (fun _ => 1) ^ 2 [ZMOD params384.p] := by
    decide +kernel
  have e : valAt 8 (48 * ·) (fun i => valAt 8 (48 * ·) fun j =>
        2 ^ 48 * (wh i j - 1122 * 2 ^ 52 - centre55) + (0x4338000000000000 - wl i j))
      + (2 ^ 48 * centre55 - 3 * 2 ^ 51) * valAt 8 (48 * ·) (fun _ => 1) ^ 2
      = valAt 8 (48 * ·) (fun i => a i + 5 * level384 i)
        * valAt 8 (48 * ·) (fun i => b i + 5 * level384 i) := by
    rw [sq, ← valAt_valAt, ← valAt_valAt, ← valAt_smul, ← valAt_add]
    refine valAt_congr fun i hi => ?_
    rw [← valAt_smul, ← valAt_add]
    exact valAt_congr fun j hj => by linarith [(k i hi j hj).1]
  rw [cols384_val]
  refine (hc.add_left _).trans ?_
  rw [e, valAt_add, valAt_add, valAt_smul, level384_val]
  have z : ∀ x : ℤ, x + 5 * (params384.p : ℤ) ≡ x [ZMOD params384.p] := fun x =>
    Int.modEq_iff_dvd.2 ⟨-5, by ring⟩
  exact (z _).mul (z _)

/-- The hypothesis on the words can be met. -/
example : OffsetWords rne (25 * 2 ^ 96 + 5) (1122 * 2 ^ 52 + 25 * 2 ^ 48 + 24)
    (0x4338000000000000 - 5) := by unfold OffsetWords; decide +kernel

end NistP.Limbs
