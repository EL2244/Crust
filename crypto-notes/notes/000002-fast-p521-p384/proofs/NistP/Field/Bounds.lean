import NistP.Field.Carry
import NistP.Field.Products
import NistP.Field.KernelDefs

/-!
# Bounds of products, and the closed tables for integer limbs modulo `2^521 - 1`

The column functions have non-negative coefficients, so running them on bounds gives bounds. A statement
"inputs within `B` give outputs within `B'`" is then one evaluation. We call such a table closed if the
outputs are admissible inputs again. Bounds are counted in units, a unit being a little more than
`2^w` for a limb of `w` bits: an element has magnitude `m` if its limbs are at most `m` units, and it is
tight if `m = 1`.
-/
namespace NistP.Limbs
open Finset

variable {N L : ℕ}

theorem mixWrap_nonneg (N L i j : ℕ) : 0 ≤ mixWrap N L i j := by
  unfold mixWrap; split_ifs <;> norm_num

theorem abs_mul_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sumTo_le {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, |f i| ≤ g i) : |sumTo n f| ≤ sumTo n g := by
  rw [sumTo_eq, sumTo_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_range.1 hi))

theorem sumTo_nonneg {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ sumTo n f := by
  rw [sumTo_eq]; exact sum_nonneg fun i hi => h i (mem_range.1 hi)

/-- STATUS: Column sums: if `|a i| ≤ A i` and `|b i| ≤ B i`, every column of the product is at most the
same column computed from `A` and `B` in size. -/
theorem abs_mixMul_le {a b A B : ℕ → ℤ} (ha : ∀ i < L, |a i| ≤ A i) (hb : ∀ i < L, |b i| ≤ B i)
    (k : ℕ) : |mixMul N L a b k| ≤ mixMul N L A B k :=
  abs_sumTo_le fun i hi => abs_mul_le (abs_of_nonneg (mixWrap_nonneg ..)).le
    (abs_mul_le (ha i hi) (hb _ (Nat.mod_lt _ (by omega))))

theorem mixMul_nonneg {a b : ℕ → ℤ} (ha : ∀ i < L, 0 ≤ a i) (hb : ∀ i < L, 0 ≤ b i) (k : ℕ) :
    0 ≤ mixMul N L a b k :=
  sumTo_nonneg fun i hi => mul_nonneg (mixWrap_nonneg ..)
    (mul_nonneg (ha i hi) (hb _ (Nat.mod_lt _ (by omega))))

theorem abs_wrapMul_le {c : ℤ} (hc : 0 ≤ c) {a b A B : ℕ → ℤ} (ha : ∀ i < L, |a i| ≤ A i)
    (hb : ∀ i < L, |b i| ≤ B i) {k : ℕ} (hk : k < L) : |wrapMul c L a b k| ≤ wrapMul c L A B k :=
  abs_sumTo_le fun i hi => by
    split_ifs
    · exact abs_mul_le (ha i hi) (hb _ (by omega))
    · exact abs_mul_le (abs_of_nonneg hc).le (abs_mul_le (ha i hi) (hb _ (by omega)))

theorem abs_schoolMul_le {a b A B : ℕ → ℤ} (ha : ∀ i < L, |a i| ≤ A i)
    (hb : ∀ i < L, |b i| ≤ B i) (k : ℕ) : |schoolMul L a b k| ≤ schoolMul L A B k :=
  abs_sumTo_le fun i hi => by
    split_ifs with h
    · exact abs_mul_le (ha i hi) (hb _ h.2)
    · simp

theorem mixMul_smul (m n : ℤ) (A B : ℕ → ℤ) (k : ℕ) :
    mixMul N L (fun i => m * A i) (fun i => n * B i) k = m * n * mixMul N L A B k := by
  simp only [mixMul, sumTo_eq, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- `x` has magnitude `m` for the unit `T`: `0 ≤ x i ≤ m T i`. -/
def Mag (L : ℕ) (T : ℕ → ℤ) (m : ℕ) (x : ℕ → ℤ) : Prop := ∀ i < L, 0 ≤ x i ∧ x i ≤ m * T i

theorem Mag.mul {T a b : ℕ → ℤ} {m n : ℕ} (ha : Mag L T m a) (hb : Mag L T n b) (k : ℕ) :
    0 ≤ mixMul N L a b k ∧ mixMul N L a b k ≤ (m * n : ℕ) * mixMul N L T T k := by
  refine ⟨mixMul_nonneg (fun i hi => (ha i hi).1) (fun i hi => (hb i hi).1) k, ?_⟩
  have := abs_mixMul_le (N := N) (fun i hi => (abs_of_nonneg (ha i hi).1).trans_le (ha i hi).2)
    (fun i hi => (abs_of_nonneg (hb i hi).1).trans_le (hb i hi).2) k
  rw [mixMul_smul] at this
  push_cast
  exact (le_abs_self _).trans this

theorem Mag.mono {T x : ℕ → ℤ} {m n : ℕ} (h : Mag L T m x) (hmn : m ≤ n) (hT : ∀ i < L, 0 ≤ T i) :
    Mag L T n x := fun i hi =>
  ⟨(h i hi).1, (h i hi).2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (hT i hi))⟩

/-- STATUS: Lazy addition: magnitudes add. -/
theorem Mag.add {T a b : ℕ → ℤ} {m n : ℕ} (ha : Mag L T m a) (hb : Mag L T n b) :
    Mag L T (m + n) fun i => a i + b i := fun i hi => by
  have := ha i hi; have := hb i hi; push_cast; constructor <;> linarith

theorem Mag.smul {T a : ℕ → ℤ} {m : ℕ} (ha : Mag L T m a) (c : ℕ) :
    Mag L T (c * m) fun i => c * a i := fun i hi => by
  have := ha i hi; push_cast
  exact ⟨mul_nonneg (by positivity) this.1,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this.2 (by positivity)⟩

/-- STATUS: Lazy subtraction `a + C P - b` limb by limb, for limbs `P` of at most one unit (such as those of
`p`): if `b` has magnitude `n` and `n` units are at most `C P`, no limb is negative and the magnitude grows
by `C`. (The value: `sub_bias`, `mix_bias`.) -/
theorem Mag.sub {T P a b : ℕ → ℤ} {m n C : ℕ} (ha : Mag L T m a) (hb : Mag L T n b)
    (h : ∀ i < L, n * T i ≤ C * P i ∧ P i ≤ T i) :
    Mag L T (m + C) fun i => a i + C * P i - b i := fun i hi => by
  have := ha i hi; have := hb i hi; have h := h i hi
  have := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℤ) C)
  push_cast; constructor <;> linarith

/-! ## Nine unsigned limbs of 58 bits, 128-bit columns -/

/-- The unit of magnitude: `2^58 + 2^16`, for the top limb `2^57 + 2^16`. -/
def unit9 (i : ℕ) : ℤ := 2 ^ mixWidth 521 9 i + 2 ^ 16

/-- STATUS: Nine limbs of 58 bits: a sum of two products whose magnitudes have `m n + m' n' ≤ 256`
(one product: `m' = 0`) never leaves 128 bits while it is carried, and the result has
magnitude 1 and the right value modulo `2^521 - 1`. (That the factors fit words is `nine_linear`:
magnitude up to 63, so up to 31 for a factor that is doubled.) -/
theorem nine_mul {a b c d : ℕ → ℤ} {m n m' n' : ℕ} (ha : Mag 9 unit9 m a) (hb : Mag 9 unit9 n b)
    (hc : Mag 9 unit9 m' c) (hd : Mag 9 unit9 n' d) (h : m * n + m' * n' ≤ 256) :
    let col := fun k => mixMul 521 9 a b k + mixMul 521 9 c d k
    let w := mixWidth 521 9
    (∀ k < 9, 0 ≤ col k ∧ col k + rippleIn w col 0 k < 2 ^ 128) ∧ rippleIn w col 0 9 < 2 ^ 71 ∧
    Mag 9 unit9 1 (closeCarry 1 9 w col) ∧
    mixVal 521 9 (closeCarry 1 9 w col)
      ≡ mixVal 521 9 a * mixVal 521 9 b + mixVal 521 9 c * mixVal 521 9 d [ZMOD 2 ^ 521 - 1] := by
  intro col w
  let B := fun k => 256 * mixMul 521 9 unit9 unit9 k
  have hB : ∀ k < 9, 0 ≤ mixMul 521 9 unit9 unit9 k ∧ B k + rippleIn w B 0 k < 2 ^ 128 ∧
      closeCarryHi 1 9 w B k ≤ (1 : ℕ) * unit9 k := by decide +kernel
  have hcol : ∀ k < 9, 0 ≤ col k ∧ col k ≤ B k := fun k hk => by
    have h1 := ha.mul (N := 521) hb k
    have h2 := hc.mul (N := 521) hd k
    have h3 : (((m * n : ℕ) : ℤ) + (m' * n' : ℕ)) * mixMul 521 9 unit9 unit9 k ≤ B k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hB k hk).1
    constructor <;> simp only [col] <;> linarith
  refine ⟨fun k hk => ⟨(hcol k hk).1, ?_⟩, ?_, fun k hk => ?_, ?_⟩
  · exact ((closeCarry_bound (w := w) zero_le_one hcol k).2.1 hk).trans_lt (hB k hk).2.1
  · exact (rippleIn_mono le_rfl fun k hk => (hcol k hk).2).trans_lt (by decide +kernel)
  · have := (closeCarry_bound (w := w) zero_le_one hcol k).1
    exact ⟨this.1, this.2.trans (hB k hk).2.2⟩
  · refine (closeCarry_modEq (mixLayout (by norm_num)) (by norm_num) (mix_wrap (by norm_num)) col).trans ?_
    rw [valAt_add]
    exact (mixVal_mixMul a b).add (mixVal_mixMul c d)

/-- The limit is 273: at a total of 274 the bound of column 0 passes `2^128`. -/
example : (∀ k < 9, 273 * mixMul 521 9 unit9 unit9 k + 2 ^ 71 < 2 ^ 128) ∧
    2 ^ 128 ≤ 274 * mixMul 521 9 unit9 unit9 0 := by decide +kernel

/-- STATUS: Nine limbs of 58 bits: up to magnitude 63 limbs fit 64 bits, and one parallel carry brings
them to magnitude 1; for `a` of magnitude `m` and `b` of magnitude `C ≤ 62`, `a + (C + 1) p - b` limb by limb
has magnitude `m + C + 1` and the value `a - b` modulo `p`. -/
theorem nine_linear :
    (∀ x, Mag 9 unit9 63 x →
      (∀ i < 9, x i < 2 ^ 64) ∧ Mag 9 unit9 1 (parCarry 1 9 (mixWidth 521 9) x)) ∧
    ∀ (m C : ℕ) a b, C ≤ 62 → Mag 9 unit9 m a → Mag 9 unit9 C b →
      let r := fun i => a i + (C + 1 : ℕ) * (2 ^ mixWidth 521 9 i - 1) - b i
      Mag 9 unit9 (m + (C + 1)) r ∧
        mixVal 521 9 r ≡ mixVal 521 9 a - mixVal 521 9 b [ZMOD 2 ^ 521 - 1] := by
  have hB : ∀ i < 9, (63 : ℕ) * unit9 i < 2 ^ 64 ∧
      0 ≤ parCarryLo 1 9 (mixWidth 521 9) (fun _ => 0) i ∧
      parCarryHi 1 9 (mixWidth 521 9) (fun i => (63 : ℕ) * unit9 i) i ≤ (1 : ℕ) * unit9 i := by
    decide +kernel
  have hC : ∀ C ≤ 62, ∀ i < 9, (C : ℕ) * unit9 i ≤ (C + 1 : ℕ) * (2 ^ mixWidth 521 9 i - 1) ∧
      2 ^ mixWidth 521 9 i - 1 ≤ unit9 i := by decide +kernel
  refine ⟨fun x hx => ⟨fun i hi => (hx i hi).2.trans_lt (hB i hi).1, fun i hi => ?_⟩,
    fun m C a b h ha hb => ⟨ha.sub hb (hC C h), ?_⟩⟩
  · have := parCarry_bound (w := mixWidth 521 9) (by norm_num) zero_le_one hx hi
    exact ⟨(hB i hi).2.1.trans this.1, this.2.trans (hB i hi).2.2⟩
  · have := (mix_bias (N := 521) (L := 9) (by norm_num) (C + 1 : ℕ) b).1
    unfold mixVal at *
    rw [valAt_sub, valAt_add, this]
    generalize (2 : ℤ) ^ 521 - 1 = p
    exact Int.modEq_iff_dvd.2 ⟨-(C + 1 : ℕ), by ring⟩

/-- STATUS: For the 54-product form on unsigned limbs of magnitudes up to 8, the matrix's diagonals and their sums of
three fit unsigned 64-bit words, diagonals and differences of limbs fit signed ones. -/
theorem nine_toeplitz_operands {a b : ℕ → ℤ} (ha : Mag 9 unit9 8 a) (hb : Mag 9 unit9 8 b) :
    (∀ d : ℤ, -9 < d → d < 9 → 0 ≤ wrapDiag 2 9 b d ∧ wrapDiag 2 9 b d < 2 ^ 63) ∧
    (∀ d : ℤ, -6 < d → d < 6 →
      wrapDiag 2 9 b (d - 3) + wrapDiag 2 9 b d + wrapDiag 2 9 b (d + 3) < 2 ^ 64) ∧
    ∀ i < 9, ∀ j < 9, |a i - a j| < 2 ^ 63 := by
  have hu : ∀ i < 9, (8 : ℕ) * unit9 i ≤ 2 ^ 61 + 2 ^ 19 := by decide +kernel
  have hd : ∀ d : ℤ, -9 < d → d < 9 →
      0 ≤ wrapDiag 2 9 b d ∧ wrapDiag 2 9 b d ≤ 2 ^ 62 + 2 ^ 20 := fun d h1 h2 => by
    unfold wrapDiag
    split_ifs
    · have := hb d.toNat (by omega); have := hu d.toNat (by omega); constructor <;> linarith
    · have := hb (d + (9 : ℕ)).toNat (by omega); have := hu (d + (9 : ℕ)).toNat (by omega)
      constructor <;> linarith
  refine ⟨fun d h1 h2 => ?_, fun d h1 h2 => ?_, fun i hi j hj => ?_⟩
  · have := hd d h1 h2; constructor <;> linarith
  · have := hd (d - 3) (by omega) (by omega); have := hd d (by omega) (by omega)
    have := hd (d + 3) (by omega) (by omega); linarith
  · have := ha i hi; have := ha j hj; have := hu i hi; have := hu j hj
    rw [abs_lt]; constructor <;> linarith

/-! ## Nine signed limbs, three carry chains -/

/-- STATUS: For the 54-product form on signed limbs, the matrix's factor up to 5 units and the vector's
up to 15 in size: diagonals, their sums of three and differences of limbs fit signed 64-bit words. -/
theorem nine_toeplitz_operands_signed {a b : ℕ → ℤ} (ha : ∀ i < 9, |a i| ≤ 15 * unit9 i)
    (hb : ∀ i < 9, |b i| ≤ 5 * unit9 i) :
    (∀ d : ℤ, -9 < d → d < 9 → |wrapDiag 2 9 b d| < 2 ^ 63) ∧
    (∀ d : ℤ, -6 < d → d < 6 →
      |wrapDiag 2 9 b (d - 3) + wrapDiag 2 9 b d + wrapDiag 2 9 b (d + 3)| < 2 ^ 63) ∧
    ∀ i < 9, ∀ j < 9, |a i - a j| < 2 ^ 63 := by
  have hu : ∀ i < 9, unit9 i ≤ 2 ^ 58 + 2 ^ 16 := by decide +kernel
  have hd : ∀ d : ℤ, -9 < d → d < 9 → |wrapDiag 2 9 b d| ≤ 10 * (2 ^ 58 + 2 ^ 16) := fun d h1 h2 => by
    unfold wrapDiag
    split_ifs
    · have := hb d.toNat (by omega); have := hu d.toNat (by omega); linarith
    · have := abs_le.1 (hb (d + (9 : ℕ)).toNat (by omega)); have := hu (d + (9 : ℕ)).toNat (by omega)
      rw [abs_le]; constructor <;> linarith
  refine ⟨fun d h1 h2 => (hd d h1 h2).trans_lt (by norm_num), fun d h1 h2 => ?_, fun i hi j hj => ?_⟩
  · have := abs_le.1 (hd (d - 3) (by omega) (by omega)); have := abs_le.1 (hd d (by omega) (by omega))
    have := abs_le.1 (hd (d + 3) (by omega) (by omega)); rw [abs_lt]; constructor <;> linarith
  · have := abs_le.1 (ha i hi); have := abs_le.1 (ha j hj); have := hu i hi; have := hu j hj
    rw [abs_lt]; constructor <;> linarith

/-- STATUS: Three carry chains side by side keep the value modulo `2^521 - 1`. -/
theorem chainCarry_nine_modEq (x : ℕ → ℤ) :
    mixVal 521 9 (chainCarry 3 9 (mixWidth 521 9) x) ≡ mixVal 521 9 x [ZMOD 2 ^ 521 - 1] := by
  set w := mixWidth 521 9
  let cin := fun j => rippleIn (fun t => w (j / 3 * 3 + t)) (fun t => x (j / 3 * 3 + t)) 0 (j % 3)
  let cout := fun j => (x j + cin j) / 2 ^ w j
  let t := fun k => (x k + cin k) % 2 ^ w k + cout ((k + 9 - 1) % 9)
  have := modEq_move (mixLayout (N := 521) (L := 9) (by norm_num)) (by norm_num)
    (mix_wrap (by norm_num)) x fun i => cout i + if i % 3 = 0 then t i / 2 ^ w i else 0
  rw [mixVal, valAt_congr]
  · exact this
  · intro i hi
    interval_cases i <;>
      simp only [chainCarry, t, cout, cin, emod_two_pow, w] <;> simp [rippleIn] <;> ring

/-- STATUS: From signed columns of at most `2^127 - 2^70` in size, each column with its carry fits a signed
128-bit number and the three chains give limbs in `[0, 2^w)`, but for limbs 1, 4, 7, which may pass
either end by `2^13`. -/
theorem chainCarry_nine_bound {x : ℕ → ℤ} (h : ∀ i < 9, |x i| ≤ 2 ^ 127 - 2 ^ 70) {i : ℕ}
    (hi : i < 9) :
    let s : ℤ := if i % 3 = 1 then 2 ^ 13 else 0
    let y := chainCarry 3 9 (mixWidth 521 9) x i
    let t := x i + rippleIn (fun t => mixWidth 521 9 (i / 3 * 3 + t)) (fun t => x (i / 3 * 3 + t)) 0 (i % 3)
    (0 - s ≤ y ∧ y < 2 ^ mixWidth 521 9 i + s) ∧ 0 - 2 ^ 127 ≤ t ∧ t < 2 ^ 127 := by
  have w : ∀ i < 9, mixWidth 521 9 i = if i = 8 then 57 else 58 := by decide
  have h0 := abs_le.1 (h 0 (by norm_num)); have h1 := abs_le.1 (h 1 (by norm_num))
  have h2 := abs_le.1 (h 2 (by norm_num)); have h3 := abs_le.1 (h 3 (by norm_num))
  have h4 := abs_le.1 (h 4 (by norm_num)); have h5 := abs_le.1 (h 5 (by norm_num))
  have h6 := abs_le.1 (h 6 (by norm_num)); have h7 := abs_le.1 (h 7 (by norm_num))
  have h8 := abs_le.1 (h 8 (by norm_num))
  interval_cases i <;> simp [chainCarry, rippleIn, w] <;> omega

/-- STATUS: Halving modulo `2^N - 1` by a rotation of the limbs' low bits: twice the result is the
input. -/
theorem mixHalf_modEq (hL : 0 < L) (hw : ∀ i < L, 0 < mixWidth N L i) (x : ℕ → ℤ) :
    2 * mixVal N L (mixHalf L (mixWidth N L) x) ≡ mixVal N L x [ZMOD 2 ^ N - 1] := by
  have := modEq_move (mixLayout (N := N) hL) hL (mix_wrap hL) x fun i => -(x ((i + 1) % L) % 2)
  rw [mixVal, ← valAt_smul, valAt_congr]
  · exact this
  · intro i hi
    have hp : (2 : ℤ) ^ mixWidth N L i = 2 * 2 ^ (mixWidth N L i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (hw i hi)]
    have h2 := Int.mul_ediv_add_emod (x i) 2
    rw [mixHalf, hp]
    split_ifs with h0
    · rw [Nat.sub_add_cancel hL, Nat.mod_self, ← h0]; linear_combination h2
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.mod_eq_of_lt hi]; linear_combination h2

/-- Halving takes a limb in `[-2 r, 2^w + s]` to one in `[-r, 2^w + s]`. -/
theorem mixHalf_bound {w : ℕ → ℕ} {x : ℕ → ℤ} {i : ℕ} (hw : 0 < w i) {r s : ℤ} (hs : 0 ≤ s)
    (h : -(2 * r) ≤ x i ∧ x i ≤ 2 ^ w i + s) :
    -r ≤ mixHalf L w x i ∧ mixHalf L w x i ≤ 2 ^ w i + s := by
  have hp : (2 : ℤ) ^ w i = 2 * 2 ^ (w i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have h0 : (0 : ℤ) < 2 ^ (w i - 1) := by positivity
  rw [mixHalf]
  rcases Int.emod_two_eq_zero_or_one (x ((i + 1) % L)) with e | e <;> rw [e] <;> omega

/-! ## Eighteen signed limbs of 29 bits, 32-bit multipliers, 64-bit columns -/

/-- STATUS: Eighteen signed limbs of 29 bits (`t^18 = 2`): with one factor reduced
(`|limb| ≤ 2^28 + 2^7`) and the other up to `3.5 · 2^28`, the columns fit signed 64-bit words and two
rounding carries give a reduced result with the right value. -/
theorem eighteen_mul {a b : ℕ → ℤ} (ha : ∀ i < 18, |a i| ≤ 7 * 2 ^ 27)
    (hb : ∀ i < 18, |b i| ≤ 2 ^ 28 + 2 ^ 7) :
    let col := wrapMul 2 18 a b
    let r := parCarryC 2 18 (fun _ => 29) (parCarryC 2 18 (fun _ => 29) col)
    (∀ k < 18, |col k| + 2 ^ 28 < 2 ^ 63) ∧ (∀ k < 18, |r k| ≤ 2 ^ 28 + 2 ^ 7) ∧
    valAt 18 (fun i => 29 * i) r
      ≡ valAt 18 (fun i => 29 * i) a * valAt 18 (fun i => 29 * i) b [ZMOD (2 ^ 521 - 1 : ℕ)] := by
  intro col r
  let B := wrapMul 2 18 (fun _ => (7 * 2 ^ 27 : ℤ)) (fun _ => 2 ^ 28 + 2 ^ 7)
  have hB : ∀ k < 18, B k + 2 ^ 28 < 2 ^ 63 ∧
      parCarryCHi 2 18 (fun _ => 29) (parCarryCHi 2 18 (fun _ => 29) B) k ≤ 2 ^ 28 + 2 ^ 7 := by
    decide +kernel
  have h1 : ∀ k < 18, |col k| ≤ B k := fun k hk => abs_wrapMul_le (by norm_num) ha hb hk
  have h2 := fun k hk => parCarryC_bound (w := fun _ => 29) (c := 2) (by norm_num)
    (fun _ _ => by norm_num) (by norm_num) h1 (i := k) hk
  have h3 := fun k hk => parCarryC_bound (w := fun _ => 29) (c := 2) (by norm_num)
    (fun _ _ => by norm_num) (by norm_num) h2 (i := k) hk
  refine ⟨fun k hk => by have := h1 k hk; have := hB k hk; linarith,
    fun k hk => (h3 k hk).trans (hB k hk).2, ?_⟩
  exact ((parCarryC_modEq (uniformLayout 29) (by norm_num) two_pow_522.2 _).trans
    (parCarryC_modEq (uniformLayout 29) (by norm_num) two_pow_522.2 _)).trans
    (valAt_wrapMul two_pow_522.2 a b)

/-- Limbs of `2^29` in both factors do not fit. -/
example : 2 ^ 63 ≤ wrapMul 2 18 (fun _ => (2 ^ 29 : ℤ)) (fun _ => 2 ^ 29) 0 := by decide +kernel

end NistP.Limbs
