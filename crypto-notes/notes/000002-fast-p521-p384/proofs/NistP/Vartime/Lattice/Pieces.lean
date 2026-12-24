import NistP.Vartime.Lattice.Words
import Mathlib.Tactic.LinearCombination
/-! # The words of a round of the lattice reduction -/
namespace NistP.Vartime.Lattice
open Isa

/-- The word `hi` shifted up, filled from `lo`. -/
def win (hi lo up : W) : W := hi <<< (up.toNat % 64) ||| (lo >>> 1) >>> ((~~~up).toNat % 64)

theorem win_nat (hi lo : W) {up : W} (h : up.toNat ≤ 63) :
    (win hi lo up).toNat = 2 ^ up.toNat * (hi.toNat % 2 ^ (64 - up.toNat)) + lo.toNat / 2 ^ (64 - up.toNat) := by
  have e : (~~~up).toNat % 64 = 63 - up.toNat := by rw [BitVec.toNat_not]; omega
  generalize hu : up.toNat = u at *
  have p : 2 ^ 64 = 2 ^ u * 2 ^ (64 - u) := by rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have lt : lo.toNat / 2 ^ (64 - u) < 2 ^ u := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← p]; exact lo.isLt)
  rw [win, e, hu, Nat.mod_eq_of_lt (show u < 64 by omega), BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, ← Nat.shiftRight_add, show 1 + (63 - u) = 64 - u by omega, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    p, Nat.mul_comm hi.toNat, Nat.mul_mod_mul_left, Nat.two_pow_add_eq_or_of_lt lt]

theorem or_top {a b : W} (h : a ||| b ≠ 0) : Top (max (a.toNat : ℤ) b.toNat) (63 - (lz (a ||| b)).toNat) ∧ (lz (a ||| b)).toNat ≤ 63 := by
  obtain ⟨⟨t1, t2⟩, t3⟩ := top_lz h
  generalize 63 - (lz (a ||| b)).toNat = k at *
  rw [BitVec.toNat_or] at t1 t2
  refine ⟨⟨?_, max_lt (lt_of_le_of_lt (by exact_mod_cast Nat.left_le_or) t2) (lt_of_le_of_lt (by exact_mod_cast Nat.right_le_or) t2)⟩, t3⟩
  by_contra c
  obtain ⟨c1, c2⟩ := max_lt_iff.1 (not_le.1 c)
  exact absurd (Nat.or_lt_two_pow (x := a.toNat) (y := b.toNat) (n := k) (by exact_mod_cast c1) (by exact_mod_cast c2)) (by exact_mod_cast not_lt.2 t1)

/-- The top 127 bits, out of two windows. -/
def join (x x1 : W) : ℤ := x.toNat * (2 : ℤ) ^ 63 + (x1 >>> 1).toNat

theorem join_div (x x1 : W) : join x x1 / 2 ^ 63 = x.toNat := by
  have := x1.isLt
  rw [join, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem three {a2 a1 a0 up : W} {A r : ℤ} {j : ℕ} (h : up.toNat ≤ 63) (e : A = (a2.toNat * 2 ^ 128 + a1.toNat * 2 ^ 64 + a0.toNat) * 2 ^ j + r)
    (r0 : 0 ≤ r) (r1 : r < 2 ^ j) (lt : (a2.toNat : ℤ) < 2 * 2 ^ (63 - up.toNat)) :
    A / 2 ^ (j + 192 - up.toNat - 127) = join (win a2 a1 up) (win a1 a0 up) := by
  have e1 := win_nat a2 a1 h
  have e2 := win_nat a1 a0 h
  generalize up.toNat = u at *
  have p : 2 ^ u * 2 ^ (64 - u) = 2 ^ 64 := by rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have q : (2 : ℤ) ^ (j + 192 - u - 127) = 2 ^ j * (2 * ((2 ^ (64 - u) : ℕ) : ℤ)) := by
    push_cast; rw [← pow_succ', ← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
  rw [← pow_succ', show 63 - u + 1 = 64 - u by omega] at lt
  rw [Nat.mod_eq_of_lt (by exact_mod_cast lt)] at e1
  have m0 : 0 < 2 ^ (64 - u) := by positivity
  rw [q, join, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1, e2]
  generalize 2 ^ (64 - u) = m at *
  generalize 2 ^ u = m' at *
  have d1 := Nat.div_add_mod a1.toNat m
  have d0 := Nat.div_add_mod a0.toNat m
  have l0 := Nat.mod_lt a0.toNat m0
  generalize a1.toNat / m = b1 at *
  generalize a1.toNat % m = c1 at *
  generalize a0.toNat / m = b0 at *
  generalize a0.toNat % m = c0 at *
  have h2 := Nat.div_add_mod (m' * c1 + b0) (2 ^ 1)
  have h3 := Nat.mod_lt (m' * c1 + b0) (show 0 < 2 ^ 1 by norm_num)
  generalize (m' * c1 + b0) / 2 ^ 1 = z at *
  generalize (m' * c1 + b0) % 2 ^ 1 = bit at *
  zify at p d1 d0 l0 h2 h3 m0
  have j0 : (0 : ℤ) < 2 ^ j := by positivity
  have N : (a2.toNat * 2 ^ 128 + a1.toNat * 2 ^ 64 + a0.toNat : ℤ) = (((m' * a2.toNat + b1 : ℕ) : ℤ) * 2 ^ 63 + z) * (2 * m) + (bit * m + c0) := by
    push_cast
    linear_combination (-(a2.toNat : ℤ) * 2 ^ 64 - c1) * p - 2 ^ 64 * d1 - d0 - m * h2
  have b1' : (0 : ℤ) ≤ bit * m + c0 ∧ (bit * m + c0 : ℤ) + 1 ≤ 2 * m := 
    ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg _) m0.le) (Int.natCast_nonneg _), by
      have : (bit : ℤ) * m ≤ 1 * m := mul_le_mul_of_nonneg_right (by linarith) m0.le
      linarith⟩
  rw [e, N]
  generalize (((m' * a2.toNat + b1 : ℕ) : ℤ) * 2 ^ 63 + z) = X at *
  generalize (bit * m + c0 : ℤ) = y at *
  have := mul_le_mul_of_nonneg_right b1'.2 j0.le
  have := mul_nonneg b1'.1 j0.le
  have c0 : (0 : ℤ) < 2 ^ j * (2 * m) := mul_pos j0 (by linarith)
  exact le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul c0 (by linarith))) (Int.le_ediv_of_mul_le c0 (by linarith))

theorem three_top {a2 b2 : W} {A B ra rb : ℤ} {j : ℕ} (h : a2 ||| b2 ≠ 0) (ea : A = a2.toNat * 2 ^ j + ra) (eb : B = b2.toNat * 2 ^ j + rb)
    (a0 : 0 ≤ ra) (a1 : ra < 2 ^ j) (b0 : 0 ≤ rb) (b1 : rb < 2 ^ j) : Top (max A B) (63 - (lz (a2 ||| b2)).toNat + j) := by
  obtain ⟨⟨t1, t2⟩, -⟩ := or_top h
  obtain ⟨c1, c2⟩ := max_lt_iff.1 t2
  have j0 : (0 : ℤ) < 2 ^ j := by positivity
  rw [Top, pow_add]
  refine ⟨?_, max_lt (by nlinarith) (by nlinarith)⟩
  rcases le_max_iff.1 t1 with k | k
  exacts [le_max_of_le_left (by nlinarith), le_max_of_le_right (by nlinarith)]

def limitOf (d : W) : W := 2 * if d.ult 31 then d else 31

theorem limitOf_nat (d : W) : (limitOf d).toNat = 2 * min d.toNat 31 := by
  unfold limitOf
  split <;> rename_i h <;> simp [BitVec.ult] at h <;> simp [BitVec.toNat_mul] <;> omega

def low32 (w : W) : W := (w <<< 32).sshiftRight 32
def high32 (w : W) : W := (w - low32 w).sshiftRight 32

theorem int_ofInt {a : ℤ} (h : |a| < 2 ^ 63) : (BitVec.ofInt 64 a).toInt = a := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

theorem sar_ofInt {a : ℤ} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) (n : ℕ) : (BitVec.ofInt 64 a).sshiftRight n = .ofInt 64 (a / 2 ^ n) := by
  have : (BitVec.ofInt 64 a).toInt = a := by rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  rw [BitVec.sshiftRight_eq, this, Int.shiftRight_eq_div_pow]; simp

theorem unpack {p q : ℤ} (hp : |p| < 2 ^ 31) (hq : |q| < 2 ^ 31) : low32 (pack p q) = .ofInt 64 p ∧ high32 (pack p q) = .ofInt 64 q := by
  obtain ⟨p1, p2⟩ := abs_lt.1 hp
  obtain ⟨q1, q2⟩ := abs_lt.1 hq
  have e : low32 (pack p q) = .ofInt 64 p := by
    rw [low32, pack, ofInt_shl _ (by norm_num), ofInt_congr (b := 2 ^ 32 * p) (by omega), sar_ofInt (by omega) (by omega)]
    congr 1; omega
  refine ⟨e, ?_⟩
  rw [high32, e, pack, ← ofInt_sub, sar_ofInt (by omega) (by omega)]
  congr 1; omega

def carry (a b : W) : W := Op.eval (.carry 64) a b 0
def smulh (a b : W) : W := Op.eval .smulh a b 0

/-- The low and the high word of `2 ^ 63 v + p g + q h`. -/
def wideLo (v p q g h : W) : W := v <<< 63 + p * g + q * h
def wideHi (v p q g h : W) : W := v >>> 1 + smulh p g + (carry (v <<< 63) (p * g) &&& 1) + smulh q h + (carry (v <<< 63 + p * g) (q * h) &&& 1)

theorem add128 (a b c d : W) : (((a + c).toNat : ℤ) + (2 : ℤ) ^ 64 * (b + d + (carry a c &&& 1)).toNat) % 2 ^ 128 =
    (a.toNat + 2 ^ 64 * b.toNat + (c.toNat + 2 ^ 64 * d.toNat)) % 2 ^ 128 := by
  have := a.isLt; have := c.isLt
  have e : (carry a c &&& 1).toNat = (a.toNat + c.toNat) / 2 ^ 64 := by
    simp only [carry, Op.eval, W.ofBool]
    split <;> rename_i h <;> simp at h ⊢ <;> omega
  simp only [BitVec.toNat_add, e]; omega

theorem smul128 {P : ℤ} (hP : |P| < 2 ^ 63) (x : W) :
    (((BitVec.ofInt 64 P * x >>> 1).toNat : ℤ) + (2 : ℤ) ^ 64 * (smulh (.ofInt 64 P) (x >>> 1)).toNat) % 2 ^ 128 = (P * (x >>> 1).toNat) % 2 ^ 128 := by
  have lt : (x >>> 1).toNat < 2 ^ 63 := by have := x.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  generalize x >>> 1 = h at *
  have e : h.toInt = h.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have e1 : BitVec.ofInt 64 P * h = .ofInt 64 (P * h.toNat) := by rw [BitVec.ofInt_mul, ofInt_nat]
  rw [e1, smulh, Op.eval, int_ofInt hP, e, nat_ofInt, nat_ofInt]
  omega

theorem sign128 {lo hi : W} {t : ℤ} (e : ((lo.toNat : ℤ) + (2 : ℤ) ^ 64 * hi.toNat) % 2 ^ 128 = t % 2 ^ 128) (h : |t| < 2 ^ 127) :
    hi.sshiftRight 63 = mask (decide (t < 0)) ∧
      ((lo ^^^ mask (decide (t < 0))).toNat : ℤ) + (2 : ℤ) ^ 64 * (hi ^^^ mask (decide (t < 0))).toNat = mag t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have := lo.isLt; have := hi.isLt
  have s : hi.sshiftRight 63 = .ofInt 64 (hi.toInt / 2 ^ 63) := by rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]; simp
  rw [s, BitVec.toInt_eq_toNat_cond, mag]
  by_cases n : t < 0
  · simp only [n, decide_true, mask, ite_true, BitVec.xor_allOnes, BitVec.toNat_not]
    exact ⟨by rw [show (if 2 * hi.toNat < 2 ^ 64 then (hi.toNat : ℤ) else hi.toNat - (2 ^ 64 : ℕ)) / 2 ^ 63 = -1 by split <;> omega]; rfl, by omega⟩
  · simp only [n, decide_false, mask, Bool.false_eq_true, ite_false, BitVec.xor_zero]
    exact ⟨by rw [show (if 2 * hi.toNat < 2 ^ 64 then (hi.toNat : ℤ) else hi.toNat - (2 ^ 64 : ℕ)) / 2 ^ 63 = 0 by split <;> omega]; rfl,
      by simp; omega⟩

theorem turned_ofInt (p t : ℤ) : (BitVec.ofInt 64 p ^^^ mask (decide (t < 0))) - mask (decide (t < 0)) = .ofInt 64 (sg t * p) := by
  rw [turned, sg]; by_cases h : t < 0 <;> simp [h, BitVec.ofInt_neg]

/-- A row of the first run on the top 127 bits. -/
theorem wide_row {x x1 y y1 : W} {p q V : ℤ} (hp : |p| < 2 ^ 31) (hq : |q| < 2 ^ 31) (e : V = p * x.toNat + q * y.toNat) (V0 : 0 ≤ V) (V1 : V < 2 ^ 64) :
    let v := BitVec.ofInt 64 p * x + .ofInt 64 q * y
    (((wideLo v (.ofInt 64 p) (.ofInt 64 q) (x1 >>> 1) (y1 >>> 1)).toNat : ℤ) +
      (2 : ℤ) ^ 64 * (wideHi v (.ofInt 64 p) (.ofInt 64 q) (x1 >>> 1) (y1 >>> 1)).toNat) % 2 ^ 128 = (p * join x x1 + q * join y y1) % 2 ^ 128 := by
  intro v
  have ev : (v.toNat : ℤ) = V := by
    rw [show v = .ofInt 64 V by simp only [v, e, BitVec.ofInt_add, BitVec.ofInt_mul, ofInt_nat], nat_ofInt]; omega
  have a := smul128 (P := p) (by linarith) x1
  have b := smul128 (P := q) (by linarith) y1
  have c := add128 (v <<< 63) (v >>> 1) (.ofInt 64 p * x1 >>> 1) (smulh (.ofInt 64 p) (x1 >>> 1))
  have s : (((v <<< 63).toNat : ℤ) + (2 : ℤ) ^ 64 * (v >>> 1).toNat) = V * 2 ^ 63 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have d := add128 (v <<< 63 + .ofInt 64 p * x1 >>> 1) (v >>> 1 + smulh (.ofInt 64 p) (x1 >>> 1) + (carry (v <<< 63) (.ofInt 64 p * x1 >>> 1) &&& 1))
    (.ofInt 64 q * y1 >>> 1) (smulh (.ofInt 64 q) (y1 >>> 1))
  rw [wideLo, wideHi, show p * join x x1 + q * join y y1 = V * 2 ^ 63 + p * (x1 >>> 1).toNat + q * (y1 >>> 1).toNat by rw [e, join, join]; ring]
  have c' := Int.ModEq.trans c (Int.ModEq.add_left _ a)
  rw [s] at c'
  exact Int.ModEq.trans d (Int.ModEq.add c' b)

/-- The size of a signed word. -/
theorem size_ofInt {P : ℤ} (h : |P| < 2 ^ 63) :
    ((((BitVec.ofInt 64 P ^^^ (BitVec.ofInt 64 P).sshiftRight 63) - (BitVec.ofInt 64 P).sshiftRight 63).toNat : ℤ)) = |P| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have : (BitVec.ofInt 64 P).sshiftRight 63 = mask (decide (P < 0)) := by
    rw [sar_ofInt h1.le h2]
    by_cases n : P < 0
    · rw [show P / 2 ^ 63 = -1 by omega]; simp [n, mask]
    · rw [show P / 2 ^ 63 = 0 by omega]; simp [n, mask]
  rw [this, turned_ofInt, nat_ofInt, sg]
  rcases abs_cases P with ⟨e, s⟩ | ⟨e, s⟩ <;> rw [e] <;> split <;> omega

end NistP.Vartime.Lattice
