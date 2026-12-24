import NistP.Protocol.Batch
import NistP.Protocol.LatticeExec
import Mathlib.Data.Int.Interval

/-!
# Lattice weights that pass their checks

A lattice weight exists only if its vector passes the check of sizes. With a basis that is reduced in the sense of
Lagrange, and the 128 random bits divided between the coefficients by the lengths of the two vectors, every string
passes at half the length of `n` plus 65 bits, for all challenges but a share `2^-122`. With Euclid's two vectors and 64 bits each, some strings do not.
-/
namespace NistP.Vartime
open Finset

/-- `(b, t)` and `(a, s)` are a basis of the pairs `(u, w)` with `w c = u` modulo `n`; the first is the shorter one, and
adding it to the second or subtracting it does not shorten the second. -/
structure Reduced (n : ℕ) (c a s b t : ℤ) : Prop where
  long : s * c ≡ a [ZMOD n]
  short : t * c ≡ b [ZMOD n]
  det : |a * t - b * s| = n
  le : b ^ 2 + t ^ 2 ≤ a ^ 2 + s ^ 2
  inner : 2 * |a * b + s * t| ≤ b ^ 2 + t ^ 2

/-- The number of random bits, of 128, for the coefficient of the shorter vector `(b, t)`. -/
def splitBits (a s b t : ℤ) : ℕ := 64 + Nat.log 16 (4 * (a ^ 2 + s ^ 2) / (b ^ 2 + t ^ 2)).toNat

/-- The weight of the lattice vector whose coefficients take `l` and `128 - l` bits of `z`, with the parities that
make both entries odd if the determinant is odd. -/
def splitWeight (n B : ℕ) (c a s b t : ℤ) (l z : ℕ) : Option ℤ :=
  latticeWeight n B c a s b t (parityCoeff l ((a + s) % 2) (z % 2 ^ l), parityCoeff (128 - l) ((b + t) % 2) (z / 2 ^ l))

/-- STATUS: Every challenge has a reduced basis. -/
theorem exists_reduced (n : ℕ) (c : ℤ) : ∃ a s b t, Reduced n c a s b t := by
  classical
  let P : ℕ → Prop := fun m => ∃ a s b t : ℤ, s * c ≡ a [ZMOD n] ∧ t * c ≡ b [ZMOD n] ∧ |a * t - b * s| = n ∧
    a ^ 2 + s ^ 2 + b ^ 2 + t ^ 2 = m
  have mk : ∀ a s b t : ℤ, s * c ≡ a [ZMOD n] → t * c ≡ b [ZMOD n] → |a * t - b * s| = n →
      P (a ^ 2 + s ^ 2 + b ^ 2 + t ^ 2).toNat :=
    fun a s b t h1 h2 h3 => ⟨a, s, b, t, h1, h2, h3, (Int.toNat_of_nonneg (by positivity)).symm⟩
  have ex : ∃ m, P m := ⟨_, mk n 0 c 1 (by simp [Int.ModEq]) (by simp) (by simp)⟩
  have least : ∀ a s b t : ℤ, s * c ≡ a [ZMOD n] → t * c ≡ b [ZMOD n] → |a * t - b * s| = n →
      (Nat.find ex : ℤ) ≤ a ^ 2 + s ^ 2 + b ^ 2 + t ^ 2 := fun a s b t h1 h2 h3 => by
    have := Nat.find_min' ex (mk a s b t h1 h2 h3)
    have h0 : 0 ≤ a ^ 2 + s ^ 2 + b ^ 2 + t ^ 2 := by positivity
    omega
  obtain ⟨a, s, b, t, h1, h2, h3, h4⟩ := Nat.find_spec ex
  rw [← h4] at least
  clear h4
  wlog hle : b ^ 2 + t ^ 2 ≤ a ^ 2 + s ^ 2 generalizing a s b t
  · exact this b t a s (fun _ _ _ _ x y z => (le_of_eq (by ring)).trans (least _ _ _ _ x y z)) h2 h1
      (by rw [← h3, abs_sub_comm]) (by linarith)
  have p := least (a + b) (s + t) b t (by simpa [add_mul] using h1.add h2) h2 (by rw [← h3]; congr 1; ring)
  have q := least (a - b) (s - t) b t (by simpa [sub_mul] using h1.sub h2) h2 (by rw [← h3]; congr 1; ring)
  exact ⟨a, s, b, t, h1, h2, h3, hle, by rcases abs_cases (a * b + s * t) with h | h <;> nlinarith [h.1]⟩

private theorem box {A B D : ℤ} (hA : 0 ≤ A) (hD : 0 ≤ D) (h1 : A ≤ 4 * B) (h2 : B ≤ 4 * A)
    (h : 2 * D ≤ A ∧ A ≤ B ∨ 8 * D ≤ A) : (A + B + 2 * D) ^ 2 ≤ 16 * (A * B - D ^ 2) := by
  have hB : 0 ≤ B := by linarith
  rcases h with ⟨h3, h4⟩ | h3
  · nlinarith [mul_nonneg hA (sub_nonneg.2 h3), mul_nonneg hD (sub_nonneg.2 h3), mul_nonneg hB (sub_nonneg.2 h3),
      mul_nonneg hA (sub_nonneg.2 h4), mul_nonneg hB (sub_nonneg.2 h2), mul_nonneg hA hB]
  · nlinarith [mul_nonneg hA (sub_nonneg.2 h3), mul_nonneg hD (sub_nonneg.2 h3), mul_nonneg hB (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg hA hB]

variable {n : ℕ} {c a s b t : ℤ}

private theorem Reduced.sq (h : Reduced n c a s b t) :
    (n : ℤ) ^ 2 = (a ^ 2 + s ^ 2) * (b ^ 2 + t ^ 2) - |a * b + s * t| ^ 2 := by
  rw [← h.det, sq_abs, sq_abs]; ring

/-- A combination with coefficients in a box whose sides suit the lengths of the two vectors. -/
private theorem Reduced.length_le (h : Reduced n c a s b t) {X Y x y : ℤ} (hY : 0 ≤ Y) (hXY : X = Y ∨ 4 * Y ≤ X)
    (h1 : X ^ 2 * (b ^ 2 + t ^ 2) ≤ 4 * (Y ^ 2 * (a ^ 2 + s ^ 2)))
    (h2 : Y ^ 2 * (a ^ 2 + s ^ 2) ≤ 4 * (X ^ 2 * (b ^ 2 + t ^ 2))) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    (x * b + y * a) ^ 2 + (x * t + y * s) ^ 2 ≤ 4 * (X * Y * n) := by
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  have e := h.sq
  have i := h.inner
  have le := h.le
  have d0 := abs_nonneg (a * b + s * t)
  have hxy : x * y * (a * b + s * t) ≤ X * Y * |a * b + s * t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]; gcongr
  have q1 : 0 ≤ a ^ 2 + s ^ 2 := by positivity
  have q2 : 0 ≤ b ^ 2 + t ^ 2 := by positivity
  have ex : x ^ 2 * (b ^ 2 + t ^ 2) ≤ X ^ 2 * (b ^ 2 + t ^ 2) :=
    mul_le_mul_of_nonneg_right (sq_le_sq.2 (by rwa [abs_of_nonneg hX])) q2
  have ey : y ^ 2 * (a ^ 2 + s ^ 2) ≤ Y ^ 2 * (a ^ 2 + s ^ 2) :=
    mul_le_mul_of_nonneg_right (sq_le_sq.2 (by rwa [abs_of_nonneg hY])) q1
  have l : (x * b + y * a) ^ 2 + (x * t + y * s) ^ 2 =
      x ^ 2 * (b ^ 2 + t ^ 2) + y ^ 2 * (a ^ 2 + s ^ 2) + 2 * (x * y * (a * b + s * t)) := by ring
  generalize |a * b + s * t| = d at *
  generalize a ^ 2 + s ^ 2 = p at *
  generalize b ^ 2 + t ^ 2 = q at *
  have k := box (A := X ^ 2 * q) (B := Y ^ 2 * p) (D := X * Y * d) (by positivity) (by positivity) h1 h2 (by
    rcases hXY with rfl | h4
    · exact .inl ⟨by nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.2 i)], mul_le_mul_of_nonneg_left le (sq_nonneg X)⟩
    · refine .inr ?_
      calc 8 * (X * Y * d) = X * (4 * Y) * (2 * d) := by ring
        _ ≤ X * X * q := by gcongr
        _ = _ := by ring)
  have : X ^ 2 * q + Y ^ 2 * p + 2 * (X * Y * d) ≤ 4 * (X * Y * n) :=
    (abs_le_of_sq_le_sq' (k.trans_eq (by linear_combination -16 * X ^ 2 * Y ^ 2 * e)) (by positivity)).2
  linarith

private theorem parityCoeff_abs {h z : ℕ} {p : ℤ} (h0 : 0 < h) (hz : z < 2 ^ h) :
    |parityCoeff h (p % 2) z| ≤ 2 ^ h ∧ parityCoeff h (p % 2) z % 2 = p % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have : (z : ℤ) < 2 ^ (k + 1) := by exact_mod_cast hz
  simp only [parityCoeff, Nat.add_sub_cancel, abs_le, pow_succ] at *
  omega

private theorem odd_of {x y : ℤ} (d : (a * t - b * s) % 2 = 1) (hx : x % 2 = (a + s) % 2) (hy : y % 2 = (b + t) % 2) :
    (x * b + y * a) % 2 = 1 ∧ (x * t + y * s) % 2 = 1 := by
  rw [Int.add_emod, Int.mul_emod x, Int.mul_emod y, Int.add_emod (x * t), Int.mul_emod x, Int.mul_emod y, hx, hy,
    Int.add_emod a, Int.add_emod b]
  rw [Int.sub_emod, Int.mul_emod a, Int.mul_emod b] at d
  rcases Int.emod_two_eq_zero_or_one a with ea | ea <;> rcases Int.emod_two_eq_zero_or_one b with eb | eb <;>
    rcases Int.emod_two_eq_zero_or_one s with es | es <;> rcases Int.emod_two_eq_zero_or_one t with et | et <;>
    simp [ea, eb, es, et] at d ⊢

/-- STATUS: If the determinant is odd, the parities of `splitWeight` make both entries of the vector odd. -/
theorem latticeVector_odd (d : (a * t - b * s) % 2 = 1) (l l' z z' : ℕ) :
    let v := latticeVector a s b t (parityCoeff l ((a + s) % 2) z) (parityCoeff l' ((b + t) % 2) z')
    v.1 % 2 = 1 ∧ v.2 % 2 = 1 :=
  odd_of d (by simp only [parityCoeff]; omega) (by simp only [parityCoeff]; omega)

/-- STATUS: Let the basis be reduced, `n` odd and below `2^(2 h)`, and the shorter vector not below `√n / 2^63` in length.
Then every string of 128 bits gives a weight with the bound `2^(h + 65)` on both entries. -/
theorem Reduced.splitWeight_isSome (r : Reduced n c a s b t) (odd : n % 2 = 1) {h : ℕ} (hn : n < 2 ^ (2 * h))
    (big : (n : ℤ) < 2 ^ 126 * (b ^ 2 + t ^ 2)) {z : ℕ} (hz : z < 2 ^ 128) :
    (splitWeight n (2 ^ (h + 65)) c a s b t (splitBits a s b t) z).isSome := by
  have n0 : (0 : ℤ) < n := by omega
  have q0 : 0 < b ^ 2 + t ^ 2 := by by_contra! k; nlinarith
  have e := r.sq
  have i := r.inner
  have le := r.le
  have d0 := abs_nonneg (a * b + s * t)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * (a ^ 2 + s ^ 2) / (b ^ 2 + t ^ 2) by positivity)
  have m4 : (4 : ℤ) ≤ m := hm ▸ (Int.le_ediv_iff_mul_le q0).2 (by linarith)
  have lo : (16 : ℤ) ^ Nat.log 16 m * (b ^ 2 + t ^ 2) ≤ 4 * (a ^ 2 + s ^ 2) :=
    (Int.le_ediv_iff_mul_le q0).1 (by rw [hm]; exact_mod_cast Nat.pow_log_le_self 16 (by omega))
  have hi : 4 * (a ^ 2 + s ^ 2) < (16 : ℤ) ^ (Nat.log 16 m + 1) * (b ^ 2 + t ^ 2) :=
    (Int.ediv_lt_iff_lt_mul q0).1 (by rw [hm]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m)
  rw [splitWeight, splitBits, hm, Int.toNat_natCast]
  generalize Nat.log 16 m = k at *
  have k63 : k ≤ 63 := by
    by_contra! k64
    have h16 : (16 : ℤ) ^ 64 ≤ 16 ^ k := pow_le_pow_right₀ (by norm_num) k64
    have h1 : 16 ^ 64 * (b ^ 2 + t ^ 2) ≤ 4 * (a ^ 2 + s ^ 2) := (mul_le_mul_of_nonneg_right h16 q0.le).trans lo
    have h2 : (n : ℤ) ^ 2 < (2 ^ 126 * (b ^ 2 + t ^ 2)) ^ 2 := pow_lt_pow_left₀ big n0.le two_ne_zero
    generalize |a * b + s * t| = d at *
    generalize a ^ 2 + s ^ 2 = p at *
    generalize b ^ 2 + t ^ 2 = q at *
    nlinarith [mul_le_mul_of_nonneg_right h1 q0.le, mul_self_le_mul_self (by positivity) i]
  obtain ⟨j, hj⟩ : ∃ j, 64 = k + j := ⟨64 - k, by omega⟩
  have j0 : 0 < j := by omega
  rw [show 128 - (64 + k) = j by omega]
  have ⟨x1, x2⟩ := parityCoeff_abs (p := a + s) (show 0 < 64 + k by omega) (Nat.mod_lt z (Nat.two_pow_pos _))
  have ⟨y1, y2⟩ := parityCoeff_abs (p := b + t) j0 (z := z / 2 ^ (64 + k))
    (Nat.div_lt_of_lt_mul (by rwa [← pow_add, show 64 + k + j = 128 by omega]))
  have eX : (2 : ℤ) ^ (64 + k) = 4 ^ k * 2 ^ j := by
    rw [show 64 + k = 2 * k + j by omega, pow_add, pow_mul]; norm_num
  have e16 : ((4 : ℤ) ^ k) ^ 2 = 16 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have Y0 : (0 : ℤ) < 2 ^ j := by positivity
  have len := r.length_le Y0.le (X := 2 ^ (64 + k)) (by
      rw [eX]
      rcases k with _ | k
      · exact .inl (by simp)
      · exact .inr (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) k.succ_ne_zero) Y0.le))
    (by rw [eX, mul_pow, e16]; nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg ((2 : ℤ) ^ j))])
    (by rw [eX, mul_pow, e16]; rw [pow_succ 16] at hi; nlinarith [mul_le_mul_of_nonneg_left hi.le (sq_nonneg ((2 : ℤ) ^ j))])
    x1 y1
  rw [← pow_add, show 64 + k + j = 128 by omega] at len
  have hB : 4 * ((2 : ℤ) ^ 128 * n) < (2 ^ (h + 65)) ^ 2 := by
    have : (n : ℤ) < 2 ^ (2 * h) := by exact_mod_cast hn
    rw [← pow_mul, show (h + 65) * 2 = 130 + 2 * h by ring, pow_add]
    linarith
  generalize parityCoeff (64 + k) _ _ = x at *
  generalize parityCoeff j _ _ = y at *
  have small {v : ℤ} (hv : v ^ 2 < (2 ^ (h + 65)) ^ 2) : v.natAbs < 2 ^ (h + 65) := by
    have := abs_lt_of_sq_lt_sq hv (by positivity)
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have w0 : x * t + y * s ≠ 0 := fun z0 => by
    have := (odd_of (by have := r.det; rcases abs_cases (a * t - b * s) with k | k <;> omega) x2 y2).2
    omega
  have rel : ((x * t + y * s) * c - (x * b + y * a)) % n = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    convert ((r.short.symm.dvd.mul_left x).add (r.long.symm.dvd.mul_left y)) using 1
    ring
  have su := small (v := x * b + y * a) (by linarith [sq_nonneg (x * t + y * s)])
  have sw := small (v := x * t + y * s) (by linarith [sq_nonneg (x * b + y * a)])
  simp only [latticeWeight, latticeVector, su, sw, w0, rel, ne_eq, not_false_eq_true, and_self, ite_true, Option.isSome_some]

/-- STATUS: (Lattice weights on the curves) Let `B = 2^257` on P-384 and `2^326` on P-521, and let each statement have a reduced basis for
its challenge `c`, with the bits divided by `splitBits`. Outside a share `2^-122` of the challenges every string of 128 bits gives
a weight `w` with `w` and `w c` below `B` in size, so that a batch of true statements passes for all strings. A batch with a false
statement passes for a share of at most `1 / 2^128`, whatever the challenges. -/
theorem batch_lattice_reduced (C : Curve) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ X : Finset C.S, #X * 2 ^ 122 ≤ C.n ∧ ∀ (D : ι → C.Point) (c a s b t : ι → ℤ),
      (∀ i, Reduced C.n (c i) (a i) (s i) (b i) (t i)) →
      let W := fun i (z : Fin (2 ^ 128)) => splitWeight C.n (2 ^ ((C.bits + 1) / 2 + 65)) (c i) (a i) (s i) (b i) (t i)
        (splitBits (a i) (s i) (b i) (t i)) z
      ((∀ i, (c i : C.S) ∉ X) → (∀ i, D i = 0) → ∀ z, Passes D W z) ∧ ((∃ j, D j ≠ 0) → share (Passes D W) ≤ 1 / 2 ^ 128) := by
  classical
  have hb := C.bits_large
  obtain ⟨w, hw⟩ : ∃ w, (C.bits + 1) / 2 = w + 63 := ⟨(C.bits + 1) / 2 - 63, by omega⟩
  have hn : C.n < 2 ^ (2 * (w + 63)) :=
    (C.n_lt_p.trans C.p_upper).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have up {k : ℕ} (hk : k ≤ C.bits - 1) : 2 ^ k < C.n := (Nat.pow_le_pow_right two_pos hk).trans_lt C.n_lower
  have odd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  let I : Finset ℤ := Ioc (-2 ^ w) (2 ^ w)
  refine ⟨(I ×ˢ I).image fun y => (y.1 : C.S) * (y.2 : C.S)⁻¹, ?_, fun D c a s b t r => ?_⟩
  · have : #I = 2 ^ (w + 1) := by
      rw [Int.card_Ioc, show (2 : ℤ) ^ w - -2 ^ w = (2 ^ (w + 1) : ℕ) by push_cast; ring, Int.toNat_natCast]
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product, this, ← pow_add, ← pow_add]
    exact (up (by omega)).le
  rw [hw]
  refine ⟨fun hc hD z => ?_, fun ⟨j, hj⟩ => ?_⟩
  · have ex i := (r i).splitWeight_isSome odd hn (z := z i) (hz := (z i).2) (by
      by_contra! k
      have hn' : (C.n : ℤ) < 2 ^ 126 * (2 ^ w) ^ 2 := by
        rw [← pow_mul, ← pow_add, show 126 + w * 2 = 2 * (w + 63) by ring]; exact_mod_cast hn
      have hb := abs_lt.1 (abs_lt_of_sq_lt_sq (a := b i) (b := 2 ^ w) (by nlinarith [sq_nonneg (t i)]) (by positivity))
      have ht := abs_lt.1 (abs_lt_of_sq_lt_sq (a := t i) (b := 2 ^ w) (by nlinarith [sq_nonneg (b i)]) (by positivity))
      have e : (t i : C.S) * c i = b i := by exact_mod_cast (ZMod.intCast_eq_intCast_iff ..).2 (r i).short
      have wn : (2 : ℤ) ^ w < C.n := by exact_mod_cast up (show w ≤ _ by omega)
      have zero {v : ℤ} (h : -2 ^ w < v ∧ v < 2 ^ w) (h0 : (v : C.S) = 0) : v = 0 :=
        Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h0) ((abs_lt.2 h).trans wn)
      have t0 : (t i : C.S) ≠ 0 := fun h0 => by
        have d := (r i).det
        rw [zero ht h0, zero hb (by rw [← e, h0, zero_mul])] at d
        have := C.two_lt_n
        simp at d
        omega
      exact hc i (mem_image.2 ⟨(b i, t i), by simp [I, hb.1, hb.2.le, ht.1, ht.2.le], by rw [← e]; field_simp⟩))
    exact ⟨fun i => Option.get _ (ex i), fun i => (Option.some_get _).symm, batch_complete hD _⟩
  · have d : a j * t j - b j * s j ≠ 0 := fun h0 => by
      have d := (r j).det
      have := C.two_lt_n
      simp [h0] at d
      omega
    exact (batch_lattice C.primeExponent hj (by rw [← pow_succ']; exact (up (by omega)).le) c a s b t _ _ d _ _).trans (by norm_num)

/-- STATUS: (Negative) With the two vectors that Euclid's algorithm leaves and 64 bits for each coefficient, the check of sizes refuses
strings at these bounds: on both curves, for the challenge `3^434`, the string `2^126 + 2^62` needs a larger bound. -/
theorem euclid_split_refused : ∀ C ∈ [params384, params521],
    let r := reducedBasis C.n (3 ^ 434 % C.n) C.n.sqrt
    let w := fun k => splitWeight C.n (2 ^ ((C.bits + 1) / 2 + k)) (3 ^ 434) r.a r.s r.b r.t 64 (2 ^ 126 + 2 ^ 62)
    w 65 = none ∧ (w 67).isSome := by decide +kernel

end NistP.Vartime
