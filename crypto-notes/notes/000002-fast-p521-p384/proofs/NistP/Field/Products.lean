import NistP.Field.MixedRadix
import NistP.Field.ProductDefs

/-!
# Products of limb vectors

Each way of forming the columns with fewer multiplications is shown to give the same columns as the
schoolbook product, as integers. So with exact (double-word) products the bounds of the finished columns are
those of the schoolbook product, and intermediate sums may be computed modulo the word size. On 52-bit
multiply-adds low and high halves are summed apart; `Ifma.lean` has the value of such forms
(`toep_halves`, `join_modEq`).

Toeplitz products by blocks are from Winograd (1980), Fan and Hasan (IEEE TC 2007, binary fields) and, for `2^521 - 1`, Ali and Cenk
(ePrint 2016/138). The symmetric product is arbitrary-degree Karatsuba (see Weimerskirch and Paar,
ePrint 2006/224, and Scott, ePrint 2015/1247), used for this prime by Granger and Scott (ePrint 2014/852)
after Granger and Moss (ePrint 2011/444).
-/
namespace NistP.Limbs
open Finset

variable {L : ℕ}

/-- In any ring with `t^L = c`, `wrapMul` is the product. -/
theorem wrapMul_ring {R : Type*} [CommRing R] {t : R} {c : ℤ} (ht : t ^ L = c) (a b : ℕ → ℤ) :
    ∑ k ∈ range L, (wrapMul c L a b k : R) * t ^ k
      = (∑ i ∈ range L, (a i : R) * t ^ i) * ∑ j ∈ range L, (b j : R) * t ^ j := by
  rw [← cyclic_mul (fun i j => if i + j < L then 1 else (c : R)) (fun i => t ^ i)]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    simp only [wrapMul, sumTo_eq]; push_cast
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    by_cases h : i ≤ k
    · have e : (k + L - i) % L = k - i := by
        rw [show k + L - i = k - i + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [e, h, hk]
    · have e : (k + L - i) % L = k + L - i := Nat.mod_eq_of_lt (by omega)
      have : ¬ i + (k + L - i) < L := by omega
      simp [e, h, this]
  · intro i hi j hj
    by_cases h : i + j < L
    · simp [h, Nat.mod_eq_of_lt h, pow_add]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ← pow_add, ← ht]
      simp only [h, ite_false]
      rw [← pow_add]; congr 1; omega

/-- STATUS: In a uniform radix `2^w` with `2^(w L) ≡ c (mod m)`, the product with wrapped terms times
`c` is the product modulo `m` (for `2^521 - 1`: nine limbs of 58 or eighteen of 29 bits, `c = 2`). -/
theorem valAt_wrapMul {w : ℕ} {c : ℤ} {m : ℕ} (h : (2 : ℤ) ^ (w * L) ≡ c [ZMOD m]) (a b : ℕ → ℤ) :
    valAt L (fun i => w * i) (wrapMul c L a b)
      ≡ valAt L (fun i => w * i) a * valAt L (fun i => w * i) b [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  simp only [valAt_eq, pow_mul]
  push_cast at h ⊢
  exact wrapMul_ring (by rw [← pow_mul, h]) a b

theorem two_pow_522 : (2 : ℤ) ^ (58 * 9) ≡ 2 [ZMOD (2 ^ 521 - 1 : ℕ)] ∧
    (2 : ℤ) ^ (29 * 18) ≡ 2 [ZMOD (2 ^ 521 - 1 : ℕ)] := by decide +kernel

theorem schoolMul_ring {R : Type*} [CommRing R] (t : R) (a b : ℕ → ℤ) {n : ℕ} (hn : 2 * L ≤ n + 1) :
    ∑ k ∈ range n, (schoolMul L a b k : R) * t ^ k
      = (∑ i ∈ range L, (a i : R) * t ^ i) * ∑ j ∈ range L, (b j : R) * t ^ j := by
  simp only [schoolMul, sumTo_eq]; push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun j i => (a i : R) * t ^ i * (b j * t ^ j))]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun k => k - i) (fun j => j + i) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp at hk ⊢; omega
  · intro j hj; simp at hj ⊢; omega
  · intro k hk; simp at hk ⊢; omega
  · intro j _; simp
  · intro k hk
    simp at hk
    obtain ⟨d, rfl⟩ : ∃ d, k = d + i := ⟨k - i, by omega⟩
    simp [pow_add]; ring

/-- STATUS: The `2 L - 1` schoolbook columns have the value of the product, exactly. -/
theorem valAt_schoolMul (w : ℕ) (a b : ℕ → ℤ) {n : ℕ} (hn : 2 * L ≤ n + 1) :
    valAt n (fun i => w * i) (schoolMul L a b)
      = valAt L (fun i => w * i) a * valAt L (fun i => w * i) b := by
  simpa only [valAt_eq, pow_mul, Int.cast_id] using schoolMul_ring ((2 : ℤ) ^ w) a b hn

/-! ## Toeplitz forms -/

/-- Multiplication in `ℤ[t]/(t^L - c)` is a Toeplitz matrix times a vector. -/
theorem wrapMul_eq_toep (c : ℤ) (a b : ℕ → ℤ) {k : ℕ} :
    wrapMul c L a b k = toep (wrapDiag c L b) L a k := by
  simp only [wrapMul, toep, sumTo_eq, wrapDiag]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  by_cases h : i ≤ k
  · have : (0 : ℤ) ≤ k - i := by omega
    simp only [h, this, ite_true]
    rw [show ((k : ℤ) - i).toNat = k - i by omega, mul_comm]
  · have : ¬ (0 : ℤ) ≤ k - i := by omega
    simp only [h, this, ite_false]
    rw [show ((k : ℤ) - i + L).toNat = k + L - i by omega]; ring

/-- Columns of zeros may be appended (eleven limbs as blocks of 4, 4 and 3, or of 6 and 5). -/
theorem toep_pad (T : ℤ → ℤ) {m n : ℕ} (h : m ≤ n) (x : ℕ → ℤ) (k : ℤ) :
    toep T n (fun j => if j < m then x j else 0) k = toep T m x k := by
  simp only [toep, sumTo_eq]
  rw [← sum_subset (range_mono h) fun j _ hj => by simp at hj; simp [hj.not_gt]]
  exact sum_congr rfl fun j hj => by simp [mem_range.1 hj]

theorem toep_split2 (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) (k : ℤ) :
    toep T (2 * n) x k = ∑ j ∈ range n, (T (k - j) * x j + T (k - j - n) * x (n + j)) := by
  simp only [toep, sumTo_eq, two_mul, sum_range_add, sum_add_distrib]
  congr 2; ext j; congr 2; push_cast; ring

theorem toep_split3 (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) (k : ℤ) :
    toep T (3 * n) x k = ∑ j ∈ range n,
      (T (k - j) * x j + T (k - j - n) * x (n + j) + T (k - j - n - n) * x (2 * n + j)) := by
  simp only [toep, sumTo_eq, show 3 * n = n + n + n by ring, sum_range_add, sum_add_distrib, two_mul]
  congr 1
  · congr 2; ext j; congr 2; push_cast; ring
  · congr 1; ext j; congr 2; push_cast; ring

/-- STATUS: A Toeplitz matrix-vector product of size `3 n` takes six block products of size `n`
instead of nine (differences on the vector's side), that is `6 n^2` word products: 54 for nine limbs,
96 for twelve, 216 for eighteen. -/
theorem toep3_eq (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) {I : ℕ} (hI : I < 3) (r : ℤ) :
    toep3 T n x I r = toep T (3 * n) x (I * n + r) := by
  rw [toep_split3]
  interval_cases I <;>
    simp only [toep3, toep, sumTo_eq, ← sum_add_distrib, ← sum_sub_distrib] <;>
    refine sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf

/-- STATUS: The three-way Toeplitz product with sums on the vector's side and differences on the
matrix's. -/
theorem toep3'_eq (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) {I : ℕ} (hI : I < 3) (r : ℤ) :
    toep3' T n x I r = toep T (3 * n) x (I * n + r) := by
  rw [toep_split3]
  interval_cases I <;>
    simp only [toep3', toep, sumTo_eq, ← sum_add_distrib] <;>
    refine sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf

/-- STATUS: A Toeplitz matrix-vector product of size `2 n` takes three block products instead of
four. -/
theorem toep2_eq (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) {I : ℕ} (hI : I < 2) (r : ℤ) :
    toep2 T n x I r = toep T (2 * n) x (I * n + r) := by
  rw [toep_split2]
  interval_cases I <;>
    simp only [toep2, toep, sumTo_eq, ← sum_add_distrib, ← sum_sub_distrib] <;>
    refine sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf

/-- STATUS: The two-way Toeplitz product with differences on the vector's side. -/
theorem toep2'_eq (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) {I : ℕ} (hI : I < 2) (r : ℤ) :
    toep2' T n x I r = toep T (2 * n) x (I * n + r) := by
  rw [toep_split2]
  interval_cases I <;>
    simp only [toep2', toep, sumTo_eq, ← sum_add_distrib, ← sum_sub_distrib] <;>
    refine sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf

theorem toep3By_eq {blk : (ℤ → ℤ) → (ℕ → ℤ) → ℤ} {n : ℕ} {r : ℤ} (h : ∀ T x, blk T x = toep T n x r)
    (T : ℤ → ℤ) (x : ℕ → ℤ) (I : ℕ) : toep3By blk T n x I = toep3 T n x I r := by
  rw [show blk = fun (T : ℤ → ℤ) x => toep T n x r from funext₂ h]; rfl

theorem toep2By'_eq {blk : (ℤ → ℤ) → (ℕ → ℤ) → ℤ} {n : ℕ} {r : ℤ} (h : ∀ T x, blk T x = toep T n x r)
    (T : ℤ → ℤ) (x : ℕ → ℤ) (I : ℕ) : toep2By' blk T n x I = toep2' T n x I r := by
  rw [show blk = fun (T : ℤ → ℤ) x => toep T n x r from funext₂ h]; rfl

/-- STATUS: The nine columns of a product modulo `2^521 - 1` in radix `2^58` by 54 word products. -/
theorem toep3_nine (a b : ℕ → ℤ) {k : ℕ} (hk : k < 9) :
    toep3 (wrapDiag 2 9 b) 3 a (k / 3) (k % 3 : ℕ) = wrapMul 2 9 a b k := by
  rw [toep3_eq _ _ _ (by omega), wrapMul_eq_toep]; congr 1; omega

/-- STATUS: Eleven limbs padded with a zero to blocks of 4, 4 and 4. (Without the zero terms and the
twelfth column 88 products remain: `count_toeplitz`.) -/
theorem toep3_eleven (a b : ℕ → ℤ) {k : ℕ} (hk : k < 11) :
    toep3 (wrapDiag 2 11 b) 4 (padTo 11 0 a) (k / 4) (k % 4 : ℕ) = wrapMul 2 11 a b k := by
  unfold padTo
  rw [toep3_eq _ _ _ (by omega), wrapMul_eq_toep, toep_pad _ (by omega)]; congr 1; omega

/-- STATUS: Eleven limbs padded with a zero to blocks of 6 and 6. (Without the zero terms and the twelfth
column 36 + 30 + 30 = 96 products remain: `count_toeplitz`.) -/
theorem toep2_eleven (a b : ℕ → ℤ) {k : ℕ} (hk : k < 11) :
    toep2 (wrapDiag 2 11 b) 6 (padTo 11 0 a) (k / 6) (k % 6 : ℕ) = wrapMul 2 11 a b k := by
  unfold padTo
  rw [toep2_eq _ _ _ (by omega), wrapMul_eq_toep, toep_pad _ (by omega)]; congr 1; omega

/-- STATUS: Eleven limbs with one cut and with two, the differences on the vector's side, as on 52-bit
multipliers: the columns of the product in `ℤ[t]/(t^11 - 2)`. -/
theorem cuts_eleven (a b : ℕ → ℤ) {k : ℕ} (hk : k < 11) :
    oneCut 0 a b k = wrapMul 2 11 a b k ∧ twoCuts 0 a b k = wrapMul 2 11 a b k := by
  have h : oneCut 0 a b k = wrapMul 2 11 a b k := by
    unfold oneCut padTo
    rw [toep2'_eq _ _ _ (by omega), wrapMul_eq_toep, toep_pad _ (by omega)]; congr 1; omega
  refine ⟨h, Eq.trans (toep2By'_eq (r := (k % 6 : ℕ)) (fun T x => ?_) _ _ _) h⟩
  rw [toep2'_eq _ _ _ (by omega)]; congr 1; omega

/-! ## Symmetric forms -/

theorem sum_involution_pairs (σ : ℕ → ℕ) (hσ : ∀ i < L, σ i < L) (hσσ : ∀ i < L, σ (σ i) = i)
    (f : ℕ → ℤ) : ∑ i ∈ range L, f i
      = ∑ i ∈ range L, if i < σ i then f i + f (σ i) else if i = σ i then f i else 0 := by
  have h1 : ∑ i ∈ range L, (if σ i < i then f i else 0)
      = ∑ i ∈ range L, if i < σ i then f (σ i) else 0 :=
    sum_nbij' σ σ (fun i hi => mem_range.2 (hσ i (mem_range.1 hi)))
      (fun i hi => mem_range.2 (hσ i (mem_range.1 hi))) (fun i hi => hσσ i (mem_range.1 hi))
      (fun i hi => hσσ i (mem_range.1 hi)) fun i hi => by rw [hσσ i (mem_range.1 hi)]
  have h2 : ∑ i ∈ range L, f i = ∑ i ∈ range L, (if σ i < i then f i else 0)
      + ∑ i ∈ range L, if σ i < i then 0 else f i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h2, h1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem mixWrap_comm (N L i j : ℕ) : mixWrap N L i j = mixWrap N L j i := by
  simp [mixWrap, add_comm]

theorem partner_partner {i k : ℕ} (hi : i < L) (hk : k < L) :
    (k + L - (k + L - i) % L) % L = i := by
  have hj : (k + L - i) % L < L := Nat.mod_lt _ (by omega)
  have := add_sub_mod hj hi
  rwa [add_comm ((k + L - i) % L) i, sub_add_mod hi hk] at this

/-- STATUS: The symmetric product, `a i b j + a j b i = a i b i + a j b j - (a i - a j)(b i - b j)`,
gives the same columns from `L (L + 1) / 2` products: 45 for nine limbs, 66 for eleven. -/
theorem symMul_eq (N : ℕ) (a b : ℕ → ℤ) {k : ℕ} (hk : k < L) :
    symMul N L a b k = mixMul N L a b k := by
  rw [mixMul, symMul, sumTo_eq, sumTo_eq, sum_involution_pairs (fun i => (k + L - i) % L)
    (fun i hi => Nat.mod_lt _ (by omega)) (fun i hi => partner_partner hi hk) 
    (fun i => mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L)))]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [partner_partner (mem_range.1 hi) hk, mixWrap_comm N L ((k + L - i) % L) i]
  split_ifs with h1 h2
  · ring
  · rw [← h2]
  · rfl

/-- STATUS: A square takes each cross product once, against a doubled limb. -/
theorem mixSqr_eq (N : ℕ) (a : ℕ → ℤ) {k : ℕ} (hk : k < L) :
    mixSqr N L a k = mixMul N L a a k := by
  rw [← symMul_eq N a a hk, mixSqr, symMul, sumTo_eq, sumTo_eq]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs
  · ring
  · rfl
  · rfl

theorem partner_eq {i k : ℕ} (hi : i < L) (hk : k < L) :
    (k + L - i) % L = if i ≤ k then k - i else k + L - i := by
  split_ifs
  · rw [show k + L - i = k - i + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem wrapMul_eq_cyclic (c : ℤ) (a b : ℕ → ℤ) {k : ℕ} (hk : k < L) : wrapMul c L a b k
    = ∑ i ∈ range L, (if i ≤ k then 1 else c) * (a i * b ((k + L - i) % L)) := by
  rw [wrapMul, sumTo_eq]
  exact sum_congr rfl fun i hi => by rw [partner_eq (mem_range.1 hi) hk]; split_ifs <;> simp

/-- STATUS: A square in `ℤ[t]/(t^L - c)` takes each cross product once, against a doubled limb. -/
theorem wrapSqr_eq (c : ℤ) (a : ℕ → ℤ) {k : ℕ} (hk : k < L) : wrapSqr c L a k = wrapMul c L a a k := by
  rw [wrapMul_eq_cyclic c a a hk, wrapSqr, sumTo_eq, sum_involution_pairs (fun i => (k + L - i) % L)
    (fun i hi => Nat.mod_lt _ (by omega)) (fun i hi => partner_partner hi hk)
    (fun i => (if i ≤ k then 1 else c) * (a i * a ((k + L - i) % L)))]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hw : ((k + L - i) % L ≤ k) = (i ≤ k) := by
    rw [partner_eq hi hk]; split_ifs <;> simp <;> omega
  simp only [partner_partner hi hk, hw]
  by_cases h1 : i < (k + L - i) % L
  · simp only [h1, ite_true]; ring
  · by_cases h2 : i = (k + L - i) % L
    · simp only [← h2, lt_irrefl, ite_false, ite_true]
    · simp only [h1, h2, ite_false]

/-- STATUS: With every limb cut in halves, `a = a₀ + H a₁`, a column is made of three sums of
half-size products (nine words of 58 bits by 32-bit multipliers, `H = 2^29`). -/
theorem mixMul_halves (N : ℕ) (H : ℤ) (a₀ a₁ b₀ b₁ : ℕ → ℤ) (k : ℕ) :
    mixMul N L (fun i => a₀ i + H * a₁ i) (fun i => b₀ i + H * b₁ i) k
      = mixMul N L a₀ b₀ k
        + H * (mixMul N L (fun i => a₀ i + a₁ i) (fun i => b₀ i + b₁ i) k
          - mixMul N L a₀ b₀ k - mixMul N L a₁ b₁ k)
        + H ^ 2 * mixMul N L a₁ b₁ k := by
  simp only [mixMul, sumTo_eq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- STATUS: A square of eighteen limbs (`t^18 = c`) by three squares of nine: 3 · 45 products for 171. -/
theorem evenOddSqr_eighteen (c : ℤ) (a : ℕ → ℤ) {k : ℕ} (hk : k < 18) :
    evenOddSqr c 9 a k = wrapMul c 18 a a k := by
  interval_cases k <;> simp [evenOddSqr, wrapSqr, wrapMul, sumTo] <;> ring

/-- STATUS: A square of eleven limbs as one limb and two blocks of five gives the columns of the square. -/
theorem blockSqr11_eq (c : ℤ) (a : ℕ → ℤ) {k : ℕ} (hk : k < 11) :
    blockSqr11 c a k = wrapMul c 11 a a k := by
  interval_cases k <;> simp [blockSqr11, schoolSqr, wrapMul, sumTo] <;> ring

/-- STATUS: One level of Karatsuba on eight limbs (P-384 in radix `2^48`), with sums or with
differences, gives the schoolbook columns: 48 products for 64. -/
theorem karaMul_eight {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℕ → ℤ) {k : ℕ} (hk : k < 15) :
    karaMul σ 4 a b k = schoolMul 8 a b k := by
  rcases hσ with rfl | rfl <;> interval_cases k <;> simp [karaMul, schoolMul, sumTo] <;> ring

/-- The same on six limbs. -/
theorem karaMul_six {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℕ → ℤ) {k : ℕ} (hk : k < 11) :
    karaMul σ 3 a b k = schoolMul 6 a b k := by
  rcases hσ with rfl | rfl <;> interval_cases k <;> simp [karaMul, schoolMul, sumTo] <;> ring

set_option exponentiation.threshold 500 in
/-- STATUS: Six limbs at bits 0, 44, 87, 131, 174, 218 (half of an element of twelve): the symmetric form on
three pairs of limbs gives the product. -/
theorem valAt_pairsMul (a b : ℕ → ℤ) : valAt 11 (mixPos 522 12) (pairsMul a b)
    = valAt 6 (mixPos 522 12) a * valAt 6 (mixPos 522 12) b := by
  simp [valAt, sumTo, pairsMul, pairMul, mixPos]
  ring

/-- STATUS: One element of twelve limbs across three four-lane vectors: lane rotations of `(a, 2a)`
times broadcast limbs give the product in `ℤ[t]/(t^12 - 2)`. -/
theorem laneMul_eq (a b : ℕ → ℤ) {v l : ℕ} (hv : v < 3) (hl : l < 4) :
    laneMul a b v l = wrapMul 2 12 a b (3 * l + v) := by
  interval_cases v <;> interval_cases l <;> simp [laneMul, laneRot, wrapMul, sumTo] <;> ring

/-- STATUS: A square of eleven limbs as products of windows around a centre limb. -/
theorem windowSqr_eleven (c : ℤ) (x : ℕ → ℤ) {h : ℕ} (hh : h < 11) :
    windowSqr c 5 x h = wrapMul c 11 x x (2 * h % 11) := by
  interval_cases h <;> simp [windowSqr, wrapMul, sumTo] <;> ring

end NistP.Limbs
