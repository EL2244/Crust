import GyreHelped.Statement.Ahead
/-! # Ahead: codes between bits and numbers

The proof of Ahead moves a lane's hidden values by changing the bits and trits that make them. This file gives the codes
that it needs. The value of `n` bits is a bijection onto `[0, 2ⁿ)`, so a number below `2ⁿ` has one list of bits. From it come
the bits of an element of `ℤ/q` (23 bits, with a value below `q`) and of `ℤ/16` (four bits), and the digits of the 576
values of a coefficient of `m` (two trits and six bits) and of the 18 values of a coefficient of `m'` (two trits and a
bit). -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

/-! ## The value of a list of bits -/

/-- The value of `n` bits, as a bijection onto the numbers below `2ⁿ`. -/
def valueEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem valueEquiv_val {n : ℕ} (b : Fin n → Bool) : ((valueEquiv n b : Fin (2 ^ n)) : ℕ) = value b := by
  rw [valueEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, value]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm) b i : Fin 2) = finTwoEquiv.symm (b i) := rfl
  rw [this]
  cases b i
  · have : finTwoEquiv.symm false = 0 := rfl
    simp [this]
  · have : finTwoEquiv.symm true = 1 := rfl
    simp [this]

theorem value_lt {n : ℕ} (b : Fin n → Bool) : value b < 2 ^ n := by
  rw [← valueEquiv_val]; exact (valueEquiv n b).2

/-- The `n` low bits of a number. -/
def bitsOf (n v : ℕ) : Fin n → Bool := (valueEquiv n).symm ⟨v % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

theorem value_bitsOf (n v : ℕ) : value (bitsOf n v) = v % 2 ^ n := by
  rw [← valueEquiv_val, bitsOf, Equiv.apply_symm_apply]

theorem bitsOf_value {n : ℕ} (b : Fin n → Bool) : bitsOf n (value b) = b := by
  rw [bitsOf, Equiv.symm_apply_eq]
  exact Fin.ext (by rw [valueEquiv_val]; exact Nat.mod_eq_of_lt (value_lt b))

/-! ## Elements of `ℤ/q` and of `ℤ/16` -/

/-- The 23 bits of an element of `ℤ/q`, whose value is below `q`. -/
def bitsTo23 (x : Fq) : Fin 23 → Bool := bitsOf 23 x.val

theorem value_bitsTo23 (x : Fq) : value (bitsTo23 x) = x.val := by
  rw [bitsTo23, value_bitsOf]
  exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt x) (by norm_num [q]))

theorem bitsTo23_value {b : Fin 23 → Bool} (h : value b < q) : bitsTo23 (value b : Fq) = b := by
  rw [bitsTo23, ZMod.val_cast_of_lt h, bitsOf_value]

theorem cast_value_bitsTo23 (x : Fq) : (value (bitsTo23 x) : Fq) = x := by
  rw [value_bitsTo23, ZMod.natCast_zmod_val]

theorem value_bitsTo23_lt (x : Fq) : value (bitsTo23 x) < q := by
  rw [value_bitsTo23]; exact ZMod.val_lt x

/-- The four bits of an element of `ℤ/16`. -/
def uBits (u : ZMod 16) : Fin 4 → Bool := bitsOf 4 u.val

theorem cast_value_uBits (u : ZMod 16) : ((value (uBits u) : ℕ) : ZMod 16) = u := by
  rw [uBits, value_bitsOf, Nat.mod_eq_of_lt (by simpa using ZMod.val_lt u), ZMod.natCast_zmod_val]

theorem uBits_value (b : Fin 4 → Bool) : uBits ((value b : ℕ) : ZMod 16) = b := by
  rw [uBits, ZMod.val_cast_of_lt (by simpa using value_lt b), bitsOf_value]

/-! ## The digits of `m` and of `m'` -/

/-- The place of a coefficient of `m` among its 576 values, from the digits of its two trits and its six bits. -/
def mIdx (d0 d1 : Fin 3) (v : Fin 6 → Bool) : Fin 576 :=
  ⟨d0 + 3 * d1 + 9 * value v, by have := d0.2; have := d1.2; have := value_lt v; norm_num at this; omega⟩

/-- The digits of the two trits and the six bits of a place among 576. -/
def mDigits (i : Fin 576) : Fin 3 × Fin 3 × (Fin 6 → Bool) :=
  (⟨i % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 3 % 3, Nat.mod_lt _ (by norm_num)⟩, bitsOf 6 (i / 9))

theorem mIdx_val (d0 d1 : Fin 3) (v : Fin 6 → Bool) : (mIdx d0 d1 v : ℕ) = d0 + 3 * d1 + 9 * value v := rfl

theorem mIdx_mDigits (i : Fin 576) : mIdx (mDigits i).1 (mDigits i).2.1 (mDigits i).2.2 = i := by
  apply Fin.ext
  have := i.2
  simp only [mIdx, mDigits, value_bitsOf]
  omega

theorem mDigits_mIdx (d0 d1 : Fin 3) (v : Fin 6 → Bool) : mDigits (mIdx d0 d1 v) = (d0, d1, v) := by
  have h0 := d0.2
  have h1 := d1.2
  have e0 : (d0 + 3 * d1 + 9 * value v : ℕ) % 3 = d0 := by omega
  have e1 : (d0 + 3 * d1 + 9 * value v : ℕ) / 3 % 3 = d1 := by omega
  have e2 : (d0 + 3 * d1 + 9 * value v : ℕ) / 9 = value v := by omega
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_)
  · exact e0
  · exact e1
  · show bitsOf 6 ((d0 + 3 * d1 + 9 * value v : ℕ) / 9) = v
    rw [e2, bitsOf_value]

/-- The place of a coefficient of `m'` among its 18 values, from the digits of its two trits and its bit. -/
def jIdx (d0 d1 : Fin 3) (b : Bool) : Fin 18 :=
  ⟨d0 + 3 * d1 + 9 * (if b then 1 else 0), by have := d0.2; have := d1.2; split <;> omega⟩

/-- The digits of the two trits and the bit of a place among 18. -/
def jDigits (j : Fin 18) : Fin 3 × Fin 3 × Bool :=
  (⟨j % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨j / 3 % 3, Nat.mod_lt _ (by norm_num)⟩, decide ((j : ℕ) / 9 = 1))

theorem jIdx_val (d0 d1 : Fin 3) (b : Bool) : (jIdx d0 d1 b : ℕ) = d0 + 3 * d1 + 9 * (if b then 1 else 0) := rfl

theorem jIdx_jDigits (j : Fin 18) : jIdx (jDigits j).1 (jDigits j).2.1 (jDigits j).2.2 = j := by
  apply Fin.ext
  have := j.2
  simp only [jIdx, jDigits, decide_eq_true_eq]
  split <;> omega

theorem jDigits_jIdx (d0 d1 : Fin 3) (b : Bool) : jDigits (jIdx d0 d1 b) = (d0, d1, b) := by
  have h0 := d0.2
  have h1 := d1.2
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_) <;> cases b <;> simp only [jDigits, jIdx] <;> simp <;> omega

end GyreHelped.Ahead
