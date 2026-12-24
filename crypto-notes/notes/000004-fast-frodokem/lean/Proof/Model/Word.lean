import Proof.Model.Small

/-!
# Words made of lanes

`of_lanes k f` is the word whose lane `j` is `f j`, for `j` below `k`. The operations on lanes
are instances of it.
-/

namespace FrodoAsm

theorem xor_eq_or_of_and_eq_zero {n : Nat} (a b : BitVec n) (h : a &&& b = 0#n) :
    a ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  revert this
  cases a.getLsbD i <;> cases b.getLsbD i <;> simp

/-! ## The builder -/

/-- The word of `M` bits whose lane `j` of `v` bits is `f j` for `j` below `k`. Bits above the
lanes are zero, and bits of lanes from position `M` are dropped. -/
def of_lanes {v M : Nat} : Nat → (Nat → BitVec v) → BitVec M
  | 0, _ => 0#M
  | k + 1, f => of_lanes k f ||| (f k).setWidth M <<< (v * k)

/-- Bit `i` is bit `i % v` of lane `i / v`. -/
theorem getLsbD_of_lanes {v M : Nat} (k : Nat) (f : Nat → BitVec v) (i : Nat) :
    (of_lanes k f : BitVec M).getLsbD i =
      (decide (i < M) && decide (i < v * k) && (f (i / v)).getLsbD (i % v)) := by
  induction k with
  | zero => simp [of_lanes]
  | succ k ih =>
    rw [of_lanes, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      Nat.mul_succ]
    by_cases hM : i < M
    · by_cases h : i < v * k
      · simp [hM, h, show i < v * k + v by omega]
      · by_cases h' : i < v * k + v
        · have hd : i / v = k :=
            Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
          have hm : i % v = i - v * k := by rw [Nat.mod_def, hd]
          simp [hM, h, h', hd, hm, show i - v * k < M by omega]
        · simp [h, h', BitVec.getLsbD_of_ge (f k) (i - v * k) (by omega)]
    · simp [hM]

/-- A field that lies in one lane is a field of that lane. -/
theorem bits_at_of_lanes_inside {v M r : Nat} (k : Nat) (f : Nat → BitVec v) (p w : Nat)
    (hw : p % v + w ≤ v) (hk : p / v < k) (hM : p + w ≤ M) :
    (bits_at (of_lanes k f : BitVec M) p w : BitVec r) = bits_at (f (p / v)) (p % v) w := by
  show BitVec.setWidth r _ = BitVec.setWidth r _
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := Nat.div_add_mod p v
  have hd : (p + i) / v = p / v :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
  have hm : (p + i) % v = p % v + i := by rw [Nat.mod_def, hd]; omega
  have hle : v * (p / v) + v ≤ v * k := Nat.mul_le_mul_left v hk
  simp only [BitVec.getLsbD_extractLsb', getLsbD_of_lanes, hd, hm, show p + i < M by omega,
    show p + i < v * k by omega, decide_true, Bool.true_and]

/-- Lane `j` is `f j`, in a word that has all the lanes. -/
theorem bits_at_of_lanes {v M : Nat} (k : Nat) (f : Nat → BitVec v) (hM : k * v ≤ M) (j : Nat)
    (hj : j < k) : (bits_at (of_lanes k f : BitVec M) (v * j) v : BitVec v) = f j := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact Subsingleton.elim _ _
  · have hle : v * j + v ≤ v * k := Nat.mul_le_mul_left v hj
    rw [bits_at_of_lanes_inside k f _ _ (by simp) (by rwa [Nat.mul_div_cancel_left _ hv])
      (by rw [Nat.mul_comm] at hM; omega), Nat.mul_div_cancel_left _ hv, Nat.mul_mod_right]
    simp [bits_at]

/-- Two lanes are the second above the first. -/
theorem of_lanes_two {v M : Nat} (f : Nat → BitVec v) :
    (of_lanes 2 f : BitVec M) = glue (f 1) (f 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [of_lanes, glue, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero, Nat.mul_zero, Nat.mul_one, Nat.sub_zero]
  by_cases h : i < v
  · simp [hi, h]
  · simp [hi, h, BitVec.getLsbD_of_ge (f 0) i (by omega), show i - v < M by omega]

/-- Four lanes are the upper pair above the lower pair. -/
theorem of_lanes_four {v M : Nat} (f : Nat → BitVec v) :
    (of_lanes 4 f : BitVec M) =
      glue (glue (f 3) (f 2) : BitVec (2 * v)) (glue (f 1) (f 0) : BitVec (2 * v)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [of_lanes, glue, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero, Nat.mul_zero, Nat.mul_one, Nat.sub_zero]
  have g (j p : Nat) (h : v ≤ p) : (f j).getLsbD p = false := BitVec.getLsbD_of_ge _ _ h
  have e : i - 2 * v - v = i - v * 3 := by omega
  have e' : i - 2 * v = i - v * 2 := by omega
  grind

/-! ## Functions of lanes -/

/-- `f` of each of two lanes of `x`. -/
def each2 {w v N M : Nat} (f : BitVec w → BitVec v) (x : BitVec N) : BitVec M :=
  of_lanes 2 fun j => f (bits_at x (w * j) w)

/-- `f` of each of four lanes of `x`. -/
def each4 {w v N M : Nat} (f : BitVec w → BitVec v) (x : BitVec N) : BitVec M :=
  of_lanes 4 fun j => f (bits_at x (w * j) w)

/-- `f` of each of eight lanes of `x`. -/
def each8 {w v N M : Nat} (f : BitVec w → BitVec v) (x : BitVec N) : BitVec M :=
  of_lanes 8 fun j => f (bits_at x (w * j) w)

/-- `f` of each of sixteen lanes of `x`. -/
def each16 {w v N M : Nat} (f : BitVec w → BitVec v) (x : BitVec N) : BitVec M :=
  of_lanes 16 fun j => f (bits_at x (w * j) w)

/-- `f` of each of two lanes of `x` and the same lane of `y`. -/
def both2 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec N) : BitVec N :=
  of_lanes 2 fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)

/-- `f` of each of four lanes of `x` and the same lane of `y`. -/
def both4 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec N) : BitVec N :=
  of_lanes 4 fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)

/-- `f` of each of eight lanes of `x` and the same lane of `y`. -/
def both8 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec N) : BitVec N :=
  of_lanes 8 fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)

/-- `f` of each of sixteen lanes of `x` and the same lane of `y`. -/
def both16 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec N) : BitVec N :=
  of_lanes 16 fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)

/-- `f` of each of four lanes of `m` and the lanes of `x` and `y` with the same number. -/
def pick4 {u w L N : Nat} (f : BitVec u → BitVec w → BitVec w → BitVec w) (m : BitVec L)
    (x y : BitVec N) : BitVec N :=
  of_lanes 4 fun j => f (bits_at m (u * j) u) (bits_at x (w * j) w) (bits_at y (w * j) w)

/-- `f` of each of eight lanes of `m` and the lanes of `x` and `y` with the same number. -/
def pick8 {u w L N : Nat} (f : BitVec u → BitVec w → BitVec w → BitVec w) (m : BitVec L)
    (x y : BitVec N) : BitVec N :=
  of_lanes 8 fun j => f (bits_at m (u * j) u) (bits_at x (w * j) w) (bits_at y (w * j) w)

theorem each2_eq {w v N M : Nat} (f : BitVec w → BitVec v) (x : BitVec N) :
    (each2 f x : BitVec M) = glue (f (bits_at x w w)) (f (bits_at x 0 w)) := by
  rw [each2, of_lanes_two, Nat.mul_one, Nat.mul_zero]

theorem both2_eq {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (x y : BitVec N) :
    both2 f x y =
      glue (f (bits_at x w w) (bits_at y w w)) (f (bits_at x 0 w) (bits_at y 0 w)) := by
  rw [both2, of_lanes_two, Nat.mul_one, Nat.mul_zero]

/-- Copies of `d` that fill `n` bits. -/
def replicate_to {m n : Nat} (d : BitVec m) : BitVec n := of_lanes (n / m + 1) fun _ => d

theorem getLsbD_replicate_to {m n : Nat} (d : BitVec m) (i : Nat) :
    (replicate_to d : BitVec n).getLsbD i = (decide (i < n) && d.getLsbD (i % m)) := by
  rw [replicate_to, getLsbD_of_lanes]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have := Nat.lt_mul_div_succ n hm
    by_cases h : i < n
    · simp [h, show i < m * (n / m + 1) by omega]
    · simp [h]

/-- `x` with the `len` bits from bit `pos` replaced by the low bits of `y`. -/
def put_bits {n m : Nat} (x : BitVec n) (pos len : Nat) (y : BitVec m) : BitVec n :=
  x &&& ~~~((BitVec.allOnes len).setWidth n <<< pos) ||| (y.setWidth len).setWidth n <<< pos

theorem getLsbD_put_bits {n m : Nat} (x : BitVec n) (pos len : Nat) (y : BitVec m) (i : Nat) :
    (put_bits x pos len y).getLsbD i =
      (decide (i < n) && if pos ≤ i ∧ i < pos + len then y.getLsbD (i - pos) else x.getLsbD i) := by
  simp only [put_bits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < n
  · by_cases h1 : pos ≤ i
    · by_cases h2 : i < pos + len
      · simp [h, h1, h2, show i - pos < n by omega, show i - pos < len by omega,
          show ¬ i < pos by omega]
      · simp [h, h2, show ¬ i - pos < len by omega]
    · simp [h, h1, show i < pos by omega]
  · simp [h]

namespace Arm

/-- `x` shifted right by `k`, with the top `k` bits of `d` in the places that the shift frees. -/
def shift_in {w : Nat} (k : Nat) (x d : BitVec w) : BitVec w :=
  x >>> k ||| d &&& ~~~(BitVec.allOnes w >>> k)

/-- Ones where `x` is above `y` as a natural number, and zeros otherwise. -/
def ones_if_above {n : Nat} (x y : BitVec n) : BitVec n :=
  if y.toNat < x.toNat then BitVec.allOnes n else 0#n

end Arm

end FrodoAsm
