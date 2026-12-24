import Spec.Basic

/-! # Short names for parts of words, updates of functions, and cases on a register number -/

namespace FrodoAsm

/-- `BitVec.setWidth`: the value modulo the new width. -/
abbrev zero_ext {m n : Nat} (w : BitVec m) : BitVec n := w.setWidth n

/-- `BitVec.signExtend`: the signed value in the new width. -/
abbrev sign_ext {m n : Nat} (w : BitVec m) : BitVec n := w.signExtend n

/-- `BitVec.extractLsb'` and then `BitVec.setWidth`: the `len` bits of `w` from bit `pos`, at
width `n`. -/
abbrev bits_at {m n : Nat} (w : BitVec m) (pos len : Nat) : BitVec n :=
  (w.extractLsb' pos len).setWidth n

/-- `BitVec.append` and then `BitVec.setWidth`: `v` above `w`, at width `p`. -/
abbrev glue {m n p : Nat} (v : BitVec m) (w : BitVec n) : BitVec p := (v ++ w).setWidth p

/-- Two offsets added to an address, each written `BitVec.ofNat n _`, are one: `a + 8#64 +
8#64` is `a + 16#64`, and `a + BitVec.ofNat 64 (4 * i) + 16#64` is `a + BitVec.ofNat 64 (4 * i
+ 16)`. A sum of terms that are not written so stays as the instructions associate it. -/
theorem Arm.add_ofNat_add_ofNat {n : Nat} (a : BitVec n) (i j : Nat) :
    a + BitVec.ofNat n i + BitVec.ofNat n j = a + BitVec.ofNat n (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem testBit_bits_value (f : Nat → Bool) (n i : Nat) :
    (bits_value f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bits_value]
  | succ n ih =>
    rw [bits_value, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · simp [h, show i < n + 1 by omega, show ¬ i ≥ n by omega]
    · simp
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, show ¬ i - n = 0 by omega]

/-- Bit `i` of the word built from `f`. -/
theorem getLsbD_of_bit_fn (f : Nat → Bool) (n i : Nat) :
    (of_bit_fn f n).getLsbD i = (decide (i < n) && f i) := by
  rw [of_bit_fn, BitVec.getLsbD_ofNat, testBit_bits_value]
  cases decide (i < n) <;> rfl

/-- A property of every four-bit word, from the property at each. -/
theorem forall_bv4 {P : BitVec 4 → Prop}
    (h0 : P 0#4) (h1 : P 1#4) (h2 : P 2#4) (h3 : P 3#4) (h4 : P 4#4)
    (h5 : P 5#4) (h6 : P 6#4) (h7 : P 7#4) (h8 : P 8#4) (h9 : P 9#4)
    (h10 : P 10#4) (h11 : P 11#4) (h12 : P 12#4) (h13 : P 13#4) (h14 : P 14#4)
    (h15 : P 15#4) : ∀ i, P i
  | ⟨⟨0, _⟩⟩ => h0
  | ⟨⟨1, _⟩⟩ => h1
  | ⟨⟨2, _⟩⟩ => h2
  | ⟨⟨3, _⟩⟩ => h3
  | ⟨⟨4, _⟩⟩ => h4
  | ⟨⟨5, _⟩⟩ => h5
  | ⟨⟨6, _⟩⟩ => h6
  | ⟨⟨7, _⟩⟩ => h7
  | ⟨⟨8, _⟩⟩ => h8
  | ⟨⟨9, _⟩⟩ => h9
  | ⟨⟨10, _⟩⟩ => h10
  | ⟨⟨11, _⟩⟩ => h11
  | ⟨⟨12, _⟩⟩ => h12
  | ⟨⟨13, _⟩⟩ => h13
  | ⟨⟨14, _⟩⟩ => h14
  | ⟨⟨15, _⟩⟩ => h15
  | ⟨⟨n + 16, h⟩⟩ => absurd h (by omega)

/-- A property of every five-bit word, from the property at each. -/
theorem forall_bv5 {P : BitVec 5 → Prop}
    (h0 : P 0#5) (h1 : P 1#5) (h2 : P 2#5) (h3 : P 3#5) (h4 : P 4#5)
    (h5 : P 5#5) (h6 : P 6#5) (h7 : P 7#5) (h8 : P 8#5) (h9 : P 9#5)
    (h10 : P 10#5) (h11 : P 11#5) (h12 : P 12#5) (h13 : P 13#5) (h14 : P 14#5)
    (h15 : P 15#5) (h16 : P 16#5) (h17 : P 17#5) (h18 : P 18#5) (h19 : P 19#5)
    (h20 : P 20#5) (h21 : P 21#5) (h22 : P 22#5) (h23 : P 23#5) (h24 : P 24#5)
    (h25 : P 25#5) (h26 : P 26#5) (h27 : P 27#5) (h28 : P 28#5) (h29 : P 29#5)
    (h30 : P 30#5) (h31 : P 31#5) : ∀ i, P i
  | ⟨⟨0, _⟩⟩ => h0
  | ⟨⟨1, _⟩⟩ => h1
  | ⟨⟨2, _⟩⟩ => h2
  | ⟨⟨3, _⟩⟩ => h3
  | ⟨⟨4, _⟩⟩ => h4
  | ⟨⟨5, _⟩⟩ => h5
  | ⟨⟨6, _⟩⟩ => h6
  | ⟨⟨7, _⟩⟩ => h7
  | ⟨⟨8, _⟩⟩ => h8
  | ⟨⟨9, _⟩⟩ => h9
  | ⟨⟨10, _⟩⟩ => h10
  | ⟨⟨11, _⟩⟩ => h11
  | ⟨⟨12, _⟩⟩ => h12
  | ⟨⟨13, _⟩⟩ => h13
  | ⟨⟨14, _⟩⟩ => h14
  | ⟨⟨15, _⟩⟩ => h15
  | ⟨⟨16, _⟩⟩ => h16
  | ⟨⟨17, _⟩⟩ => h17
  | ⟨⟨18, _⟩⟩ => h18
  | ⟨⟨19, _⟩⟩ => h19
  | ⟨⟨20, _⟩⟩ => h20
  | ⟨⟨21, _⟩⟩ => h21
  | ⟨⟨22, _⟩⟩ => h22
  | ⟨⟨23, _⟩⟩ => h23
  | ⟨⟨24, _⟩⟩ => h24
  | ⟨⟨25, _⟩⟩ => h25
  | ⟨⟨26, _⟩⟩ => h26
  | ⟨⟨27, _⟩⟩ => h27
  | ⟨⟨28, _⟩⟩ => h28
  | ⟨⟨29, _⟩⟩ => h29
  | ⟨⟨30, _⟩⟩ => h30
  | ⟨⟨31, _⟩⟩ => h31
  | ⟨⟨n + 32, h⟩⟩ => absurd h (by omega)

/-- A property of each five-bit word from 18 up, from the property at each of the fourteen. -/
theorem forall_bv5_of_18_le {P : BitVec 5 → Prop} (h18 : P 18#5) (h19 : P 19#5)
    (h20 : P 20#5) (h21 : P 21#5) (h22 : P 22#5) (h23 : P 23#5) (h24 : P 24#5)
    (h25 : P 25#5) (h26 : P 26#5) (h27 : P 27#5) (h28 : P 28#5) (h29 : P 29#5)
    (h30 : P 30#5) (h31 : P 31#5) : ∀ i : BitVec 5, 18 ≤ i.toNat → P i :=
  -- A word below 18 does not meet the hypothesis, which `decide` evaluates at each.
  have low : ∀ i : BitVec 5, ¬ 18 ≤ i.toNat → 18 ≤ i.toNat → P i := fun _ hlt h => absurd h hlt
  forall_bv5 (P := fun i => 18 ≤ i.toNat → P i)
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (low _ (by decide)) (low _ (by decide))
    (fun _ => h18) (fun _ => h19) (fun _ => h20) (fun _ => h21) (fun _ => h22) (fun _ => h23)
    (fun _ => h24) (fun _ => h25) (fun _ => h26) (fun _ => h27) (fun _ => h28) (fun _ => h29)
    (fun _ => h30) (fun _ => h31)

/-- A property of each five-bit word from 8 to 15, from the property at each of the eight. -/
theorem forall_bv5_of_8_le_of_le_15 {P : BitVec 5 → Prop} (h8 : P 8#5) (h9 : P 9#5)
    (h10 : P 10#5) (h11 : P 11#5) (h12 : P 12#5) (h13 : P 13#5) (h14 : P 14#5)
    (h15 : P 15#5) : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → P i :=
  -- A word below 8 does not meet the first hypothesis and a word above 15 does not meet the
  -- second, which `decide` evaluates at each.
  have low : ∀ i : BitVec 5, ¬ 8 ≤ i.toNat → 8 ≤ i.toNat → i.toNat ≤ 15 → P i :=
    fun _ hlt h _ => absurd h hlt
  have high : ∀ i : BitVec 5, ¬ i.toNat ≤ 15 → 8 ≤ i.toNat → i.toNat ≤ 15 → P i :=
    fun _ hgt _ h => absurd h hgt
  forall_bv5 (P := fun i => 8 ≤ i.toNat → i.toNat ≤ 15 → P i)
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) (low _ (by decide))
    (fun _ _ => h8) (fun _ _ => h9) (fun _ _ => h10) (fun _ _ => h11) (fun _ _ => h12)
    (fun _ _ => h13) (fun _ _ => h14) (fun _ _ => h15)
    (high _ (by decide)) (high _ (by decide)) (high _ (by decide)) (high _ (by decide))
    (high _ (by decide)) (high _ (by decide)) (high _ (by decide)) (high _ (by decide))
    (high _ (by decide)) (high _ (by decide)) (high _ (by decide)) (high _ (by decide))
    (high _ (by decide)) (high _ (by decide)) (high _ (by decide)) (high _ (by decide))

/-- `upd f i v`: the function `f` with the value at `i` replaced by `v`. -/
def upd {I V : Type} [DecidableEq I] (f : I → V) (i : I) (v : V) : I → V :=
  fun j => if j = i then v else f j

theorem upd_same {I V : Type} [DecidableEq I] (f : I → V) (i : I) (v : V) :
    upd f i v i = v := by simp [upd]

theorem upd_ne {I V : Type} [DecidableEq I] (f : I → V) (i j : I) (v : V)
    (h : j ≠ i) : upd f i v j = f j := by simp [upd, h]

theorem upd_comm {I V : Type} [DecidableEq I] (f : I → V) (i j : I) (v w : V) (h : i ≠ j) :
    upd (upd f i v) j w = upd (upd f j w) i v := by
  funext k
  by_cases hi : k = i
  · subst hi; simp [upd, h]
  · by_cases hj : k = j
    · subst hj; simp [upd, Ne.symm h]
    · simp [upd, hi, hj]

end FrodoAsm
