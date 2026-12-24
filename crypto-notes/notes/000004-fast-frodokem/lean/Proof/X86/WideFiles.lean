import Proof.Model.Word

/-!
# Register files by their values

`file16` and `file32` are the functions of a register number that their arguments are the values
of. A read and a write at a number that is a literal are one rewriting each.
-/

namespace FrodoAsm.X86

/-- What holds of each of the 16 numbers holds of every register number. -/
theorem all_of_16 {P : BitVec 4 → Prop}
    (h0 : P 0#4) (h1 : P 1#4) (h2 : P 2#4) (h3 : P 3#4) (h4 : P 4#4) (h5 : P 5#4) (h6 : P 6#4)
    (h7 : P 7#4) (h8 : P 8#4) (h9 : P 9#4) (h10 : P 10#4) (h11 : P 11#4) (h12 : P 12#4)
    (h13 : P 13#4) (h14 : P 14#4) (h15 : P 15#4) (j : BitVec 4) : P j := by
  have key : ∀ n : Nat, n < 16 → P (BitVec.ofNat 4 n) := fun n hn =>
    match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
    | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12
    | 13, _ => h13 | 14, _ => h14 | 15, _ => h15
    | n + 16, hn => absurd hn (by omega)
  have h := key j.toNat j.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- A file of 16 registers from their values. -/
def file16 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α) : BitVec 4 → α :=
  fun j => [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15].getD j.toNat a0

/-- Any file is that of its values. -/
theorem file16_eta {α : Type} (f : BitVec 4 → α) :
    f = file16 (f 0#4) (f 1#4) (f 2#4) (f 3#4) (f 4#4) (f 5#4) (f 6#4) (f 7#4) (f 8#4) (f 9#4)
      (f 10#4) (f 11#4) (f 12#4) (f 13#4) (f 14#4) (f 15#4) := by
  funext j
  revert j
  apply all_of_16 <;> rfl

section
variable {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : α)

/-- The reads of `file16`. -/
theorem file16_read :
    let f := file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    f 0#4 = a0 ∧ f 1#4 = a1 ∧ f 2#4 = a2 ∧ f 3#4 = a3 ∧ f 4#4 = a4 ∧ f 5#4 = a5 ∧ f 6#4 = a6 ∧
      f 7#4 = a7 ∧ f 8#4 = a8 ∧ f 9#4 = a9 ∧ f 10#4 = a10 ∧ f 11#4 = a11 ∧ f 12#4 = a12 ∧
      f 13#4 = a13 ∧ f 14#4 = a14 ∧ f 15#4 = a15 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The writes of `file16`. -/
theorem file16_write :
    let f := file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    upd f 0#4 x = file16 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 1#4 x = file16 a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 2#4 x = file16 a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 3#4 x = file16 a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 4#4 x = file16 a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 5#4 x = file16 a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 6#4 x = file16 a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 7#4 x = file16 a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 8#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15 ∧
    upd f 9#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15 ∧
    upd f 10#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15 ∧
    upd f 11#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15 ∧
    upd f 12#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15 ∧
    upd f 13#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15 ∧
    upd f 14#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15 ∧
    upd f 15#4 x = file16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext j
    revert j
    apply all_of_16 <;> rfl

end

/-- What holds of each of the 32 numbers holds of every register number. -/
theorem all_of_32 {P : BitVec 5 → Prop}
    (h0 : P 0#5) (h1 : P 1#5) (h2 : P 2#5) (h3 : P 3#5) (h4 : P 4#5) (h5 : P 5#5) (h6 : P 6#5)
    (h7 : P 7#5) (h8 : P 8#5) (h9 : P 9#5) (h10 : P 10#5) (h11 : P 11#5) (h12 : P 12#5)
    (h13 : P 13#5) (h14 : P 14#5) (h15 : P 15#5) (h16 : P 16#5) (h17 : P 17#5) (h18 : P 18#5)
    (h19 : P 19#5) (h20 : P 20#5) (h21 : P 21#5) (h22 : P 22#5) (h23 : P 23#5) (h24 : P 24#5)
    (h25 : P 25#5) (h26 : P 26#5) (h27 : P 27#5) (h28 : P 28#5) (h29 : P 29#5) (h30 : P 30#5)
    (h31 : P 31#5) (j : BitVec 5) : P j := by
  have key : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n) := fun n hn =>
    match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
    | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12
    | 13, _ => h13 | 14, _ => h14 | 15, _ => h15 | 16, _ => h16 | 17, _ => h17 | 18, _ => h18
    | 19, _ => h19 | 20, _ => h20 | 21, _ => h21 | 22, _ => h22 | 23, _ => h23 | 24, _ => h24
    | 25, _ => h25 | 26, _ => h26 | 27, _ => h27 | 28, _ => h28 | 29, _ => h29 | 30, _ => h30
    | 31, _ => h31
    | n + 32, hn => absurd hn (by omega)
  have h := key j.toNat j.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- A file of 32 registers from their values. -/
def file32 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
    a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : α) : BitVec 5 → α :=
  fun j => [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31].getD j.toNat a0

/-- Any file is that of its values. -/
theorem file32_eta {α : Type} (f : BitVec 5 → α) :
    f = file32 (f 0#5) (f 1#5) (f 2#5) (f 3#5) (f 4#5) (f 5#5) (f 6#5) (f 7#5) (f 8#5) (f 9#5)
      (f 10#5) (f 11#5) (f 12#5) (f 13#5) (f 14#5) (f 15#5) (f 16#5) (f 17#5) (f 18#5) (f 19#5)
      (f 20#5) (f 21#5) (f 22#5) (f 23#5) (f 24#5) (f 25#5) (f 26#5) (f 27#5) (f 28#5) (f 29#5)
      (f 30#5) (f 31#5) := by
  funext j
  revert j
  apply all_of_32 <;> rfl

section
variable {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
  a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 x : α)

/-- The reads of `file32`. -/
theorem file32_read :
    let f := file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25
      a26 a27 a28 a29 a30 a31
    f 0#5 = a0 ∧ f 1#5 = a1 ∧ f 2#5 = a2 ∧ f 3#5 = a3 ∧ f 4#5 = a4 ∧ f 5#5 = a5 ∧ f 6#5 = a6 ∧
      f 7#5 = a7 ∧ f 8#5 = a8 ∧ f 9#5 = a9 ∧ f 10#5 = a10 ∧ f 11#5 = a11 ∧ f 12#5 = a12 ∧
      f 13#5 = a13 ∧ f 14#5 = a14 ∧ f 15#5 = a15 ∧ f 16#5 = a16 ∧ f 17#5 = a17 ∧ f 18#5 = a18 ∧
      f 19#5 = a19 ∧ f 20#5 = a20 ∧ f 21#5 = a21 ∧ f 22#5 = a22 ∧ f 23#5 = a23 ∧ f 24#5 = a24 ∧
      f 25#5 = a25 ∧ f 26#5 = a26 ∧ f 27#5 = a27 ∧ f 28#5 = a28 ∧ f 29#5 = a29 ∧ f 30#5 = a30 ∧
      f 31#5 = a31 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The writes of `file32`. -/
theorem file32_write :
    let f := file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25
      a26 a27 a28 a29 a30 a31
    upd f 0#5 x = file32 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 1#5 x = file32 a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 2#5 x = file32 a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 3#5 x = file32 a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 4#5 x = file32 a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 5#5 x = file32 a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 6#5 x = file32 a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 7#5 x = file32 a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 8#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 9#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 10#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 11#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 12#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 13#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 14#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 15#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 16#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 17#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 x a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 18#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 x a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 19#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 x a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 20#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 x
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 21#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      x a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 22#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 x a23 a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 23#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 x a24 a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 24#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 x a25 a26 a27 a28 a29 a30 a31 ∧
    upd f 25#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 x a26 a27 a28 a29 a30 a31 ∧
    upd f 26#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 x a27 a28 a29 a30 a31 ∧
    upd f 27#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 x a28 a29 a30 a31 ∧
    upd f 28#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 x a29 a30 a31 ∧
    upd f 29#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 x a30 a31 ∧
    upd f 30#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 x a31 ∧
    upd f 31#5 x = file32 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
      a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 x := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext j
    revert j
    apply all_of_32 <;> rfl

end

end FrodoAsm.X86
