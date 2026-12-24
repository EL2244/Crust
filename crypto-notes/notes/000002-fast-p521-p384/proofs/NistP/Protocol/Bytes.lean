/-!
# Big-endian byte strings

The conversions between numbers and byte strings of SEC 1 (sections 2.3.7, 2.3.8) and FIPS 186-5
(appendix B.2). This file imports Lean core only.
-/
namespace NistP

/-- Byte strings. -/
abbrev Bytes := List UInt8

/-- The number that a string of bytes stands for, most significant byte first. -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- The lowest `len` bytes of a number, most significant first. -/
def beBytes : (len : Nat) → (x : Nat) → Bytes
  | 0, _ => []
  | len + 1, x => beBytes len (x / 256) ++ [UInt8.ofNat (x % 256)]

/-- `len` zero bytes. -/
def zeros (len : Nat) : Bytes := List.replicate len 0

example : beBytes 3 0x0102 = [0, 1, 2] := by decide
example : beNat [0, 1, 2] = 0x0102 := by decide

@[simp] theorem length_beBytes (len x : Nat) : (beBytes len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ l ih => simp [beBytes, ih]

@[simp] theorem length_zeros (len : Nat) : (zeros len).length = len := by simp [zeros]

@[simp] theorem beNat_nil : beNat [] = 0 := rfl

theorem beNat_concat (bs : Bytes) (b : UInt8) : beNat (bs ++ [b]) = beNat bs * 256 + b.toNat := by
  simp [beNat, List.foldl_append]

private theorem concat_induction {motive : Bytes → Prop} (nil : motive [])
    (concat : ∀ bs b, motive bs → motive (bs ++ [b])) (bs : Bytes) : motive bs := by
  have : ∀ cs : Bytes, motive cs.reverse := by
    intro cs
    induction cs with
    | nil => exact nil
    | cons c cs ih => rw [List.reverse_cons]; exact concat _ _ ih
  simpa using this bs.reverse

theorem beNat_append (as bs : Bytes) : beNat (as ++ bs) = beNat as * 256 ^ bs.length + beNat bs := by
  induction bs using concat_induction with
  | nil => simp
  | concat bs b ih =>
    rw [← List.append_assoc, beNat_concat, beNat_concat, ih, List.length_append, List.length_singleton,
      Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem beNat_cons (b : UInt8) (bs : Bytes) :
    beNat (b :: bs) = b.toNat * 256 ^ bs.length + beNat bs := by
  have := beNat_append [b] bs
  simpa [beNat] using this

theorem beNat_lt (bs : Bytes) : beNat bs < 256 ^ bs.length := by
  induction bs using concat_induction with
  | nil => simp
  | concat bs b ih =>
    have := b.toNat_lt
    rw [beNat_concat, List.length_append, List.length_singleton, Nat.pow_succ]; omega

theorem beNat_beBytes_mod (len x : Nat) : beNat (beBytes len x) = x % 256 ^ len := by
  induction len generalizing x with
  | zero => simp [beBytes, Nat.mod_one]
  | succ l ih =>
    have h : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    rw [beBytes, beNat_concat, ih, h, Nat.pow_succ, Nat.mul_comm (256 ^ l) 256, Nat.mod_mul]
    omega

/-- STATUS: Writing a number below `256^len` as `len` big-endian bytes and reading it back gives
the number. -/
theorem beNat_beBytes {len x : Nat} (h : x < 256 ^ len) : beNat (beBytes len x) = x := by
  rw [beNat_beBytes_mod, Nat.mod_eq_of_lt h]

/-- STATUS: Reading a byte string as a big-endian number and writing it with the same length gives
the string. -/
theorem beBytes_beNat (bs : Bytes) : beBytes bs.length (beNat bs) = bs := by
  induction bs using concat_induction with
  | nil => rfl
  | concat bs b ih =>
    have := b.toNat_lt
    have h1 : (beNat bs * 256 + b.toNat) / 256 = beNat bs := by omega
    have h2 : (beNat bs * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [List.length_append, List.length_singleton, beBytes, beNat_concat, h1, h2, ih]
    simp

theorem beBytes_beNat' {len : Nat} {bs : Bytes} (h : bs.length = len) :
    beBytes len (beNat bs) = bs := h ▸ beBytes_beNat bs

theorem beNat_inj {as bs : Bytes} (hl : as.length = bs.length) (h : beNat as = beNat bs) :
    as = bs := by
  rw [← beBytes_beNat as, hl, h, beBytes_beNat]

theorem beBytes_inj {len x y : Nat} (hx : x < 256 ^ len) (hy : y < 256 ^ len)
    (h : beBytes len x = beBytes len y) : x = y := by
  rw [← beNat_beBytes hx, h, beNat_beBytes hy]

@[simp] theorem beBytes_zero (len : Nat) : beBytes len 0 = zeros len := by
  induction len with
  | zero => rfl
  | succ l ih => simp [beBytes, ih, zeros, List.replicate_succ']

@[simp] theorem beNat_zeros (len : Nat) : beNat (zeros len) = 0 := by
  rw [← beBytes_zero, beNat_beBytes_mod, Nat.zero_mod]

end NistP
