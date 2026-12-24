import Rust.Proof.Math.Defs

/-! The table of the S-box. -/

namespace FrodoAsm.Verus.Kem

/-- FIPS 197, Table 4, a byte to an entry, from the low end. -/
def sboxTable : Nat := 0x16bb54b00f2d99416842e6bf0d89a18cdf2855cee9871e9b948ed9691198f8e19e1dc186b95735610ef6034866b53e708a8bbd4b1f74dde8c6b4a61c2e2578ba08ae7a65eaf4566ca94ed58d6d37c8e779e4959162acd3c25c2406490a3a32e0db0b5ede14b8ee4688902a22dc4f816073195d643d7ea7c41744975fec130ccdd2f3ff1021dab6bcf5389d928f40a351a89f3c507f02f94585334d43fbaaefd0cf584c4a39becb6a5bb1fc20ed00d153842fe329b3d63b52a05a6e1b1a2c830975b227ebe28012079a059618c323c7041531d871f1e5a534ccf73f362693fdb7c072a49cafa2d4adf04759fa7dc982ca76abd7fe2b670130c56f6bf27b777c63

def sboxAt (b : Nat) : u8 := BitVec.ofNat 8 (sboxTable >>> (8 * b))

/-- Every inverse of `b` gives the entry, and there is one. -/
def inverts (b : Nat) : Bool :=
  let x := BitVec.ofNat 8 b
  (List.range 256).all (fun c => product x (BitVec.ofNat 8 c) != 1#8 || affine (BitVec.ofNat 8 c) == sboxAt b) &&
    product x (affine_inverse (sboxAt b)) == 1#8

theorem inverts0 : (List.range 32).all (fun b => 0 + b == 0 || inverts (0 + b)) = true := by decide +kernel
theorem inverts1 : (List.range 32).all (fun b => 32 + b == 0 || inverts (32 + b)) = true := by decide +kernel
theorem inverts2 : (List.range 32).all (fun b => 64 + b == 0 || inverts (64 + b)) = true := by decide +kernel
theorem inverts3 : (List.range 32).all (fun b => 96 + b == 0 || inverts (96 + b)) = true := by decide +kernel
theorem inverts4 : (List.range 32).all (fun b => 128 + b == 0 || inverts (128 + b)) = true := by decide +kernel
theorem inverts5 : (List.range 32).all (fun b => 160 + b == 0 || inverts (160 + b)) = true := by decide +kernel
theorem inverts6 : (List.range 32).all (fun b => 192 + b == 0 || inverts (192 + b)) = true := by decide +kernel
theorem inverts7 : (List.range 32).all (fun b => 224 + b == 0 || inverts (224 + b)) = true := by decide +kernel

theorem inverts_all (b : Nat) (h0 : b ≠ 0) (h : b < 256) : inverts b = true := by
  have key (k : Nat) (hk : (List.range 32).all (fun b => k + b == 0 || inverts (k + b)) = true) :
      k ≤ b → b < k + 32 → inverts b = true := fun h1 h2 => by
    have := List.all_eq_true.mp hk (b - k) (List.mem_range.mpr (by omega))
    rw [show k + (b - k) = b by omega] at this
    simpa [h0] using this
  have := key _ inverts0
  have := key _ inverts1
  have := key _ inverts2
  have := key _ inverts3
  have := key _ inverts4
  have := key _ inverts5
  have := key _ inverts6
  have := key _ inverts7
  grind

variable [U : Unspecified]

theorem sbox_eq (b : u8) : sbox b = sboxAt b.toNat := by
  unfold sbox gf_inv
  split
  · subst_vars; decide +kernel
  · rename_i h
    have hi := inverts_all b.toNat (fun e => h (BitVec.eq_of_toNat_eq e)) b.isLt
    simp only [inverts, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hi
    have hc := U.choose_spec (fun c => decide (is_inverse b c)) _ (decide_eq_true hi.2)
    have := hi.1 (choose fun c => is_inverse b c).toNat (List.mem_range.mpr (BitVec.isLt _))
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hc' : product b (choose fun c => is_inverse b c) = 1#8 := of_decide_eq_true hc
    simpa [hc'] using this

end FrodoAsm.Verus.Kem
