import Faest.Proof.CSDefs
import Faest.Proof.GFIrred
/-! The embedding of GF(2⁸), and the byte gadgets in the plain algebra. -/
namespace Faest
open Lean.Grind

private theorem allB8 {f : B8 → Bool} (h : (List.range 256).all (fun i => f (byte i)) = true) (a : B8) :
    f a = true := by
  have := List.all_eq_true.1 h a.val.toNat (List.mem_range.2 a.val.isLt)
  simpa [byte] using this

abbrev StdN (n : Nat) : Prop := n = 128 ∨ n = 192 ∨ n = 256

theorem StdN.isField {n : Nat} (hn : StdN n) : GF.IsField n := by
  rcases hn with rfl | rfl | rfl <;> infer_instance

theorem alpha8_root {n : Nat} (hn : StdN n) :
    alpha8 n ^ 8 + alpha8 n ^ 4 + alpha8 n ^ 3 + alpha8 n + 1 = 0 := by
  rcases hn with rfl | rfl | rfl <;> decide +kernel

variable {n : Nat}

theorem emb_def (c : B8) : emb n c =
    .ofBool (c.val.getLsbD 0) * alpha8 n ^ 0 + .ofBool (c.val.getLsbD 1) * alpha8 n ^ 1 +
    .ofBool (c.val.getLsbD 2) * alpha8 n ^ 2 + .ofBool (c.val.getLsbD 3) * alpha8 n ^ 3 +
    .ofBool (c.val.getLsbD 4) * alpha8 n ^ 4 + .ofBool (c.val.getLsbD 5) * alpha8 n ^ 5 +
    .ofBool (c.val.getLsbD 6) * alpha8 n ^ 6 + .ofBool (c.val.getLsbD 7) * alpha8 n ^ 7 := by
  simp only [GF.ofBool_mul]; rfl

theorem emb_add (a b : B8) : emb n (a + b) = emb n a + emb n b := by
  simp only [emb_def, GF.val_add, BitVec.getLsbD_xor, GF.ofBool_xor]; grind

theorem emb_zero : emb n 0 = 0 := by
  have := emb_add (n := n) 0 0
  rw [GF.add_zero, GF.add_self] at this; exact this

theorem emb_one : emb n 1 = 1 := by
  rw [emb_def]; simp; grind

def bitsEq (x : B8) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  x.val.getLsbD 0 == b0 && x.val.getLsbD 1 == b1 && x.val.getLsbD 2 == b2 && x.val.getLsbD 3 == b3 &&
  x.val.getLsbD 4 == b4 && x.val.getLsbD 5 == b5 && x.val.getLsbD 6 == b6 && x.val.getLsbD 7 == b7

theorem bitsEq_iff {x : B8} {b0 b1 b2 b3 b4 b5 b6 b7 : Bool} (h : bitsEq x b0 b1 b2 b3 b4 b5 b6 b7 = true) :
    x.val.getLsbD 0 = b0 ∧ x.val.getLsbD 1 = b1 ∧ x.val.getLsbD 2 = b2 ∧ x.val.getLsbD 3 = b3 ∧
    x.val.getLsbD 4 = b4 ∧ x.val.getLsbD 5 = b5 ∧ x.val.getLsbD 6 = b6 ∧ x.val.getLsbD 7 = b7 := by
  simp only [bitsEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem xt_bits (a : B8) : bitsEq (byte 2 * a) (a.val.getLsbD 7) (a.val.getLsbD 0 ^^ a.val.getLsbD 7)
    (a.val.getLsbD 1) (a.val.getLsbD 2 ^^ a.val.getLsbD 7) (a.val.getLsbD 3 ^^ a.val.getLsbD 7)
    (a.val.getLsbD 4) (a.val.getLsbD 5) (a.val.getLsbD 6) = true :=
  allB8 (f := fun a => bitsEq (byte 2 * a) (a.val.getLsbD 7) (a.val.getLsbD 0 ^^ a.val.getLsbD 7)
    (a.val.getLsbD 1) (a.val.getLsbD 2 ^^ a.val.getLsbD 7) (a.val.getLsbD 3 ^^ a.val.getLsbD 7)
    (a.val.getLsbD 4) (a.val.getLsbD 5) (a.val.getLsbD 6)) (by decide +kernel) a

theorem emb_xt (hn : StdN n) (a : B8) : emb n (byte 2 * a) = alpha8 n * emb n a := by
  have := hn.isField
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := bitsEq_iff (xt_bits a)
  have hr := alpha8_root hn
  simp only [emb_def, h0, h1, h2, h3, h4, h5, h6, h7, GF.ofBool_xor]
  grind

theorem emb_pow2 (hn : StdN n) (a : B8) (i : Nat) : emb n (byte 2 ^ i * a) = alpha8 n ^ i * emb n a := by
  induction i with
  | zero => rw [GF.pow_zero, GF.pow_zero, GF.one_mul, GF.one_mul]
  | succ i ih =>
    rw [GF.pow_succ, GF.pow_succ, GF.mul_comm _ (byte 2), GF.mul_assoc, emb_xt hn, ih]; grind

def decompB (b : B8) : B8 :=
  let t (i : Nat) : B8 := if b.val.getLsbD i then byte 2 ^ i else 0
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7

theorem decompB_eq (b : B8) : decompB b = b := by
  simpa using allB8 (f := fun b => decide (decompB b = b)) (by decide +kernel) b

theorem emb_mul (hn : StdN n) (a b : B8) : emb n (a * b) = emb n a * emb n b := by
  have t (i : Nat) : emb n ((if a.val.getLsbD i then byte 2 ^ i else 0) * b) =
      .ofBool (a.val.getLsbD i) * alpha8 n ^ i * emb n b := by
    cases a.val.getLsbD i
    · simp [GF.zero_mul, emb_zero]
    · simp [emb_pow2 hn, GF.one_mul]
  conv => lhs; rw [← decompB_eq a]
  simp only [decompB, GF.add_mul, emb_add, t]
  rw [emb_def a]; simp only [GF.add_mul]

def sqB (a : B8) : B8 := a * a
def conjB (a : B8) : Nat → B8
  | 0 => a
  | j + 1 => sqB (conjB a j)

def invB (a : B8) : B8 :=
  let c := conjB a
  c 1 * c 2 * c 3 * c 4 * c 5 * c 6 * c 7

theorem invB_eq (a : B8) : invB a = a ^ 254 := by
  simp only [invB, conjB, sqB]; grind

theorem emb_eq_zero (hn : StdN n) (c : B8) : emb n c = 0 ↔ c = 0 := by
  have := hn.isField
  refine ⟨fun h => ?_, fun h => h ▸ emb_zero⟩
  have h1 : c = 0 ∨ c * c ^ 254 = 1 := by
    rw [← invB_eq]
    simpa using allB8 (f := fun c => decide (c = 0) || decide (c * invB c = 1)) (by decide +kernel) c
  rcases h1 with h1 | h1
  · exact h1
  · have h2 := emb_mul hn c (c ^ 254)
    rw [h1, emb_one, h, GF.zero_mul] at h2
    exact absurd h2.symm (GF.zero_ne_one_of_pos this.pos)

/-! ## Gadgets -/

theorem pz_add (a b : GF n) (d e : Nat) : (pz n).A.add (a, d) (b, e) = (a + b, max d e) := rfl
theorem pz_mul (a b : GF n) (d e : Nat) : (pz n).A.mul (a, d) (b, e) = (a * b, d + e) := rfl
theorem pz_smul (c a : GF n) (d : Nat) : (pz n).A.smul c (a, d) = (c * a, d) := rfl
theorem pz_addc (c a : GF n) (d : Nat) : (pz n).A.addc (a, d) c = (a + c, d) := rfl
theorem pz_cbit (b : Bool) : (pz n).cbit b = (.ofBool b, 1) := rfl
theorem pz_add_cbit (a b : Bool) : (pz n).A.add ((pz n).cbit a) ((pz n).cbit b) = (pz n).cbit (a ^^ b) := by
  simp only [pz_cbit, pz_add, GF.ofBool_xor, Nat.max_self]
theorem pz_addc_cbit (a b : Bool) : (pz n).A.addc ((pz n).cbit a) (.ofBool b) = (pz n).cbit (a ^^ b) := by
  simp only [pz_cbit, pz_addc, GF.ofBool_xor]
theorem pz_z8 : (pz n).z8 = (pz n).cbyte 0 := rfl

theorem addByte_cb (a b : B8) :
    (pz n).addByte ((pz n).cbyte a) ((pz n).cbyte b) = (pz n).cbyte (a + b) := by
  simp only [ZK.addByte, ZK.cbyte, Byte.ofFn, Byte.zipWith, pz_add_cbit, GF.val_add, BitVec.getLsbD_xor]

theorem addcByte_cb (a b : B8) :
    Byte.zipWith (pz n).A.addc ((pz n).cbyte a) (.ofFn fun i => .ofBool (b.val.getLsbD i)) =
      (pz n).cbyte (a + b) := by
  simp only [ZK.cbyte, Byte.ofFn, Byte.zipWith, pz_addc_cbit, GF.val_add, BitVec.getLsbD_xor]

theorem flip0_cb (a : B8) :
    { (pz n).cbyte a with b0 := (pz n).A.add ((pz n).cbyte a).b0 ((pz n).cbit true) } =
      (pz n).cbyte (a + 1) := by
  simp only [ZK.cbyte, Byte.ofFn, pz_add_cbit, GF.val_add, BitVec.getLsbD_xor, GF.val_one]
  simp

theorem byteCombine_cb (a : B8) : (pz n).byteCombine ((pz n).cbyte a) = (emb n a, 1) := by
  simp only [ZK.byteCombine, ZK.cbyte, Byte.ofFn, pz_cbit, pz_smul, pz_add, Nat.max_self, emb_def]
  congr 1
  simp only [mkZK, Byte.ofFn]; grind

theorem squareBits_cb (a : B8) : (pz n).squareBits ((pz n).cbyte a) = (pz n).cbyte (a * a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := bitsEq_iff (allB8 (f := fun a =>
    let x := a.val.getLsbD
    bitsEq (a * a) (x 0 ^^ x 4 ^^ x 6) (x 4 ^^ x 6 ^^ x 7) (x 1 ^^ x 5) (x 4 ^^ x 5 ^^ x 6 ^^ x 7)
      (x 2 ^^ x 4 ^^ x 7) (x 5 ^^ x 6) (x 3 ^^ x 5) (x 6 ^^ x 7)) (by decide +kernel) a)
  simp only [ZK.squareBits, ZK.cbyte, Byte.ofFn, pz_add_cbit, h0, h1, h2, h3, h4, h5, h6, h7]

theorem inverseAffine_cb (a : B8) :
    (pz n).inverseAffine ((pz n).cbyte a) = (pz n).cbyte (invAffine a) := by
  simp only [ZK.inverseAffine, ZK.cbyte, Byte.ofFn, pz_add_cbit, invAffine, getLsbD_bvOfFn]
  rfl

theorem xtimeBits_cb (a : B8) : (pz n).xtimeBits ((pz n).cbyte a) = (pz n).cbyte (byte 2 * a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := bitsEq_iff (xt_bits a)
  simp only [ZK.xtimeBits, ZK.cbyte, Byte.ofFn, pz_add_cbit, h0, h1, h2, h3, h4, h5, h6, h7]

theorem squareAndCombine_cb (a : B8) :
    (pz n).squareAndCombine ((pz n).cbyte a) = (emb n (a * a), 1) := by
  rw [ZK.squareAndCombine, squareBits_cb, byteCombine_cb]

theorem conjugates_cb (a : B8) :
    (pz n).conjugates ((pz n).cbyte a) = .ofFn fun j => (emb n (conjB a j), 1) := by
  simp only [ZK.conjugates, squareBits_cb, byteCombine_cb]; rfl

theorem inverseSBoxEval_cb (hn : StdN n) (a : B8) :
    (pz n).inverseSBoxEval ((pz n).cbyte a) = (emb n (invSbox a), 7) := by
  simp only [ZK.inverseSBoxEval, inverseAffine_cb, conjugates_cb, Byte.ofFn, pz_mul, invSbox,
    ← invB_eq, invB, emb_mul hn]

def sboxB (x : B8) : B8 :=
  let c := conjB x
  let ζ (χ : Nat) (a : B8) := byte χ * a
  let p10 := c 0 * c 1; let f10 := ζ 0x05 (c 1) + ζ 0x09 (c 0)
  let p11 := c 2 * c 3; let f11 := ζ 0xf9 (c 3) + ζ 0x25 (c 2)
  let p12 := c 4 * c 5; let f12 := ζ 0xf4 (c 5) + ζ 0x01 (c 4)
  let p13 := c 6 * c 7; let f13 := ζ 0xb5 (c 7) + ζ 0x8f (c 6)
  let p20 := p10 * p11; let f20 := f10 * p11 + f11 * p10
  let p21 := p12 * p13; let f21 := f12 * p13 + f13 * p12
  (f20 * p21 + f21 * p20) + byte 0x63

theorem sboxB_eq (a : B8) : sboxB a = sbox a := by
  rw [sbox_affine, ← invB_eq]
  simpa using allB8 (f := fun a => decide (sboxB a = sboxAffine (invB a))) (by decide +kernel) a

theorem sBoxEval_cb (hn : StdN n) (a : B8) :
    (pz n).sBoxEval ((pz n).cbyte a) = (emb n (sbox a), 7) := by
  simp only [ZK.sBoxEval, conjugates_cb, Byte.ofFn, pz_mul, pz_add, pz_smul, pz_addc,
    ← sboxB_eq, sboxB, emb_mul hn, emb_add]
  rfl

end Faest
