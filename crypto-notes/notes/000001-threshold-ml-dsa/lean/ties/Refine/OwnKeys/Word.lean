import Rust.Std.Bytes
/-! # Strings of 32 bytes, as a group under xor -/
namespace Refine.OwnKeys
open Aeneas Aeneas.Std

abbrev Word := Array U8 32#usize
def Word.xor (a b : Word) : Word :=
  .from (List.zipWith (· ^^^ ·) a.val b.val) (by simp [show a.val.length = 32 from a.property, show b.val.length = 32 from b.property])
theorem Word.length (a : Word) : a.val.length = 32 := a.property
theorem Word.ext {a b : Word} (h : ∀ i < 32, a.val[i]!.bv = b.val[i]!.bv) : a = b :=
  Aeneas.Std.Array.ext _ _ (List.ext_getElem (a.length.trans b.length.symm) fun i h1 h2 => by
    have := h i (a.length ▸ h1)
    rw [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
    exact U8.bv_eq_imp_eq _ _ this)
theorem Word.xor_get (a b : Word) {i : ℕ} (h : i < 32) : (a.xor b).val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv := by
  have ha := a.length; have hb := b.length
  rw [getElem!_pos _ i (by rw [Word.length]; exact h), getElem!_pos a.val i (by omega), getElem!_pos b.val i (by omega)]
  simp [Word.xor]
def Word.zero : Word := Array.repeat 32#usize 0#u8
theorem Word.zero_get {i : ℕ} (h : i < 32) : Word.zero.val[i]!.bv = 0 := by
  rw [getElem!_pos _ i (by rw [Word.length]; exact h)]; simp [Word.zero, -List.reduceReplicate]
scoped instance : Zero Word := ⟨.zero⟩
scoped instance : Add Word := ⟨.xor⟩
scoped instance : Neg Word := ⟨id⟩
scoped instance : AddCommGroup Word where
  add_assoc a b c := Word.ext fun i h => by
    show ((a.xor b).xor c).val[i]!.bv = (a.xor (b.xor c)).val[i]!.bv
    simp only [Word.xor_get _ _ h, BitVec.xor_assoc]
  zero_add a := Word.ext fun i h => by
    show (Word.zero.xor a).val[i]!.bv = _
    rw [Word.xor_get _ _ h]; simp only [Word.zero_get h]; simp
  add_zero a := Word.ext fun i h => by
    show (a.xor Word.zero).val[i]!.bv = _
    rw [Word.xor_get _ _ h]; simp only [Word.zero_get h]; simp
  neg_add_cancel a := Word.ext fun i h => by
    show (a.xor a).val[i]!.bv = Word.zero.val[i]!.bv
    rw [Word.xor_get _ _ h]; simp only [Word.zero_get h]; simp
  add_comm a b := Word.ext fun i h => by
    show (a.xor b).val[i]!.bv = (b.xor a).val[i]!.bv
    simp only [Word.xor_get _ _ h, BitVec.xor_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
end Refine.OwnKeys
