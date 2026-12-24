import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import MoulinHelped.Proof.BytePack
open Common MoulinMajority MoulinHelped
/-! # The protocol's packing as numbers of fixed width -/
noncomputable section
namespace Refine.Helped.Bits
open Rust hiding slice_eq array_eq
open moulin_core
open Shared.Games Moulin.Proof

def wordsOf (h : Bool) (n : ℕ) (x : Vals) : List ℕ := (List.range n).map fun i => if h then (x i).2.val else (x i).1.val
@[simp] theorem wordsOf_length (h n x) : (wordsOf h n x).length = n := by simp [wordsOf]
theorem modulus_le (h : Bool) : modulus h ≤ 2 ^ width h := by cases h <;> decide
theorem wordsOf_lt {h n x} : ∀ y ∈ wordsOf h n x, y < modulus h := by
  simp only [wordsOf, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  cases h
  · exact ZMod.val_lt (x i).1
  · exact ZMod.val_lt (x i).2
theorem size_one (h : Bool) (n : ℕ) : Form.size [(h, n)] = (n * width h + 7) / 8 := by simp [Form.size]
theorem pack_one (h : Bool) (n : ℕ) (x : Vals) : MoulinHelped.pack [(h, n)] x = wrote (width h) (wordsOf h n x) := by
  rw [MoulinHelped.pack, MoulinHelped.pack, List.append_nil, wrote, wordsOf_length, size_one, Nat.mul_comm n, show wordsOf h n x = .ofFn fun i : Fin n =>
    if h then (x i).2.val else (x i).1.val from List.ext_getElem (by simp) fun _ _ _ => by simp [wordsOf], packed_ofFn, Finset.sum_range]
theorem taken_pack (h : Bool) (n : ℕ) (x : Vals) : taken (width h) n (MoulinHelped.pack [(h, n)] x) = wordsOf h n x := by
  have := taken_wrote (l := wordsOf h n x) fun y hy => (wordsOf_lt y hy).trans_le (modulus_le h)
  rwa [wordsOf_length, ← pack_one] at this
theorem count_of_size (h : Bool) (n : ℕ) : 8 * Form.size [(h, n)] / width h = n := by
  rw [size_one]; cases h <;> simp only [width, if_true, Bool.false_eq_true, if_false] <;> omega
theorem integer_num : ∀ y : Bytes, integer y = num y
  | [] => rfl
  | _ :: y => congrArg (_ + 256 * ·) (integer_num y)
theorem unpack_one (h : Bool) {n : ℕ} {y : Bytes} (hl : y.length = Form.size [(h, n)]) {i : ℕ} (hi : i < n) :
    MoulinHelped.unpack [(h, n)] y i = if h then (0, (win (num y) (width h * i) (width h) : Fq)) else ((win (num y) (width h * i) (width h) : Moulin.Fp), 0) := by
  rw [MoulinHelped.unpack, List.take_of_length_le hl.le, integer_num]
  cases h <;> simp [cat, span, MoulinHelped.unpack, hi, win]
theorem packs_iff {h : Bool} {n : ℕ} {y : Bytes} : (∃ x, y = MoulinHelped.pack [(h, n)] x) ↔ y.length = Form.size [(h, n)] ∧
    num y < 2 ^ (n * width h) ∧ ∀ z ∈ taken (width h) n y, z < modulus h := by
  constructor
  · rintro ⟨x, rfl⟩
    have lt := fun y hy => (wordsOf_lt (h := h) (n := n) (x := x) y hy).trans_le (modulus_le h)
    refine ⟨Byte.pack_length .., ?_, taken_pack h n x ▸ wordsOf_lt⟩
    rw [pack_one, num_wrote lt, Nat.mul_comm]
    simpa using packed_lt lt
  · rintro ⟨a, b, c⟩
    refine ⟨MoulinHelped.unpack [(h, n)] y, ?_⟩
    rw [pack_one, show wordsOf h n (MoulinHelped.unpack [(h, n)] y) = taken (width h) n y from ?_,
      wrote_taken (by rw [a, size_one, Nat.mul_comm]) (by rwa [Nat.mul_comm])]
    refine List.ext_getElem (by simp) fun i hi h2 => ?_
    have lt := c _ (List.getElem_mem h2)
    simp only [wordsOf, List.getElem_map, List.getElem_range, unpack_one h a (show i < n by simpa using hi), taken, List.getElem_ofFn] at lt ⊢
    cases h <;> exact ZMod.val_natCast_of_lt lt
theorem packs_cons {x : Bool × ℕ} {f : Form} {y : Bytes} : (∃ v, y = MoulinHelped.pack (x :: f) v) ↔
    (∃ v, y.take (Form.size [x]) = MoulinHelped.pack [x] v) ∧ ∃ v, y.drop (Form.size [x]) = MoulinHelped.pack f v := by
  have e : ∀ v, MoulinHelped.pack (x :: f) v = MoulinHelped.pack [x] v ++ MoulinHelped.pack f (skip (span x) v) := fun v => by simp [MoulinHelped.pack]
  constructor
  · rintro ⟨v, rfl⟩
    rw [e, List.take_left' (Byte.pack_length ..), List.drop_left' (Byte.pack_length ..)]
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · rintro ⟨⟨v, a⟩, w, b⟩
    refine ⟨cat (span x) v w, ?_⟩
    rw [e, show skip (span x) (cat (span x) v w) = w by funext i; simp [skip, cat], ← b,
      Byte.pack_congr [x] _ v (fun i hi => by simp [cat, show i < (span x).1 by simpa [Form.span] using hi])
        (fun i hi => by simp [cat, show i < (span x).2 by simpa [Form.span] using hi]), ← a, List.take_append_drop]
end Refine.Helped.Bits
