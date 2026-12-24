import Proof.Standards.Aes
import Proof.Standards.Sponge
import Spec.Frodo

/-!
# The contracts over words of 16 bits

The contracts of `Spec/Frodo.lean` are over integers modulo `2 ^ 16`, and a routine computes
on words. `w16` is an entry as a word and `bsum` a sum of words. `is_as_of`, `is_sa_of`,
`is_sa_tile_of` and `adds_rows_of` give each contract from its equation of words.
-/

namespace FrodoAsm.Frodo

/-- Entry `i` of an array of 16-bit words, as a word. -/
def w16 (m : List (BitVec 8)) (i : Nat) : BitVec 16 := nth (2 * i + 1) m ++ nth (2 * i) m

/-- `f 0 + ... + f (n - 1)` of words. -/
def bsum {w : Nat} : Nat → (Nat → BitVec w) → BitVec w
  | 0, _ => 0#w
  | n + 1, f => bsum n f + f n

theorem bsum_congr {w n : Nat} {f g : Nat → BitVec w} (h : ∀ k, k < n → f k = g k) :
    bsum n f = bsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bsum, bsum, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

theorem word_eq (m : List (BitVec 8)) (i : Nat) : word m i = ((w16 m i).toNat : Int) := by
  have h := (nth (2 * i) m).isLt
  rw [word, w16, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  omega

theorem ofInt_word (m : List (BitVec 8)) (i : Nat) : BitVec.ofInt 16 (word m i) = w16 m i := by
  rw [word_eq, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_sum (w n : Nat) (f : Nat → Int) :
    BitVec.ofInt w (sum n f) = bsum n fun k => BitVec.ofInt w (f k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, bsum, BitVec.ofInt_add, ih]

theorem ofInt_dot (w n : Nat) (x y : Nat → Int) :
    BitVec.ofInt w (dot n x y) = bsum n fun k => BitVec.ofInt w (x k) * BitVec.ofInt w (y k) := by
  simp only [dot, ofInt_sum, BitVec.ofInt_mul]

/-- An entry whose word is that of an integer is the integer modulo `2 ^ 16`. -/
theorem word_eq_emod {m : List (BitVec 8)} {i : Nat} {v : Int} (h : w16 m i = BitVec.ofInt 16 v) :
    word m i = v % 0x10000 := by
  rw [word_eq, h, BitVec.toNat_ofInt]
  show (((v % 65536).toNat : Nat) : Int) = v % 65536
  omega

/-- An entry is an integer modulo `2 ^ 16` where its word is that of the integer, and only
there. -/
theorem word_eq_emod_iff {m : List (BitVec 8)} {i : Nat} {v : Int} :
    word m i = v % 0x10000 ↔ w16 m i = BitVec.ofInt 16 v := by
  refine ⟨fun h => BitVec.eq_of_toNat_eq ?_, word_eq_emod⟩
  rw [word_eq] at h
  rw [BitVec.toNat_ofInt]
  show _ = (v % 65536).toNat
  omega

/-- Two entries are equal where their words are, and only there. -/
theorem word_eq_word_iff {m m' : List (BitVec 8)} {i j : Nat} :
    word m i = word m' j ↔ w16 m i = w16 m' j := by
  rw [word_eq, word_eq, Int.natCast_inj, BitVec.toNat_inj]

/-- An entry of stored rows, as a word. -/
def stored16 (rows : List (BitVec 8)) (stride r j : Nat) : BitVec 16 :=
  w16 (rows.drop (r * stride)) j

theorem ofInt_stored (rows : List (BitVec 8)) (stride r j : Nat) :
    BitVec.ofInt 16 (stored rows stride r j) = stored16 rows stride r j := by
  rw [stored16, ← ofInt_word]
  simp only [stored, word, nth, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- `is_as` from its equation of words, with `a16` the words of the entries of the matrix. -/
theorem is_as_of {n first count : Nat} {a : Nat → Nat → Int} {a16 : Nat → Nat → BitVec 16}
    {st out : List (BitVec 8)} (ha : ∀ i j, BitVec.ofInt 16 (a i j) = a16 i j)
    (h : ∀ r k, r < count → k < 8 → w16 out (8 * r + k) =
      bsum n fun j => a16 (first + r) j * w16 st (k * n + j)) :
    is_as n a first count st out := fun r k hr hk =>
  word_eq_emod (by simp only [h r k hr hk, ofInt_dot, ha, ofInt_word])

/-- `is_sa` from its equation of words. -/
theorem is_sa_of {tiled : Bool} {n : Nat} {a : Nat → Nat → Int} {a16 : Nat → Nat → BitVec 16}
    {s out : List (BitVec 8)} (ha : ∀ i j, BitVec.ofInt 16 (a i j) = a16 i j)
    (h : ∀ k j, k < 8 → j < n → w16 out (place tiled n k j) =
      bsum n fun i => w16 s (k * n + i) * a16 i j) :
    is_sa tiled n a s out := fun k j hk hj =>
  word_eq_emod (by simp only [h k j hk hj, ofInt_dot, ha, ofInt_word])

/-- `is_sa_tile` from its equation of words. -/
theorem is_sa_tile_of {n first : Nat} {a : Nat → Nat → Int} {a16 : Nat → Nat → BitVec 16}
    {s out : List (BitVec 8)} (ha : ∀ i j, BitVec.ofInt 16 (a i j) = a16 i j)
    (h : ∀ k t, k < 8 → t < 8 → w16 out (8 * k + t) =
      bsum n fun i => w16 s (k * n + i) * a16 i (first + t)) :
    is_sa_tile n a first s out := fun k t hk ht =>
  word_eq_emod (by simp only [h k t hk ht, ofInt_dot, ha, ofInt_word])

/-- `adds_rows` from its equation of words. -/
theorem adds_rows_of {tiled : Bool} {n first count : Nat} {a : Nat → Nat → Int}
    {a16 : Nat → Nat → BitVec 16} {s before after : List (BitVec 8)}
    (ha : ∀ i j, BitVec.ofInt 16 (a i j) = a16 i j)
    (h : ∀ k j, k < 8 → j < n → w16 after (place tiled n k j) =
      w16 before (place tiled n k j) + bsum count fun r => w16 s (k * n + first + r) * a16 r j) :
    adds_rows tiled n a first count s before after := fun k j hk hj =>
  word_eq_emod (by simp only [h k j hk hj, BitVec.ofInt_add, ofInt_dot, ha, ofInt_word])

end FrodoAsm.Frodo
