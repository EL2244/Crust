import Proof.Frodo.Words

/-!
# Sums of words in another order

A routine adds the terms of a product in blocks, in lanes and in wider words. `bsum` of
`Proof/Frodo/Words.lean` is the same word in each of those orders.
-/

namespace FrodoAsm.Frodo

variable {w : Nat}

theorem bsum_zero (f : Nat → BitVec w) : bsum 0 f = 0#w := rfl

theorem bsum_succ (n : Nat) (f : Nat → BitVec w) : bsum (n + 1) f = bsum n f + f n := rfl

theorem bsum_one (f : Nat → BitVec w) : bsum 1 f = f 0 := BitVec.zero_add _

theorem bsum_two (f : Nat → BitVec w) : bsum 2 f = f 0 + f 1 := by rw [bsum_succ, bsum_one]

theorem bsum_four (f : Nat → BitVec w) : bsum 4 f = f 0 + f 1 + f 2 + f 3 := by
  rw [bsum_succ, bsum_succ, bsum_two]

theorem bsum_eight (f : Nat → BitVec w) :
    bsum 8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [bsum_succ, bsum_succ, bsum_succ, bsum_succ, bsum_four]

theorem bsum_zeros (n : Nat) : bsum n (fun _ => 0#w) = 0#w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum_succ, ih, BitVec.add_zero]

theorem bsum_add (m n : Nat) (f : Nat → BitVec w) :
    bsum (m + n) f = bsum m f + bsum n fun k => f (m + k) := by
  induction n with
  | zero => rw [Nat.add_zero, bsum_zero, BitVec.add_zero]
  | succ n ih => rw [← Nat.add_assoc, bsum_succ, bsum_succ, ih, BitVec.add_assoc]

theorem bsum_split {m n : Nat} (h : m ≤ n) (f : Nat → BitVec w) :
    bsum n f = bsum m f + bsum (n - m) fun k => f (m + k) := by
  rw [← bsum_add, Nat.add_sub_cancel' h]

/-- Terms that are zero from the `m`th on add nothing. -/
theorem bsum_of_zero_tail {m n : Nat} (h : m ≤ n) {f : Nat → BitVec w}
    (hz : ∀ k, m ≤ k → k < n → f k = 0#w) : bsum n f = bsum m f := by
  rw [bsum_split h, bsum_congr (g := fun _ => 0#w) fun k hk => hz (m + k) (by omega) (by omega),
    bsum_zeros, BitVec.add_zero]

/-- A block of `b` terms more, which is a pass of a loop. -/
theorem bsum_block_succ (t b : Nat) (f : Nat → BitVec w) :
    bsum ((t + 1) * b) f = bsum (t * b) f + bsum b fun l => f (t * b + l) := by
  rw [Nat.add_mul, Nat.one_mul, bsum_add]

/-- The same with the size of a block first. -/
theorem bsum_block_succ' (b t : Nat) (f : Nat → BitVec w) :
    bsum (b * (t + 1)) f = bsum (b * t) f + bsum b fun l => f (b * t + l) := by
  rw [Nat.mul_add, Nat.mul_one, bsum_add]

theorem bsum_add_distrib (n : Nat) (f g : Nat → BitVec w) :
    bsum n (fun k => f k + g k) = bsum n f + bsum n g := by
  induction n with
  | zero => exact (BitVec.add_zero _).symm
  | succ n ih =>
    rw [bsum_succ, bsum_succ, bsum_succ, ih]
    ac_rfl

theorem mul_bsum (c : BitVec w) (n : Nat) (f : Nat → BitVec w) :
    c * bsum n f = bsum n fun k => c * f k := by
  induction n with
  | zero => exact BitVec.mul_zero
  | succ n ih => rw [bsum_succ, bsum_succ, BitVec.mul_add, ih]

theorem neg_bsum (n : Nat) (f : Nat → BitVec w) : -bsum n f = bsum n fun k => -f k := by
  induction n with
  | zero => exact BitVec.neg_zero w
  | succ n ih => rw [bsum_succ, bsum_succ, BitVec.neg_add, ih, BitVec.sub_eq_add_neg]

theorem bsum_swap (m n : Nat) (f : Nat → Nat → BitVec w) :
    bsum m (fun i => bsum n fun j => f i j) = bsum n fun j => bsum m fun i => f i j := by
  induction m with
  | zero => exact (bsum_zeros n).symm
  | succ m ih => simp only [bsum_succ, ih, bsum_add_distrib]

/-- `m` blocks of `b` terms. -/
theorem bsum_blocks (m b : Nat) (f : Nat → BitVec w) :
    bsum (m * b) f = bsum m fun t => bsum b fun l => f (t * b + l) := by
  induction m with
  | zero => rw [Nat.zero_mul, bsum_zero, bsum_zero]
  | succ m ih => rw [bsum_block_succ, ih, bsum_succ]

/-- The same with the size of a block first. -/
theorem bsum_blocks' (b m : Nat) (f : Nat → BitVec w) :
    bsum (b * m) f = bsum m fun t => bsum b fun l => f (b * t + l) := by
  simp only [Nat.mul_comm b, bsum_blocks]

/-- `m` blocks of `b` terms, added lane by lane: term `l` of every block, for each `l`. -/
theorem bsum_lanes' (b m : Nat) (f : Nat → BitVec w) :
    bsum (b * m) f = bsum b fun l => bsum m fun t => f (b * t + l) := by
  rw [bsum_blocks', bsum_swap]

/-- Terms in pairs, as `VPMADDWD` adds them. -/
theorem bsum_pairs (m : Nat) (f : Nat → BitVec w) :
    bsum (2 * m) f = bsum m fun t => f (2 * t) + f (2 * t + 1) := by
  simp only [bsum_blocks', bsum_two, Nat.add_zero]

theorem setWidth_bsum {v : Nat} (h : v ≤ w) (n : Nat) (f : Nat → BitVec w) :
    (bsum n f).setWidth v = bsum n fun k => (f k).setWidth v := by
  induction n with
  | zero => exact BitVec.setWidth_zero _ _
  | succ n ih => rw [bsum_succ, bsum_succ, BitVec.setWidth_add _ _ h, ih]

end FrodoAsm.Frodo
