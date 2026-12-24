import LedgerRules.SpanVerifier
import CellCircuit.RealBlake3World
/-! The narrow block matrices that Vf reads (and the key binds) are Lean's: a block that satisfies them is a true BLAKE3 call or adder. -/
namespace LedgerRules.BackendDecider
open Bits
variable (k : ByteArray)
/-- the entries of row r of the matrix at o -/
def kl (o r : Nat) : List Nat := let a := kw k (o + r); (List.range' (o + 16385 + a) (min (kw k (o + r + 1) - a) 16384)).map (kc k)
theorem xs_eq (T : Fs) : ∀ n i a b c, xs k T n i a b c = ((List.range' i n).map (kc k)).foldl (fun s j => s + T[j]!) ⟨a, b, c⟩
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => xs_eq T n ..
/-- verifier and decider sum over these lists -/
theorem krow_eq (T o r) : krow k T o r = (kl k o r).foldl (fun s j => s + T[j]!) 0 := xs_eq ..
def SatK (z : Nat → BitVec 64) : Prop := let O := ko k; ∀ r < 16384, (Bits.ev z (kl k O[0]! r) && Bits.ev z (kl k O[1]! r)) = Bits.ev z (kl k O[2]! r)
def eq1 (o : Nat) (M H : List (List Nat)) : Bool := (List.range 256).all fun j => (List.range 64).all fun i =>
  if 187 ≤ j ∧ j < 191 then row M j i = [] ∧ (kl k o (256 * i + j)).Perm (row H (j - 187) i) else kl k o (256 * i + j) = row M j i
def blkEq : Bool := let O := ko k; eq1 k O[0]! Dump.A UpperBlocks.A && eq1 k O[1]! Dump.B UpperBlocks.B && eq1 k O[2]! Dump.C UpperBlocks.C
theorem ev_perm {z a b} (h : List.Perm a b) : Bits.ev z a = Bits.ev z b := by induction h <;> simp_all [Bits.ev, Bool.xor_left_comm]
attribute [local irreducible] Dump.A Dump.B Dump.C UpperBlocks.A UpperBlocks.B UpperBlocks.C kl row ko
theorem blk_bk {k z} (e : blkEq k = true) (h : SatK k z) : Leaf.BK Leaf.RealLg z := by
  simp only [blkEq, eq1, Bool.and_eq_true, List.all_eq_true, List.mem_range] at e
  refine Leaf.full_bk ⟨fun j a i b => ?_, fun j a i b => ?_⟩
  · have x := e.1.1 j a i b; have y := e.1.2 j a i b; have u := e.2 j a i b
    split_ifs at x y u <;> simp only [decide_eq_true_eq] at x y u
    · rw [x.1, y.1, u.1]; rfl
    · rw [← x, ← y, ← u]; exact h _ (by omega)
  · have x := e.1.1 (187 + j) (by omega) i b; have y := e.1.2 (187 + j) (by omega) i b; have u := e.2 (187 + j) (by omega) i b
    rw [if_pos (by omega), decide_eq_true_eq, Nat.add_sub_cancel_left] at x y u
    rw [← ev_perm x.2, ← ev_perm y.2, ← ev_perm u.2]; exact h _ (by omega)
#print axioms blk_bk
#print axioms krow_eq
end LedgerRules.BackendDecider
