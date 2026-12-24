import Refine.Flat.Proof.Table.Files
import Aggregate.Inner.Statement.BoolHalf
/-! # The test of the two diagrams against 256 expressions of a circuit -/
namespace Refine.Flat.Table
open Refine.Flat.Tables Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Inner

noncomputable section
/-- The bits of b at the even places, and the place of bit b of a word and bit b' of a row. -/
def spread (b : ℕ) : ℕ := Nat.land (Nat.shiftRight 0x555554551550545544541540515514511510505504501500455454451450445444441440415414411410405404401400155154151150145144141140115114111110105104101100055054051050045044041040015014011010005004001000 (Nat.mul 12 b)) 4095
@[inherit_doc spread]
def cell (b b' : ℕ) : ℕ := Nat.add (spread b) (Nat.mul 2 (spread b'))
/-- The sum of the bits at g i over the set bits i of m below n. -/
def gather (m : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i r => cond (clear m i) r (Nat.xor (Nat.shiftLeft 1 (g i)) r)) n
def rotTable (m r : ℕ) : ℕ := gather m (fun b => cell b (Nat.mod (Nat.add b r) 64)) 64
def spreadTable (s m : ℕ) : ℕ := gather m (fun b' => cell s b') 64
def keyOf (idx w : ℕ) : ℕ := Nat.add (Nat.mul 128 idx) (Nat.mul 1048576 w)
abbrev Entries : Type := List (ℕ × ℕ)
/-- The entries of a list of terms, put before others. -/
def termEntries (idx : ℕ) (k : Entries → Bool) (ts : List Term) : Entries → Bool :=
  @List.rec _ (fun _ => Entries → Bool) k (fun t _ ih a => @Term.rec (fun _ => Bool)
    (fun w m r => lit w fun w => lit m.toNat fun m => lit r fun r => cond (Nat.ble w 8191)
      (lit (keyOf idx w) fun key => ih ((key, rotTable m r) :: a)) false)
    (fun w s m => lit w fun w => lit m.toNat fun m => lit s fun s => cond (Nat.ble w 8191) (cond (Nat.ble s 63)
      (lit (keyOf idx w) fun key => ih ((key, spreadTable s m) :: a)) false) false) t) ts
/-- The entries of the terms, and those of the constants, of n expressions from a on. -/
def allEntries (e : ℕ → WordExpr) (a : ℕ) (k : Entries → Entries → Bool) (n : ℕ) : Entries → Entries → Bool :=
  @Nat.rec (fun _ => Entries → Entries → Bool) k (fun j ih x y => lit (Nat.add a j) fun idx =>
    @WordExpr.rec (fun _ => Bool) (fun ts c => lit c.toNat fun c => lit (Nat.mul 128 idx) fun key =>
      termEntries idx (fun x' => ih x' ((key, c) :: y)) ts x) (e idx)) n
/-- Both diagrams hold the expressions e at the indices from 256 R on, in the half cr. -/
def blockOk (e : ℕ → WordExpr) (cr R : ℕ) : Bool :=
  grow 7 termsParts fun t _ => grow 2 constantsParts fun u _ =>
  forced (lowerSpans (headOf termsHead) 12) fun l₁ => forced (upperSpans (headOf termsHead) 12 27) fun l₂ =>
  forced (lowerSpans (headOf constantsHead) 6) fun l₃ => forced (upperSpans (headOf constantsHead) 6 14) fun l₄ =>
  lit (Nat.add (Nat.mul 64 cr) (Nat.mul 32768 R)) fun fv => lit (Nat.mul 256 R) fun a =>
  allEntries e a (fun x y => cond (upper (kidsOf 39 t) 1015872 fv (lower (kidsOf 39 t) l₁) l₂ 15808 x)
    (upper (kidsOf 20 u) 1015872 fv (lower (kidsOf 20 u) l₃) l₄ 449 y) false) 256 [] []
end

end Refine.Flat.Table
