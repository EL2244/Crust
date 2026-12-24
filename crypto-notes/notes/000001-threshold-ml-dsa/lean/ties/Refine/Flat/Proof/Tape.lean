import Refine.Flat.Proof.Listing
import Refine.Aggregate.Proof.Rounds.MathTx
/-! # The transcript at category 1, as the code runs it -/
noncomputable section
namespace Refine.Flat
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate
open Aggregate.Iop.Fields (E2 E4 lam)

variable (g : Cell Srt → Val)
/-- A step of the model, under the hash g. -/
def lifted {A : Type} (a : Act A) : Soft Tx A := fun t => (a.on g t).map fun x => (x.1, x.2, False)
/-- The nonce that a draw owes. A failure is noted, and a nonce past the block leaves the state as it is. -/
def owed : Soft Tx Unit := fun t => if t.short 16 then some ((), t, True) else
  let u := g (t.nonced 16).link.next.last
  some ((), (t.nonced 16).drew u 1, ¬ passes 16 (valAt u 8))
/-- Draws after the nonce that new words owe. -/
def coined (n : ℕ) : Soft Tx (List Word) := fun t =>
  if t.link.fresh then (owed g >>= fun _ => lifted g (times Ref.word n)) t else lifted g (times Ref.word n) t

/-- Coins lie in E2, and all values are read in E4. -/
def tapeOne : Tape Tx E4 where
  small := 2
  whole := 4
  el w := algebraMap E2 E4 (e2 (w 0, w 1))
  big w := e4 fun i => w i
  words n := lifted g (Ref.words n)
  hint n := lifted g (hint n)
  absorb w := lifted g (absorb w)
  bare n := lifted g (times Ref.word n)
  coin := coined g
  grind b := lifted g (Ref.grind b)
  grindSub b := lifted g (Ref.grind b)
  drawMap := do let w ← coined g 2; pure fun x => algebraMap E2 E4 (lam (e2 (w.getD 0 0, w.getD 1 0)) x)

end Refine.Flat
