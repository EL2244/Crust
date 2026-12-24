import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Context
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Packed.Test

namespace Refine.Aggregate.Packed

open Aggregate.Iop

def nw (g : ℕ) : ℕ := g % 64 + if g < 64 then 5 else 6

def powW (deg : ℕ) : ℕ := nw (powG deg)

def levelOf (top : ℕ) (first : Bool) (before k rate gq t : ℕ) : Level :=
  ⟨k, before - k, before - k + rate, if first then top / 2 ^ (before - k) else 2 * 2 ^ k, gq, t⟩

def levelsOf (top : ℕ) (w : List ℕ) : (n i before : ℕ) → List Level
  | 0, _, _ => []
  | n + 1, i, before =>
    let l := levelOf top (i = 0) before (w.getD (4 * i) 0) (w.getD (4 * i + 1) 0) (w.getD (4 * i + 2) 0)
      (w.getD (4 * i + 3) 0)
    l :: levelsOf top w n (i + 1) l.n

def levelBits (l : Level) : ℕ := l.k * powW 4 + (l.k - 1) * powW 1 + nw l.gq

def afterBits (m gm : ℕ) (ls : List Level) : ℕ :=
  powW (m + 7) + (m - 5) * powW 3 + 5 * powW 4 + nw gm + (ls.map levelBits).sum +
    (ls.getLast?.elim 0 Level.n) * powW 2

def frontBits (lu lf : ℕ) : ℕ :=
  let v := lu + 1 + lf
  powW (13 + v) + (6 + lu) * powW 2 + (4 + lf) * powW 3 + powW 5 +
    5 * (9 * powW 3 + v * powW 2 + powW 5) + (6 + lf) * powW 2

def kindOfWords (w : List ℕ) : Params :=
  let g (i : ℕ) := w.getD i 0
  let e := w.length - 3
  let ls := levelsOf (2 ^ g 0 - g 7) ((w.take e).drop 11) ((e - 11) / 4) 0 (g 0)
  ⟨g (e + 2), g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, [0, 0, 0, 0], g 9, g e, g (e + 1),
    frontBits (g 1) (Nat.clog 2 (g 3 + g 4)) + afterBits (g 5 + 5) (g 9) ls, ls⟩

end Refine.Aggregate.Packed
