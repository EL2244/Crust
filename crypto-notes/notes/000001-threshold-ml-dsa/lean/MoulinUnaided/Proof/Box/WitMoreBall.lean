import MoulinUnaided.Proof.Box.WitNum
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.More
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Wit
open Shared.Gauss (Chal times conj)

def word : ℕ := 0x0123456789abcd
def ball49 : Out := fun i => .ofNat 256 (if i.val < 8 then word / 256 ^ i.val else if i.val < 57 then 199 + i.val else 0)
def c49 : Chal := fun k => if k.val < 207 then 0 else if word.testBit (k.val - 207) then -1 else 1
theorem ball_c49 : sampleInBall ball49 = c49 := funext (by decide +kernel)
theorem card49 : #{n | c49 n ≠ 0} = 49 := by decide +kernel
theorem filter49 : Moulin.Proof.Filter c49 := by unfold Moulin.Proof.Filter; decide +kernel
theorem auto_zero : times c49 (conj c49) 0 = 49 := by decide +kernel
/-- The values of H at strings of other lengths than 48 bytes, which the paths leave free. -/
class Unfixed where h : Bytes → Out
def table49 [Unfixed] : Table
  | .h y => if y.length = 48 then ball49 else Unfixed.h y
  | .a _ => fun _ _ _ => 1
  | .tie rid _ => fun _ _ => rid 0
theorem table_ball49 [Unfixed] (o : Out) : table49 (.h (take 48 o)) = ball49 := by
  rw [table49, if_pos (length_take 48 (by norm_num) o)]
theorem pick49 [Unfixed] (row A mu wt) : (table49.pick row A mu wt).map (·.c) = some c49 := by
  simp [Table.pick, table_ball49, ball_c49, first, List.finRange_succ, filter49]
theorem tilt49 (r : Moulin.Proof.Row) : logRatio r 0 key1 c49 = -588 * r.sc1 ^ 2 := by
  have : sides (fun i => times c49 (conj c49) i * (r.sc1 ^ 2 * unit1 i)) = 0 :=
    (congrArg sides (funext fun i => by ring)).trans (sides_one fun i => times c49 (conj c49) i * r.sc1 ^ 2)
  simp only [logRatio, cross, paired_one, gram_one, this, auto_zero]
  simp [part, unit1]
  ring
end MoulinUnaided.Box.More
