import Sponge.Def
import Small.Stmt
/-! Sponge/Machine on the small machine. -/
namespace Small
open Threshold Threshold.Processor
open Lang Sponge

variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- The word at fp + 8 is the address of the state. The result is 0, and the workspace from fp on holds anything afterwards. An empty
leak marks the call. -/
def Call.permute (s : State) : Option (Events × State) := do
  let fp := s.reg c.T.fp
  let a := load s.mem (fp + 8) 8
  guard (inside [(c.P.work, c.work)] fp 16 ∧ inside c.rights.write a 200)
  let y := π fun i => .ofNat 256 (rd s.mem (a + i))
  let t ← c.leave s (c.T.free ++ c.T.own) fun x => fp ≤ x ∧ x < c.P.work + c.work
  pure ([.leak [], .leak [s.ip, t.ip, fp, s.reg c.T.sp, load s.mem fp 8, a]],
    { t.set 0 0 with mem := splice t.mem a (.ofFn fun i => (y i).val) })
/-- As Call.run, with the code of the hash functions, and with π at byte k of the binary. -/
def Call.runOn : Nat → State → Events
  | 0, _ => [.fault]
  | n + 1, s =>
    if s.ip = c.P.back then c.last s else
    match (match (c.P.caller.drop 1).idxOf? s.ip with
      | some j => c.out (j + 1) s
      | none => if s.ip = c.P.code + k then c.permute π s else c.step s) with
    | some (l, t) => l ++ Call.runOn n t
    | none => [.fault]

end Small
