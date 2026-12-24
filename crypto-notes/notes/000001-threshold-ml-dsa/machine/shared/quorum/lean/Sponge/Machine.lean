import Sponge.Def
import Processor.Stmt
/-! The machine with the permutation in the place of one function of the binary. -/
namespace Threshold.Processor
open Lang Sponge

variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- The word at fp + 8 is the address of the state. The result is 0, and the workspace from fp on holds anything afterwards. An empty
leak marks the call. -/
def Call.permute (s : State) : Option (Events × State) := do
  let fp := val s c.T.fp
  let a := load s.mem (fp + 8) 8
  guard (inside [(c.P.work, c.work)] fp 16 ∧ inside c.rights.write a 200)
  let y := π fun i => .ofNat 256 (load s.mem (a + i) 1)
  let t ← c.leave s (c.T.sp :: c.T.fp :: c.T.kept) fun x => fp ≤ x ∧ x < c.P.work + c.work
  pure ([.leak [], .leak [s.rip.toNat, t.rip.toNat, fp, val s c.T.sp, load s.mem fp 8, a]],
    { t with reg := fun l => if l = c.T.res then 0 else t.reg l, mem := Machine.splice t.mem a (.ofFn fun i => (y i).val) })
/-- As Call.move, with the code of the hash functions, and with π at byte k of the binary. -/
def Call.moveOn (s : State) : Option (Events × State) :=
  match (c.P.caller.drop 1).idxOf? s.rip.toNat with
  | some j => c.out (j + 1) s
  | none => if s.rip.toNat = c.P.code + k then c.permute π s else c.step s
noncomputable def Call.runOn (s : State) : Events := c.result (c.moveOn k π) s

variable {ε : Type} (B : Binary ε) (code : ε → Proc)
/-- The events of a call under the calling program S. -/
noncomputable def Caller.eventsOn (S : Caller ε) (e : ε) (ins : List Bytes) : Events := (S.call B code e ins).runOn k π (S.start e ins)
end Threshold.Processor
