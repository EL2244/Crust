import Coordinator.LineStmt
/-! The test on the lists of round 19 names no honest holder. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- The committee, the record, and by position a process before and after the reply to round 18. -/
structure Roll where
  d : Num
  raw : Raw
  hs : List (Nat × Nat)
variable (code : Entry → Lang.Proc) (J : BatchCoord) (rd : List Nat → Nat × (Nat → Octets × Octets)) (W : Num → Com) (c : Roll) (w : World Lang.Store)
/-- The second process at position k has taken the replies and is past the commit point. Its last call is made again on the store of the
first, on the machine m k. The result is the answer, if the call leads to the store of the second, and whether it has faulted. -/
def Roll.again (k : Nat) (m : Nat → Machine XQ Lang.Store := fun _ => codeMachine code) : Orc (Bytes × Bool) :=
  match c.hs[k]?.bind (w.procs[·.1]?), c.hs[k]?.bind (w.procs[·.2]?) with
  | some P, some Q => if Q.who = (c.d, (setOf c.raw.1.nat).getD k 128) ∧ c.raw.record.Took W Q ∧ Q.calls.length = 18 ∧ Q.store.1.head? = some 3 then
      ((m k).exec .step P.store ⟨(Q.calls.getLast?.map (·.inp)).getD [], [], [], []⟩).map fun l =>
        (if stored l = some Q.store then heard l else [], wrong l) else .ret ([], false)
  | _, _ => .ret ([], false)
/-- rd reads a column from the numbers of B, and by position a sum and a message. A call has faulted; or no session was without a good party, each honest holder
has sent message 19 after the replies in the record, and one of them is named on nine bytes of each message. -/
def misread (B : Player Unit) (m : Nat → Machine XQ Lang.Store := fun _ => codeMachine code) (e : Runner := Lang.Proc.events) : Orc Bool := do
  let x := rd (← B.ask); let H := (holders c.raw.1.nat).take 128; let hon := fun k => Honest W (c.d, H.getD k 128)
  let us ← (List.range H.length).mapM fun k => if hon k then c.again code W w k m else pure ((x.2 k).2.nat, false)
  let ms := us.map (·.1)
  let part := fun y n => ms.flatMap fun a => tab n fun t => a.getD (64 * (H.length - 1) + y + t) 0
  let v ← (← c.raw.record.ledger J e).look J.list (le 2 x.1) ((List.range H.length).flatMap fun k => (x.2 k).1.nat) (part 0 64) (part (64 + (9 * (x.1 % 2 ^ 16) - 6 * ((x.1 % 2 ^ 16) / 23765))) 9) e
  return decide (true ∈ w.flag :: us.map (·.2) ∨ v.2 = true ∨ ¬ w.NoGood W ∧ c.raw.2.2.1.length = 18 ∧
    (∀ k, hon k → 1 < (ms.getD k []).length) ∧ ∃ k, hon k ∧ v.1.getD k 0 ≠ 0)
def Lists (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Roll → (n k r g : Nat) → KemAdv) : Prop := ∀ rd, Bounded code red (misread code J rd)
end
end Threshold.Moulin.Out
