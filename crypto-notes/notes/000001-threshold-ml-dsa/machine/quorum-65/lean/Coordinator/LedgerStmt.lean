import Coordinator.Stmt
/-! The record of a batch: the coordinator gets the public values of the ready stores from task, stored share and the replies that it has sent. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- The entries on the record: start, record of a reply, values for a request, and tests of a form, of message 20 and of the lists of round
19. On the store of a replay: disclosure, reply, comparison. -/
structure BatchCoord where
  («open» note sheet form load list tell step same : Lang.Proc)
/-- The task, the public part of a stored share, the records of the replies, and what the scratch holds. -/
structure Record where
  (task file : Bytes)
  xs : List Bytes
  junk : Nat → Fin 256
def blank (a : Nat) (b : Bytes) : Stage Unit := ⟨(.replicate a 0, b), (), fun _ => [], [], false, [], 0, 0⟩
/-- A call that reads the record of the coordinator: a commit that changes it counts as a fault. -/
def Stage.look (s : Stage Unit) (p : Lang.Proc) (a b : Bytes) (c d : Bytes := []) (y : Runner := Lang.Proc.events) : Orc (Bytes × Bool) :=
  (s.run p a b c d y).map fun x => (x.1, x.2.flag || x.2.phaseCoord.1 ≠ s.phaseCoord.1)
variable (code : Entry → Lang.Proc) (J : BatchCoord) (W : Num → Com) (r : Record)
def Record.ledger (y : Runner := Lang.Proc.events) : Orc (Stage Unit) := ((blank (2 ^ 18) []).run J.open r.task r.file [] [] y).bind fun s =>
  ((r.xs.take 20).foldlM (fun s x => (Stage.run s J.note x [] [] [] y).map (·.2)) s.2).map fun s => { s with phaseCoord := (s.phaseCoord.1, tab (2 ^ 25) (r.junk ·)) }
/-- The records hold the first reply, and of the later ones the common part and the list of hashes around an empty private part. The last
reply may come again. -/
def Record.Notes (ys : List Bytes) : Prop := ∀ (n : Nat) y, ys[n]? = some y → ∃ x, r.xs[min n 19]? = some x ∧ if n = 0 then x = y else
  ∃ c v rc, ComOk c ∧ y = encC c ++ v ++ rc ∧ x = encC c ++ .replicate 24 0 ++ rc ∧ rc.length = 64 * r.task.getD (if n < 18 then 67 else 66) 0
/-- P has started on this task, the stored share holds name, key and head of P, and P has taken replies with these records only. -/
def Record.Took (P : Proc Lang.Store) : Prop := P.task.e = .batch ∧ P.task.inp = r.task ∧ r.file.length = 6637 ∧
  r.file.take 6636 = r.task.take 64 ++ cut P.store.1 1 6560 ++ head W P.who.1 ∧ r.Notes ((P.calls.filter (·.e ∈ [Entry.first, .step])).map (·.inp))
abbrev Raw := Octets × Octets × List Octets × (Nat → Fin 256)
def Raw.record (x : Raw) : Record := ⟨x.1.nat, x.2.1.nat, x.2.2.1.map (·.nat), x.2.2.2⟩

/-- A call has faulted; or the request has at most four items, and: a ready, living process has taken the replies, and the record gives
other values than pk, head, rid, th, commitments and holders in its store; or the coordinator of a phase has its values from the record, the
stored share has the head of the committee, and all ready holders have taken the replies, but the premise Agreed of Finishes fails. -/
def unsheeted (c : Raw × Docket) (w : World Lang.Store) (_ : Player Unit) (y : Runner := Lang.Proc.events) : Orc Bool := do
  let r := c.1.record
  let x ← (← r.ledger J y).look J.sheet c.2.req.nat [] [] [] y
  return decide (w.flag = true ∨ x.2 = true ∨ c.2.req.length ≤ 40 ∧ ((∃ P ∈ w.procs, let s := P.store
    r.Took W P ∧ Up s ∧ x.1 ≠ cut s.1 1 1952 ++ head W P.who.1 ++ cut s.1 7040 128 ++
      (nonces c.2.I).flatMap (fun a => cut s.1 (127264 + 6144 * a) 6144) ++ cut s.1 6576 (s.1.getD 6567 0)) ∨
    x.1 ≠ [] ∧ c.2.seen.nat = x.1 ∧ cut r.file 6624 12 = head W c.2.d ∧
      (∀ h ∈ c.2.hs, ∀ P, w.procs[h]? = some P → Up P.store → r.Took W P) ∧ ¬ c.2.Agreed W w))
def Agrees (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (Raw × Docket) → (n k r g : Nat) → KemAdv) : Prop := Bounded code red (unsheeted J)
end
end Threshold.Moulin.Out
