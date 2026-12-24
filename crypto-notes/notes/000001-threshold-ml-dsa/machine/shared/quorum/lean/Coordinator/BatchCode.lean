import Coordinator.BatchStmt
import Honest.Code
/-! The batch of Coordinator/BatchStmt on the program text of honest places, and a control. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot Job
open Spec Hon L Lang Classical
noncomputable section
variable (O : Oracle) (o : Ops) (x : Mixed) (J : Job) (i : Place)

/-- The program text at place i, on the replies of the run. -/
def Mixed.partyCode : Nat → PartyCode
  | 0 => J.start O x.c.W i
  | n + 1 => if Hears x.c.R (n + 1) i then (partyCode n).act O (entryAt n) ((x.run o (n + 1)).2.2.2 i) [] [] [] else { partyCode n with out := [] }
/-- After a valid start it does not fault, gives the messages and the disclosure of the run, and its store stands for the process. -/
def Obeys : Prop := ∃ Rep, Refines JCode.entry fits Rep ∧ ∀ O o (x : Mixed) (J : Job) i n, Tied O o → x.c.R.Ok → x.c.hd.kind = .batch → x.C.hd = x.c.hd → J.C = x.C →
  J.Fit O x.c.W o x.c.U → (∀ j, Octs 64 (x.C.kem j) ∧ Octs 64 (x.C.hedge j) ∧ x.C.per j < 2 ^ 64) → (∀ r, Octs 64 (x.C.salt r)) → (∀ m j, IsBytes (x.bad m j)) →
  i ∈ x.c.R.places → x.hon i → let h := x.partyCode O o J i n; let z := h.act O .close [] [] [] []
  z.clean ∧ h.out = x.msg o (n + 1) i ∧ z.out = x.told o (n + 1) i ∧ Rep x.c.W x.c.U o (some ((x.run o n).1 i)) h.store
/-- Outside the rare events, and if the entries of round 19 fit, the premises of GoesOn hold for each set H of honest places, the others sending true messages. -/
def Met : Prop := ∀ o (x : Mixed) H n, let R := x.c.R; let rid := (x.rs o 2).rid; let z := { x with hon := H, bad := fun m => if m = 0 then x.told o n else x.msg o m }
  (∀ i, x.hon i) → R.Ok → x.c.hd.kind = .batch → x.C.hd = x.c.hd → x.C.name = some x.c.x.name → (∀ r, Octs 64 (x.C.salt r)) → (∀ m i, x.bad m i = []) →
  (∀ i ∈ R.places, ∀ j ∈ x.mates 2 i, x.key o i j = x.key o j i) → (side o x.c.U x.c.hd x.C.salt rid).wd 1 ≠ .none → x.Test o 19 →
  ¬ E2E.Hon.FewP R (fun ⟨_, l, i, j, t⟩ => if i ∈ R.places then (Spec.fetch o R i rid (fun _ => zeros 64) ((x.run o 1).1 i).rk).p l i j t else 0) →
  2 ≤ n → n ≤ 21 → z.run o = x.run o ∧ (∀ m i, IsBytes (z.bad m i)) ∧ z.Calm o 2 (z.told o n) rid true ∧
    (∀ m, 3 ≤ m → m ≤ n → z.Calm o m (z.msg o m) (z.rs o m).th false) ∧ ∀ m, 2 ≤ m → m < n → z.Came o m ∧ z.Test o m
end
end Threshold.Moulin.Out
