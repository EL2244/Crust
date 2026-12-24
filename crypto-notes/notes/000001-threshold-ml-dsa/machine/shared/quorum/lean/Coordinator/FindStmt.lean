import Coordinator.Stmt
import Coordinator.DisputeCoordStmt
/-! A phase that fails with more than 2f good holders leaves a name, a late holder or a claim, and claims are true. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section
variable (code : Entry → Lang.Proc) (R : Coordinator) (ask : Lang.Proc) (W : Num → Com) (c : Docket × Octets) (w : World Lang.Store)

/-- The claim x of party i on party j, with the fingerprint in the row of the end l. -/
def plaint (i j l : Nat) (x : Bytes) : Orc Bytes := (hearAt code W w (c.1.d, l) (c.2.nat ++ [l, 0])).map fun a =>
  let u := i + j - l; 5 :: c.2.nat ++ [i, j] ++ cut a.1 (64 * (u - if l < u then 1 else 0)) 64 ++ x
/-- Position i has a claim of kind k on position j, and party i makes it. -/
def makes (s : Stage PartySlots) (k i j : Nat) : Orc (Bool × Bool) := do
  let x ← s.run ask [i, j, k] []; let p := c.1.who i
  let a ← hearAt code W w p (c.2.nat ++ [p.2, 1] ++ (← plaint code W c w p.2 (c.1.who j).2 p.2 x.1))
  return (x.1 ≠ [], a.1 ≠ [])
/-- The number of positions j in L on which i has a claim of kind k. -/
def claims (s : Stage PartySlots) (L : List Nat) (i k : Nat) : Orc Nat := (L.mapM fun j => s.run ask [i, j, k] []).map (·.countP (·.1 ≠ []))
/-- The batch has the name c.2, and the adversary names positions i, j and a kind k (0 view tags, 1 and 2 echo tags, 3 to 5 terms). A
call has faulted, or y gives another claim than the text or changes the store; or no session lacked a good party, the coordinator had the values of the stores, and: the
value in the claim is not true at an honest j; or an honest i cannot make its claim on a view tag or a term; or 2f claims stand that a
good i cannot make; or a good holder has taken the request, the phase is over, and the report is short, or more than 2f are good, the
holders Z that are neither named nor late are a quorum for A, no good one has a claim on a view tag from Z, and the outcome is missing, or i in Z
lacks a key that returns nonces and owes no claim on a view tag or term from Z nor 2f claims on echo tags of good holders. -/
def lacking (r : List Nat × Stage PartySlots) (y : Runner := Lang.Proc.events) : Orc Bool := do
  let l := r.1; let s := r.2
  let i := l.getD 0 0 % 128; let j := l.getD 1 0 % 128; let k := l.getD 2 0 % 6; let n := min c.1.S.length 128; let f := (W c.1.d).f
  let x ← s.run ask [i, j, k] [] [] [] y
  let x' ← s.run ask [i, j, k] []
  let v ← shows code W w c.1.d (← plaint code W c w (c.1.who i).2 (c.1.who j).2 (c.1.who j).2 (x.1.take (x.1.length - if x.1.head? = some 3 then 32 else 0)))
  let m ← (List.range n).mapM (makes code ask W c w s k i)
  let Z := (List.range n).filter fun u => ¬ s.Names u ∧ ¬ s.Late u
  let t ← s.good.mapM (claims ask s Z · 0)
  let a ← [0, 3, 4, 5].mapM (claims ask s Z i)
  let e ← [1, 2].mapM (claims ask s s.good i)
  return decide (x.2.flag = true ∨ (x.1, x.2.phaseCoord) ≠ (x'.1, s.phaseCoord) ∨ ¬ w.NoGood W ∧ c.1.Agreed W w ∧
    (∀ h ∈ c.1.hs, ∀ P, w.procs[h]? = some P → P.task.inp.take 64 = c.2.nat) ∧
    (x.1 ≠ [] ∧ Honest W (c.1.who j) ∧ v = false ∨ k ∉ [1, 2] ∧ Honest W (c.1.who i) ∧ m[j]? = some (true, false) ∨
    i ∈ s.good ∧ 2 * f ≤ m.count (true, false) ∨
    (∃ u ∈ s.good, 7 :: c.1.req.nat ∉ s.queue u) ∧ s.told.getD 2 0 ≠ 0 ∧ (s.told.length < 516 ∨ 2 * f < s.good.length ∧ c.1.Wide W Z ∧ t.sum = 0 ∧
      (s.told.getD 1 0 = 0 ∨ back c.1.I (s.told.headD 0) ≠ [] ∧ i ∈ Z ∧ ¬ s.Keyed i ∧ a.sum = 0 ∧ ∀ y ∈ e, y < 2 * f))))
def unfound (B : Player PartySlots) (on : Nat → Machine XQ Lang.Store := fun _ => codeMachine code) (y : Runner := Lang.Proc.events) : Orc Bool :=
  (c.1.stage on R W w B y).bind (lacking code ask W c w · y)
def Finds (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (Docket × Octets) → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded code red (unfound code R ask)
end
end Threshold.Moulin.Out
