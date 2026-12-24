import Coordinator.Stmt
/-! A dispute pair from a phase holds a corrupt holder. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section
variable (code : Entry → Lang.Proc) (R : Coordinator) (ask : Lang.Proc) (W : Num → Com) (c : Docket) (w : World Lang.Store)
/-- The adversary names positions i, j and a kind k. A call has faulted; or no session lacked a good party, the coordinator had the values
of the stores, and it holds a claim of i on a view tag (0) or a term (3 to 5) of j, although both holders are honest. -/
def mispaired (r : List Nat × Stage PartySlots) (y : Runner := Lang.Proc.events) : Orc Bool :=
  let i := r.1.getD 0 0 % 128; let j := r.1.getD 1 0 % 128; let k := r.1.getD 2 0 % 6
  (r.2.run ask [i, j, k] [] [] [] y).map fun x => decide (x.2.flag = true ∨ ¬ w.NoGood W ∧ c.Agreed W w ∧
    x.1 ≠ [] ∧ k ∉ [1, 2] ∧ Honest W (c.who i) ∧ Honest W (c.who j))
def Pairs (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Docket → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded code red fun W c w B => (c.stage (fun _ => codeMachine code) R W w B).bind (mispaired ask W c w ·)
end
end Threshold.Moulin.Out
