import Coordinator.FindStmt
import Coordinator.TableStmt
/-! The dispute on a claim of a phase names no honest party. With more than 2f good ones it leaves none out as late, and a claim that was made has a finding. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- The stores of the holders; from the dispute on also the order a, the claim x, and the last store of the coordinator in the phase (for the proof). -/
abbrev Suit := PartySlots × Option (Bytes × Bytes × Lang.Store)
variable (code : Entry → Lang.Proc) (R J : Coordinator) (ask : Lang.Proc) (W : Num → Com) (c : Docket × Octets) (w : World Lang.Store)
/-- c.2 is the public part of the stored share. a holds the positions of i and j, the kind and the fingerprint. -/
def endAt (a : Bytes) (n : Nat) : Nat := (c.1.who (a.getD n 0 % 128)).2
def charge (a x : Bytes) : Bytes := 5 :: c.2.nat.take 64 ++ [endAt c a 0, endAt c a 1] ++ cut a 3 64 ++ x
/-- The phase, until hand at a position from 128 on opens the dispute on a claim of the coordinator; there all honest parties start as good. -/
def sue (m : Nat → Machine XQ Lang.Store) (y : Runner) (s : Stage Suit) (x : Move) : Orc ((Option Y × Stage Suit) × Stage Suit) :=
  let go := move R (fun z k a => (c.1.serve m z.1 k a).map fun r => (r.1, (r.2.1, z.2), r.2.2)) (min c.1.S.length 128) (fun k => Honest W (c.1.who k)) s x y
  if s.side.2 ≠ none then sit m J W w c.1.d y s x else match x with
  | .hand k a => if k < 128 then go else (s.run ask [a.nat.getD 0 0 % 128, a.nat.getD 1 0 % 128, a.nat.getD 2 0 % 6] [] [] [] y).bind fun z =>
    (Stage.run ⟨(.replicate (2 ^ 20) 0, []), (s.side.1, some (a.nat, z.1, s.phaseCoord)), fun _ => [],
      (List.range (W c.1.d).N).filter fun k => Honest W (c.1.d, k), z.2.flag, [], 0, 0⟩ J.open (charge c a.nat z.1) c.2.nat [] [] y).map fun r => ((none, r.2), r.2)
  | _ => go
/-- A call has faulted; or there is a claim, and the dispute is not over after four deadlines (two if nothing was made), or the premises
of Finds and Judges hold, the fingerprint is that in the row of each honest end, and: an honest party is named; or more than 2f parties
are good and hold stored shares, and one of them is left out as late, or the dispute is over and a good i counts as without claim, although the claim
is on a view tag or term or it can make it, or the claim was made and neither is i named nor j out. -/
def unsettled (B : Player Suit) (m : Nat → Machine XQ Lang.Store := fun _ => codeMachine code) (y : Runner := Lang.Proc.events) : Orc Bool := do
  let s ← (c.1.opening R W w (c.1.partySlots w, none) y).bind fun r => (B.via (sue R J ask W c w m y) r.2).map (·.2)
  let z := s.side.2.getD ([], [], s.phaseCoord); let d := c.1.d; let name := c.2.nat.take 64; let i := endAt c z.1 0; let j := endAt c z.1 1
  let r ← hearAt code W w (d, i) (name ++ [i, 0])
  let r' ← hearAt code W w (d, j) (name ++ [j, 0])
  let e ← hearAt code W w (d, i) (name ++ [i, 1] ++ charge c z.1 z.2.1)
  let made := s.told.headD 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0
  return decide (s.flag = true ∨ z.2.1 ≠ [] ∧ ((if made then 4 else 2) ≤ s.lates ∧ ¬ over ∨ ¬ w.NoGood W ∧ c.1.Agreed W w ∧
    (∀ h ∈ c.1.hs, ∀ P, w.procs[h]? = some P → P.task.inp.take 64 = name) ∧ c.2.length = 8813 ∧ cut c.2.nat 8800 12 = head W d ∧
    z.1.length = 67 ∧ (Honest W (d, i) → fpFor r.1 i j = cut z.1 3 64) ∧ (Honest W (d, j) → fpFor r'.1 j i = cut z.1 3 64) ∧
    ((∃ k, Honest W (d, k) ∧ s.Names k) ∨ (2 * (W d).f < s.good.length ∧ ∀ k ∈ s.good, (w.input W (d, k) .batch 0 name).isSome) ∧
      ((∃ k ∈ s.good, s.Late k) ∨ over ∧ if made then ¬ (s.Names i ∨ s.Names j ∨ s.Late j) else i ∈ s.good ∧ (z.1.getD 2 0 % 6 ∉ [1, 2] ∨ e.1 ≠ [])))))
def Settles (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (Docket × Octets) → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded code red (unsettled code R J ask)
end
end Threshold.Moulin.Out
