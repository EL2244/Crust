import Coordinator.FindStmt
/-! The same phase, with stores that are cloned, put back or swapped between calls together with their chains, which are ideal. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open E2E Classical
noncomputable section

/-- The requests on a link since the phase began, each with its answer, or none if it was declined. -/
abbrev Chain := List (Bytes × Option Bytes)
/-- By position: all stores so far, each with a bit (its chain was that of the coordinator when the phase began) and its chain; the chain of the coordinator. -/
abbrev Pools := Nat → List (Option Lang.Store × Bool × Chain) × Chain
variable (m : Nat → Machine XQ Lang.Store) (R : Coordinator) (W : Num → Com) (c : Docket) (w : World Lang.Store)
/-- For an honest k, hand names an order and a store. The store runs (0) or declines (1) the request with the next number and stays
beside the result; or its last answer comes (2), which the coordinator reads, in place of take or skip, only on the chain that it expects. -/
def Docket.relink (s : Stage Pools) (x : Move) (z : Runner := Lang.Proc.events) : Orc ((Option Y × Stage Pools) × Stage Pools) :=
  let go := fun a => (move R (fun y _ _ => .ret (a, y, false)) (min c.S.length 128) (fun k => Honest W (c.who k)) · · z)
  let rest := fun s : Stage Pools => ((none, s), s)
  match x with
  | .take _ | .skip _ => .ret (rest s)
  | .hand k a => if ¬ Honest W (c.who k) then go [] s x else let p := s.side k; p.1[num a.nat.tail]?.elim (.ret (rest s)) fun e =>
    let l := e.2.2; let add := fun t v b => rest { s with side := upd s.side k (p.1 ++ [(t, e.2.1, l ++ [v])], p.2), flag := s.flag || b }
    match a.nat.head?, (p.2.map (·.1) ++ s.queue k)[l.length]?, l.getLast? with
    | some 0, some u, _ => (c.serve m (fun _ => e.1) k u).map fun r => add (r.2.1 k) (u, some r.1) r.2.2
    | some 1, some u, _ => .ret (add e.1 (u, none) false)
    | some 2, _, some (u, r) => if e.2 = (true, p.2 ++ [(u, r)]) ∧ (s.queue k).head? = some u then
        go (r.getD []) { s with side := upd s.side k (p.1, l) } (if r = none then .skip k else .take k) else .ret (rest s)
    | _, _, _ => .ret (rest s)
  | _ => go [] s x
/-- As stage. All processes of a party stand beside its place, with other chains. The last store is one with the chain of the coordinator. -/
def Docket.linked (B : Player Pools) (z : Runner := Lang.Proc.events) : Orc (List Nat × Stage PartySlots) :=
  (c.opening R W w (fun k => ((c.partySlots w k, true, []) :: (w.procs.filter (·.who = c.who k)).map fun P => (some P.store, false, []), [])) z).bind fun r =>
  (B.via (c.relink m R W · · z) r.2).map fun r => (r.1, { r.2 with side := fun k => ((r.2.side k).1.find? (·.2 = (true, (r.2.side k).2))).bind (·.1) })
/-- The claims of Finishes and Finds. -/
def Copied (code : Entry → Lang.Proc) (R : Coordinator) (ask : Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Docket → (n k r g : Nat) → KemAdv)
    (red' : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (Docket × Octets) → (n k r g : Nat) → KemAdv) : Prop := let m := fun _ => codeMachine code
  (Bounded code red fun W c w B => (c.linked m R W w B).bind fun r => amiss W c w r.2) ∧
  Bounded code red' fun W c w B => (c.1.linked m R W w B).bind (lacking code ask W c w ·)
end
end Threshold.Moulin.Out
