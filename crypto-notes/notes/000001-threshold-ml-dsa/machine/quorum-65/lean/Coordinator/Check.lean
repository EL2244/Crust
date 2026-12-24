import Coordinator.End
import Coordinator.CEnd
import Coordinator.FEnd
import Coordinator.TakeEnd
import Coordinator.WEnd
import Coordinator.TEnd
import Coordinator.YEnd
import Coordinator.FCount
import Coordinator.JFour
import Coordinator.Count
import CoordinatorProg.Ship
import Coordinator.GEnd
import Coordinator.SEnd
import Coordinator.GMet
import Coordinator.Sat
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-- info: Threshold.Moulin.Out.finishes : Threshold.Moulin.Out.Finishes Threshold.JCode.entry Threshold.JCode.coordinator Threshold.Moulin.Out.reductionF -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.finishes
/-- info: 'Threshold.Moulin.Out.finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.finishes

/-- info: Threshold.Moulin.Out.judges : Threshold.Moulin.Out.Judges Threshold.JCode.entry Threshold.JCode.disputeCoord Threshold.Moulin.Out.reductionJ -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.judges
/-- info: 'Threshold.Moulin.Out.judges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.judges

/--
info: Threshold.Moulin.Out.finds :
  Threshold.Moulin.Out.Finds Threshold.JCode.entry Threshold.JCode.coordinator Threshold.JCode.claims Threshold.Moulin.Out.reductionD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.finds
/-- info: 'Threshold.Moulin.Out.finds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.finds

/-- info: Threshold.Moulin.Out.brands : Threshold.Moulin.Out.Marks Threshold.JCode.coordinator -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.brands
/-- info: 'Threshold.Moulin.Out.brands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.brands

/-- info: Threshold.Moulin.Out.takes : Threshold.Moulin.Out.Takes Threshold.JCode.entry -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.takes
/-- info: 'Threshold.Moulin.Out.takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.takes

/-- info: Threshold.Moulin.Out.tables : Threshold.Moulin.Out.Tables Threshold.JCode.entry Threshold.Moulin.Out.reductionT -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.tables
/-- info: 'Threshold.Moulin.Out.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.tables

/-- info: Threshold.Moulin.Out.wipes : Threshold.Moulin.Out.Wipes Threshold.JCode.entry -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.wipes
/-- info: 'Threshold.Moulin.Out.wipes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.wipes

/-- info: Threshold.Moulin.Out.goes_on : Threshold.Moulin.Out.GoesOn -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.goes_on
/-- info: 'Threshold.Moulin.Out.goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.goes_on

/-- info: Threshold.Moulin.Out.obeys : Threshold.Moulin.Out.Obeys -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.obeys
/-- info: 'Threshold.Moulin.Out.obeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.obeys

/-- info: Threshold.Moulin.Out.met : Threshold.Moulin.Out.Met -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.met
/-- info: 'Threshold.Moulin.Out.met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.met

/--
info: Threshold.Moulin.Out.copied :
  Threshold.Moulin.Out.Copied Threshold.JCode.entry Threshold.JCode.coordinator Threshold.JCode.claims Threshold.Moulin.Out.reductionF
    Threshold.Moulin.Out.reductionD
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.copied
/-- info: 'Threshold.Moulin.Out.copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.copied

/--
info: Threshold.Moulin.Out.settles :
  Threshold.Moulin.Out.Settles Threshold.JCode.entry Threshold.JCode.coordinator Threshold.JCode.disputeCoord Threshold.JCode.claims Threshold.Moulin.Out.reductionE
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.settles
/-- info: 'Threshold.Moulin.Out.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.settles

/-- info: Threshold.Count.counts : Threshold.Count.Counts -/
#guard_msgs (whitespace := lax) in #check Threshold.Count.counts
/-- info: 'Threshold.Count.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Count.counts

/-- info: Threshold.Count.feeds : Threshold.Count.Feeds -/
#guard_msgs (whitespace := lax) in #check Threshold.Count.feeds
/-- info: 'Threshold.Count.feeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Count.feeds

/-- info: Threshold.Count.pairs_name : Threshold.Count.PairsName -/
#guard_msgs (whitespace := lax) in #check Threshold.Count.pairs_name
/-- info: 'Threshold.Count.pairs_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Count.pairs_name

/--
info: Threshold.Count.counts_met :
  have l :=
    [Threshold.Count.Event.run true [0] [] 0, Threshold.Count.Event.run true [] [1] 0, Threshold.Count.Event.run false [] [] 0,
      Threshold.Count.Event.back 1, Threshold.Count.Event.run true [] [1] 0];
  Threshold.Count.Ledger.plays 5 1 2 [0] [0, 1] { } l = true ∧
    (List.foldl (Threshold.Count.Ledger.step 5 1 2) { } l).fails = 2 + (List.foldl (Threshold.Count.Ledger.step 5 1 2) { } l).backs ∧
      (List.foldl (Threshold.Count.Ledger.step 5 1 2) { } l).backs = 1
-/
#guard_msgs (whitespace := lax) in #check Threshold.Count.counts_met
/-- info: 'Threshold.Count.counts_met' does not depend on any axioms -/
#guard_msgs in #print axioms Threshold.Count.counts_met

/--
info: Threshold.Count.feeds_met :
  have p :=
    { called := [0, 1, 2, 3], named := [], late := [], Z := [0, 1, 2, 3], lost := [], done := false,
      claims := [(0, 3, 0)], can := fun x => true, asked := fun x => true, made := fun x => true,
      heard := fun x => true, names := fun x => [], leftOut := fun x => [3] };
  (p.Known 1 [3] [3] fun x => [0, 1, 2, 3] ⊆ x) ∧
    (p.Strict 1 [3] (fun x => [0, 1, 2, 3] ⊆ x) fun x => false) ∧ p.blamed ++ p.leftOutList 1 (fun x => false) [] = [3]
-/
#guard_msgs (whitespace := lax) in #check Threshold.Count.feeds_met
/-- info: 'Threshold.Count.feeds_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Count.feeds_met

/-- info: Threshold.RPf.serves : ∃ Rep, Threshold.Moulin.Out.Serves Threshold.JCode.coordinator Threshold.JCode.claims Rep -/
#guard_msgs (whitespace := lax) in #check Threshold.RPf.serves
/-- info: 'Threshold.RPf.serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.RPf.serves

/-- info: Threshold.Moulin.Out.sits : ∃ Rep, Threshold.Moulin.Out.Sits Threshold.JCode.disputeCoord Rep -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.sits
/-- info: 'Threshold.Moulin.Out.sits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.sits

/--
info: Threshold.Moulin.Out.four {A : E2E.Mat} {k : E2E.Key} {x : Nat → Int} {w u v : Nat → Fields.Fq} {y : E2E.Y} {κ : Nat} {c : Sig.NP Int}
  (hk : k.t = E2E.tOf A x) :
  have z := fun n => u n + Sig.NP.coeff (Sig.Assemble.toq c * E2E.polysQ x (n / 256)) (n % 256) + v n + ↑(E2E.offs y n);
  have zz := Sig.Assemble.zOf (E2E.polyQ z 0) (fun x => 0) κ;
  Sig.Assemble.ShortZ zz →
    Sig.Encode.weight
          (Sig.Assemble.hOf A (Threshold.Moulin.Hon.high1 k) (Sig.Assemble.toq c) zz
            (Sig.Assemble.w1Of A (E2E.wShift A w y) κ)) ≤
        55 →
      (∀ (i : Nat),
          i < 6 →
            ∀ (j : Nat),
              j < 256 →
                (Sig.cmod
                      (Sig.Assemble.coef
                        (Sig.Assemble.toq c * Threshold.Moulin.Hon.low0 k i -
                          (E2E.polyQ w 0 i - Sig.Assemble.matVec A (E2E.polyQ (fun n => u n + v n) 0) i +
                            Sig.Assemble.toq c * E2E.polysQ x (5 + i)))
                        j)
                      8380417).natAbs ≤
                  261120) →
        Threshold.Moulin.Terms.Tests A k (E2E.wShift A w y) κ c z
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.four
/-- info: 'Threshold.Moulin.Out.four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.four

/-- info: Threshold.Moulin.Out.holds : Threshold.Moulin.Out.Holds -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.holds
/-- info: 'Threshold.Moulin.Out.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.holds

/--
info: Threshold.CoordinatorProg.linked (O : Threshold.Lang.Oracle) (e : Threshold.JCode.PhaseEntry) (ins : List Threshold.Bytes) :
  Threshold.Lang.trace O (Threshold.JCode.phaseEntry e).link ins =
    Threshold.Lang.expand (Threshold.Lang.trace Threshold.keccakOracle (Threshold.JCode.phaseEntry e) ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.linked
/-- info: 'Threshold.CoordinatorProg.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.linked

/-- info: Threshold.CoordinatorProg.apart (e : Threshold.JCode.PhaseEntry) : Threshold.KemApart.apart (Threshold.JCode.phaseEntry e).body = true -/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.apart
/-- info: 'Threshold.CoordinatorProg.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.apart

/--
info: Threshold.CoordinatorProg.shipped :
  Threshold.JCode.shippedR =
      List.map (fun x => x.link)
        [Threshold.JCode.coordinator.open, Threshold.JCode.coordinator.take, Threshold.JCode.coordinator.next, Threshold.JCode.coordinator.call, Threshold.JCode.claims,
          Threshold.JCode.disputeCoord.open, Threshold.JCode.disputeCoord.take, Threshold.JCode.disputeCoord.next, Threshold.JCode.disputeCoord.call] ∧
    [Threshold.JCode.coordinator.open, Threshold.JCode.coordinator.take, Threshold.JCode.coordinator.next, Threshold.JCode.coordinator.call, Threshold.JCode.claims,
        Threshold.JCode.disputeCoord.open, Threshold.JCode.disputeCoord.take, Threshold.JCode.disputeCoord.next, Threshold.JCode.disputeCoord.call] =
      List.map Threshold.JCode.phaseEntry
        [Threshold.JCode.PhaseEntry.r_open, Threshold.JCode.PhaseEntry.r_take, Threshold.JCode.PhaseEntry.r_next, Threshold.JCode.PhaseEntry.r_call,
          Threshold.JCode.PhaseEntry.r_claim, Threshold.JCode.PhaseEntry.h_open, Threshold.JCode.PhaseEntry.h_take, Threshold.JCode.PhaseEntry.h_next,
          Threshold.JCode.PhaseEntry.h_call]
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.shipped
/-- info: 'Threshold.CoordinatorProg.shipped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.shipped

/-- info: Threshold.CoordinatorProg.printable : Except.isOk (Threshold.Lang.Program.check Threshold.JCode.shippedR) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.printable
/-- info: 'Threshold.CoordinatorProg.printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.printable

/--
info: Threshold.CoordinatorProg.widths (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedR) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b) :
  Threshold.Lang.trace O p.tight ins = Threshold.Lang.trace O p ins ∧
    ∀ (e : Threshold.Ev Threshold.Lang.Store), e ∈ Threshold.Lang.trace O p ins → e.Words
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.widths
/-- info: 'Threshold.CoordinatorProg.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.widths

/--
info: Threshold.CoordinatorProg.references (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedR)
  (ins : List Threshold.Bytes) : Threshold.Lang.heapTrace O p ins = Threshold.Lang.trace O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.references
/-- info: 'Threshold.CoordinatorProg.references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.references

/--
info: Threshold.CoordinatorProg.printed (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedR) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins) : Threshold.Lang.C.events O p ins = Threshold.Lang.marks O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.printed
/-- info: 'Threshold.CoordinatorProg.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.printed

/--
info: Threshold.CoordinatorProg.names_match (P : Threshold.Lang.Program) (h : Threshold.Lang.Program.check Threshold.JCode.shippedR = Except.ok P) :
  Threshold.Lang.C.Names P
-/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.names_match
/-- info: 'Threshold.CoordinatorProg.names_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.names_match

/-- info: Threshold.CoordinatorProg.closes (e : Threshold.JCode.PhaseEntry) : Threshold.JPf.closes 200 true (Threshold.JPf.flat (Threshold.JCode.phaseEntry e).body) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.CoordinatorProg.closes
/-- info: 'Threshold.CoordinatorProg.closes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.CoordinatorProg.closes
