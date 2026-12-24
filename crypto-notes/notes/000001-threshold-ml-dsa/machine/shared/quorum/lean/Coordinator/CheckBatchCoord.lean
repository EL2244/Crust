import Coordinator.LEnd
import CoordinatorProg.BatchCoordShip
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/--
info: Threshold.Moulin.Out.agrees :
  Threshold.Moulin.Out.Agrees Threshold.JCode.entry Threshold.JCode.batchCoord
    (Threshold.Moulin.Out.reductionB (Threshold.Moulin.Out.Raw × Threshold.Moulin.Out.Docket))
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.agrees
/-- info: 'Threshold.Moulin.Out.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.agrees

/-- info: Threshold.Moulin.Out.lines : Threshold.Moulin.Out.Lines Threshold.JCode.entry Threshold.JCode.batchCoord (Threshold.Moulin.Out.reductionB (List Nat)) -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.lines
/-- info: 'Threshold.Moulin.Out.lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.lines

/--
info: Threshold.Moulin.Out.lists :
  Threshold.Moulin.Out.Lists Threshold.JCode.entry Threshold.JCode.batchCoord (Threshold.Moulin.Out.reductionB Threshold.Moulin.Out.Roll)
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.lists
/-- info: 'Threshold.Moulin.Out.lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.lists

/--
info: Threshold.Moulin.Out.batchCoords :
  ∃ Rep Run,
    Threshold.Moulin.Out.L.BatchCoords Threshold.JCode.batchCoord Rep Run ∧
      ∀ (o : Threshold.Moulin.Spec.Ops) (x : Option (Threshold.Moulin.Out.L.Lot × Threshold.Moulin.Out.L.Ledger)) (p : Threshold.Bytes),
        Rep o x p → List.headD p 0 = x.elim 0 fun x => x.snd.round
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Out.batchCoords
/-- info: 'Threshold.Moulin.Out.batchCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Out.batchCoords

/--
info: Threshold.BatchCoordProg.linked (O : Threshold.Lang.Oracle) (e : Threshold.JCode.BatchEntry) (ins : List Threshold.Bytes) :
  Threshold.Lang.trace O (Threshold.JCode.batchEntry e).link ins =
    Threshold.Lang.expand (Threshold.Lang.trace Threshold.keccakOracle (Threshold.JCode.batchEntry e) ins)
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.linked
/-- info: 'Threshold.BatchCoordProg.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.linked

/-- info: Threshold.BatchCoordProg.apart (e : Threshold.JCode.BatchEntry) : Threshold.KemApart.apart (Threshold.JCode.batchEntry e).body = true -/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.apart
/-- info: 'Threshold.BatchCoordProg.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.apart

/--
info: Threshold.BatchCoordProg.shipped :
  Threshold.JCode.shippedL =
      List.map (fun x => x.link)
        [Threshold.JCode.batchCoord.open, Threshold.JCode.batchCoord.note, Threshold.JCode.batchCoord.sheet, Threshold.JCode.batchCoord.form,
          Threshold.JCode.batchCoord.load, Threshold.JCode.batchCoord.list, Threshold.JCode.batchCoord.tell, Threshold.JCode.batchCoord.step,
          Threshold.JCode.batchCoord.same] ∧
    [Threshold.JCode.batchCoord.open, Threshold.JCode.batchCoord.note, Threshold.JCode.batchCoord.sheet, Threshold.JCode.batchCoord.form, Threshold.JCode.batchCoord.load,
        Threshold.JCode.batchCoord.list, Threshold.JCode.batchCoord.tell, Threshold.JCode.batchCoord.step, Threshold.JCode.batchCoord.same] =
      List.map Threshold.JCode.batchEntry
        [Threshold.JCode.BatchEntry.l_open, Threshold.JCode.BatchEntry.l_note, Threshold.JCode.BatchEntry.l_sheet, Threshold.JCode.BatchEntry.l_form,
          Threshold.JCode.BatchEntry.l_load, Threshold.JCode.BatchEntry.l_list, Threshold.JCode.BatchEntry.l_tell, Threshold.JCode.BatchEntry.l_step,
          Threshold.JCode.BatchEntry.l_same]
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.shipped
/-- info: 'Threshold.BatchCoordProg.shipped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.shipped

/-- info: Threshold.BatchCoordProg.printable : Except.isOk (Threshold.Lang.Program.check Threshold.JCode.shippedL) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.printable
/-- info: 'Threshold.BatchCoordProg.printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.printable

/--
info: Threshold.BatchCoordProg.widths (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedL) (ins : List Threshold.Bytes)
  (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b) :
  Threshold.Lang.trace O p.tight ins = Threshold.Lang.trace O p ins ∧
    ∀ (e : Threshold.Ev Threshold.Lang.Store), e ∈ Threshold.Lang.trace O p ins → e.Words
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.widths
/-- info: 'Threshold.BatchCoordProg.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.widths

/--
info: Threshold.BatchCoordProg.references (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedL)
  (ins : List Threshold.Bytes) : Threshold.Lang.heapTrace O p ins = Threshold.Lang.trace O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.references
/-- info: 'Threshold.BatchCoordProg.references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.references

/--
info: Threshold.BatchCoordProg.printed (O : Threshold.Lang.Oracle) (p : Threshold.Lang.Proc) (hp : p ∈ Threshold.JCode.shippedL)
  (ins : List Threshold.Bytes) (hi : ∀ (b : Threshold.Bytes), b ∈ ins → List.length b < 2 ^ 64 ∧ Threshold.Lang.AllBelow 256 b)
  (hn : ¬Threshold.Ev.fault ∈ Threshold.Lang.trace O p ins) : Threshold.Lang.C.events O p ins = Threshold.Lang.marks O p ins
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.printed
/-- info: 'Threshold.BatchCoordProg.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.printed

/--
info: Threshold.BatchCoordProg.names_match (P : Threshold.Lang.Program) (h : Threshold.Lang.Program.check Threshold.JCode.shippedL = Except.ok P) :
  Threshold.Lang.C.Names P
-/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.names_match
/-- info: 'Threshold.BatchCoordProg.names_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.names_match

/-- info: Threshold.BatchCoordProg.closes (e : Threshold.JCode.BatchEntry) : Threshold.JPf.closes 200 true (Threshold.JPf.flat (Threshold.JCode.batchEntry e).body) = true -/
#guard_msgs (whitespace := lax) in #check Threshold.BatchCoordProg.closes
/-- info: 'Threshold.BatchCoordProg.closes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.BatchCoordProg.closes
