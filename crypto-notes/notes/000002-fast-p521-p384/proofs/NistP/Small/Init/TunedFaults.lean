import NistP.Small.Clang.ReadFaults
import NistP.Small.Init.AnyFaults
import NistP.Small.Clang.Ifma384Any
import NistP.Small.Whole.Ifma384
/-! # Controls: faults that show only under TUNED or with another word CHOICE -/
namespace NistP.Small.Init.AnyFaults
open NistP.Edge NistP.Small.Text NistP.Small.Clang

def chosen (mask value : ℕ) (a b : String) : Bool :=
  let (D, head) := (Text.Ifma384.dump 3, Ifma384.Tuned.head value)
  Plot.initPaths.any (·.all fun π => (runWay (Ifma384.Any.maker 1 mask value (edit x86 a b) head) rules ((paceJobs 0).map (·.sum) ++ Prep.outsides (both D) 500 0) (entry D head.length) π).any
    fun w => w.outs.getD 171 (.c 0) == .c (.ofNat 64 (head.getD 169 0)))
/-- init writes the word CHOICE of the case; with two sets exchanged, or with a further bit in the choice, it does not. -/
#control init_choice : [chosen 91233 65537 "i32 4, i32 10" "i32 4, i32 10", chosen 91233 65537 "i32 4, i32 10" "i32 10, i32 4",
  chosen 91233 65537 "%and34 = and i32 %cpu, 8192" "%and34 = and i32 %cpu, 1056768"] = [true, false, false]

def writes (i : ℕ) (a b : String) := Prep.Mulx384.check 2 (Mulx384.anyWriter 3 i 35 2 false (edit x86 a b)) [] i
/-- the writers pass for any TUNED and CHOICE; they do not if they choose the field by TUNED or test CHOICE. -/
#control writer_choice : [writes 0 "%and6 = and i32 %cpu, 1\n" "%and6 = and i32 %cpu, 1\n", writes 3 "%and6 = and i32 %cpu, 1\n" "%and6 = and i32 %cpu, 65537\n",
  writes 0 "entry:\n  %call = call ptr @usable(ptr noundef %storage)\n  %stamp" "entry:\n  %call = call ptr @usable_by(ptr noundef %storage)\n  %stamp"] = [true, false, false]

def wrong (a : ℕ) (e : String × String) : Bool :=
  runWays (Clang.Ifma384.choiceRefuser (a, a, 83041, 65601, false) (edit x86 e.1 e.2)) rules [] refuseSum [[[true]]] (fun _ => ()) (differs 1 ((Ifma384.Tuned.head 65601).getD 169 0) [.c 0, .c 1])
/-- a comparison of CHOICE that leaves out one bit is refused. -/
#control choice_bit : let e := without "%cmp" "eq" "%0" "%call2"; [0, 3].all fun a => wrong a (e.1, e.1) && !wrong a e
/-- the changed texts above differ from the text, and are read. -/
#control tuned_read : [("i32 4, i32 10", "i32 10, i32 4"), ("%and34 = and i32 %cpu, 8192", "%and34 = and i32 %cpu, 1056768"), ("%and6 = and i32 %cpu, 1\n", "%and6 = and i32 %cpu, 65537\n"),
  ("entry:\n  %call = call ptr @usable(ptr noundef %storage)\n  %stamp", "entry:\n  %call = call ptr @usable_by(ptr noundef %storage)\n  %stamp"), without "%cmp" "eq" "%0" "%call2"].all fun e =>
    edit x86 e.1 e.2 != x86 && stillRead x86 (edit x86 e.1 e.2) && 9 ≤ (Mulx384.anyWriter 3 0 35 2 false (edit x86 e.1 e.2)).funcs.length

end NistP.Small.Init.AnyFaults
