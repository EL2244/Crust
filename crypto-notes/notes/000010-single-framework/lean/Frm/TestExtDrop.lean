import Frm.TestProg
import Frm.ConDrawn
/-! Tests of the ideal machine of a local program when honest parties are handed to the simulator, and when the known part is drawn. -/
namespace Frm.Test.Drop
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con
open Frm.Lss (tags checkEach)

/-- The first reply after the start needs an echo, and a message is the sum of key, share, input and replies. -/
def L : LPrg Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat := ⟨.pure 6, (· + 1), (· == 1), fun p _ _ m _ s rs => .ask m fun h => .ret (some (p + s + h + rs.sum))⟩
/-- The secret is 5, and only the share of party 3 depends on it. -/
def Y : Split Nat Nat Nat Nat Nat := ⟨.pure 5, fun a x => 100 * x + a, fun a x i => 10 * a * i + if i = 3 then x else 0⟩
def Z (i : Nat) : Bool := i == 4 || i == 9

/-- An echo lacks a tag if it is due and an honest member among the dropped parties has not sent the context. -/
theorem lacks_sides :
    let t (W rs : List Nat) (l : List Nat) : DSt Nat Nat Nat Nat Nat :=
      { log := l.map (·, W, 8, rs), run := fun i a => if i = 3 ∧ a = 0 then some (W, 8, rs) else none }
    Lacks L pol Z (t [3, 4, 9] [1] [3]) 3 (.reply 0 2) ∧ ¬ Lacks L pol Z (t [3, 4, 9] [1] [4]) 3 (.reply 0 2) ∧
      ¬ Lacks L pol Z (t [3, 9] [1] []) 3 (.reply 0 2) ∧ ¬ Lacks L pol Z (t [3, 4, 9] [1, 2] [3]) 3 (.reply 0 2) ∧
      ¬ Lacks L pol Z (t [3, 4, 9] [1] [3]) 3 (.reply 1 2) ∧ ¬ Lacks L pol Z (t [3, 4, 9] [1] [3]) 3 (.begin 0 [3, 4, 9] 8 1) ∧
      [3, 4, 9].map (more pol (· == 4)).cor = [false, true, true] := by
  simp [Lacks, L, pol, Z, more]

abbrev Line := (SH Nat Nat Nat ⊕ MQ Nat Nat Nat Nat Nat) × Option (SB Nat Nat ⊕ MC Nat Nat Nat Nat Nat Nat Nat)
abbrev does (i : Nat) (x : LAct Nat Nat Nat) (o : LA Nat Nat) : Line := adv (.inl (.act i x)) (.inl (.out o))
abbrev tells (q : CA Nat Nat Nat Nat) : Line := adv (.inl q) (.inl (.pub none))
abbrev likes (i m : Nat) : Line := hon (.approve (i, m, none)) .unit
def keys : List Line :=
  [does 4 (.draw 0) .no, tells (.give 4), tells (.name 1), tells (.name 2), does 4 (.draw 0) .no, tells (.give 9), does 9 (.draw 0) .no,
   tells (.give 4), adv (.inl .pub) (.inl (.pub (some 501))), likes 4 8, does 4 (.draw 0) (.img 7),
   does 4 (.begin 0 [3, 4, 9] 8 1) (.msg (some 549)), adv (.inr (.inr 1)) (.inr (.inr 7))]
def echoes (i j : Nat) (v : Nat → Nat) : List Line :=
  [tells (.name 1), tells (.give 3), tells (.give 4), likes 3 8, likes 4 8, does i (.draw 0) (.img 7), does j (.draw 0) (.img 7),
   does i (.begin 0 [3, 4, 9] 8 1) (.msg (some (v i + 1))), does i (.reply 0 2) .no, does j (.begin 0 [3, 4, 9] 8 1) (.msg (some (v j + 1))),
   does i (.reply 0 2) (.msg (some (v i + 3))), does i (.reply 0 3) (.msg (some (v i + 6))),
   adv (.inr (.inl ())) (.inr (.inl [(i, [3, 4, 9], 8, [1, 2, 3]), (i, [3, 4, 9], 8, [1, 2]), (j, [3, 4, 9], 8, [1]), (i, [3, 4, 9], 8, [1])]))]
def Alike (l : List Line) : Prop :=
  Says (execC L pol Y [7]) l ∧ Says ((simD L pol Z (10 * · * ·)).on (execC L (more pol Z) Y [7])) l
local macro "both" : tactic => `(tactic| (constructor <;> steps [keys, echoes, simD, own, Con.note, after, Lacks, more, Z, Simu.on, execC, machine, act,
  send, tags, checkEach, oracle, lazy, look, E_one, L, Y, pol, Approved, HP.prog]))

/-- Party 4, counted as corrupt in the machine and run by the simulator, acts when it is named after the first name, with the share
that this name gives. -/
theorem drop_keys : Alike keys := by both
/-- Party 3 waits for the tag of the dropped party 4. -/
theorem drop_waits : Alike (echoes 3 4 fun i => if i = 3 then 543 else 548) := by both
/-- The dropped party 4 waits for the tag of party 3. -/
theorem drop_waits' : Alike (echoes 4 3 fun i => if i = 3 then 543 else 548) := by both

/-- In front of the machine names are refused, and each request draws a known part, of which the machine keeps the first. -/
theorem front_run (G) : ((script [.inr (.inl (.inl (.name 3))), .inr (.inl (.inl .pub)), .inr (.inr ()), .inr (.inr ()), .inr (.inl (.inl .pub))]).out
      ((front (unif [1, 2])).on (execC L pol Y [7])).sys).E G =
    (unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [.inr (.inl (.inl (.pub none))), .inr (.inl (.inl (.pub none))), .inr (.inr a),
      .inr (.inr b), .inr (.inl (.inl (.pub (some (500 + a)))))] := by
  unfolds [front, execC, machine, tags, oracle, Y]

/-- The simulator for dropped parties refuses names too, and runs party 4 with the known part that the front shows. -/
theorem front_drop : Says ((simF L pol Z (10 * · * ·)).on ((front (.pure 2)).on (execC L (more pol Z) Y [7])))
    [adv (.inl (.inl (.name 3))) (.inl (.inl (.pub none))), adv (.inr ()) (.inr 2), adv (.inl (.inl (.give 4))) (.inl (.inl (.pub none))),
     hon (.approve (4, 8, none)) .unit, adv (.inl (.inl (.act 4 (.draw 0)))) (.inl (.inl (.out (.img 7)))),
     adv (.inl (.inl (.act 4 (.begin 0 [3, 4, 9] 8 1)))) (.inl (.inl (.out (.msg (some 590)))))] := by
  steps [simD, simF, front, Simu.on, own, more, Z, execC, machine, act, send, tags, oracle, lazy, look, E_one, L, Y, pol, Approved, HP.prog]

/-- The simulator that takes the known part from the front starts once and shows the share of a corrupt party from it. -/
theorem drawn_sim : Says ((simE pol.cor (10 * · * ·)).on ((front (.pure 2)).on (execC L pol Y [7])))
    [adv (.inr (.inl (.show 9))) (.inr (.inl none)), adv (.inr (.inl .start)) (.inr (.inl none)), adv (.inr (.inl .start)) (.inr (.inl none)),
     adv (.inr (.inl (.show 9))) (.inr (.inl (some (.inr 180)))), adv (.inr (.inl .pub)) (.inr (.inl (some (.inl 502))))] := by
  steps [simE, simC, front, Simu.on, execC, machine, tags, oracle, Y, pol]

end Frm.Test.Drop
