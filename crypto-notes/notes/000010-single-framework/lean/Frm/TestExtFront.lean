import Frm.TestProg
import Frm.ConNetDef
/-! Tests of the simulator of the rounds over the machine for commit and reveal. -/
namespace Frm.Test.Front
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con Frm.Sig
open Frm.Lss (msum)

/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
def P : Pol Nat := ⟨(· == 9), fun W => 9 ∈ W⟩
def Z : Shr Nat Int := ⟨(↑·), fun _ i => i + 1⟩
abbrev Line := (SH Nat Int Int ⊕ WA Nat Int Int Int Int Int) × Option (SB (Pub Nat Int) Int ⊕ WC Nat Int Int Int Int)
abbrev does (i : Nat) (x : NA Nat Int Int) (o : NC Int Int := .no) : Line := adv (.inl (i, x)) (.inl o)
abbrev deals (d : NmA Nat (Nat → Int)) : Line := adv (.inr (.inl d)) (.inr (.inl none))
abbrev likes (i : Nat) : Line := hon (.approve (i, 8, none)) .unit
abbrev s : Sess Nat Int := (0, [3, 4, 9], 8)
abbrev commits (i : Nat) (v : Int) (h : Nat) : Line := adv (.inr (.inr (.inl ((i, s), v)))) (.inr (.inr (.inl h)))
/-- Values for the parties 3, 4 and 9. -/
def tri {α : Type} (a b c : α) (j : Nat) : α := if j = 3 then a else if j = 4 then b else c
def start : List Line := [deals (.name fun _ => 1), deals (.give 3), deals (.give 4), likes 3, likes 4, does 3 (.begin s) (.handle 0),
  does 4 (.begin s) (.handle 1), commits 9 7 2]
def Answers (early : Bool) (l : List Line) : Prop := Says ((simRounds S early P Z.μ (· + 1) 0).on (crV S P Z (· + 1) [7])) l
local macro "runs" : tactic => `(tactic| steps [Answers, start, List.cons_append, List.nil_append, oracle, lazy, look, simRounds, simAct, Simu.on, Front.to,
  Front.begin, Front.list, Front.show, Front.Labels, Front.Values, Front.Echoed, Front.Genuine, Rnd.own, sub, setup, crV, cr, crP, keyR, RA.under, RSt.to,
  coins, total, Con.hon, bad, Stage.list, Stage.open, prodF, setAt, msum, Mod.smul, tri, S, Z, P, Approved, E_one])

/-- A session begins once, for an honest member of an allowed set that has the key and approved. -/
theorem front_begins : Answers false
    [deals .pub, deals (.give 3), likes 3, likes 5, likes 9, deals (.name fun _ => 1), does 3 (.begin s), deals (.give 3), deals (.give 4), deals (.give 5),
     deals (.give 9), does 9 (.begin s), does 5 (.begin s), does 4 (.begin s), does 3 (.begin (0, [3, 4], 8)), does 3 (.begin s) (.handle 0),
     does 3 (.begin s), adv (.inr (.inr (.inr (.inr 1)))) (.inr (.inr (.inr (.inr 7))))] := by runs

/-- A list needs the right labels and the own commitment, and in four rounds the opening waits for the echo. -/
theorem front_lists : Answers false (start ++
    [commits 3 1 3, does 3 (.list s (tri 3 1 2)), does 3 (.list s (tri 0 1 1)), does 3 (.list s (tri 0 1 2)) .tag, does 3 (.opn s),
     adv (.inr (.inr (.inr (.inl ())))) (.inr (.inr (.inr (.inl [(3, s, [0, 1, 2])])))), does 4 (.list s (tri 0 1 2)) .tag, does 3 (.opn s) (.img 6),
     does 3 (.resp s (tri 6 6 8))]) := by runs

/-- In three rounds the opening comes at once. -/
theorem front_three : Answers true (start ++
    [does 3 (.list s (tri 0 1 2)) .tag, does 3 (.opn s) (.img 6), does 4 (.list s (tri 0 1 2)) .tag, does 4 (.opn s) (.img 6),
     does 4 (.resp s (tri 6 6 8)) (.val (3 + 7 * 5 * 21))]) := by runs

/-- The response comes once, on the committed values. -/
theorem front_values :
    let t : Sess Nat Int := (0, [3, 9], 8)
    Answers false [deals (.name fun _ => 1), deals (.give 3), likes 3, does 3 (.begin t) (.handle 0),
      adv (.inr (.inr (.inl ((9, t), 7)))) (.inr (.inr (.inl 1))), does 3 (.list t (tri 0 0 1)) .tag, does 3 (.opn t) (.img 6), does 3 (.resp t (tri 6 0 9)),
      does 3 (.resp t (tri 6 0 8)) (.val (3 + 7 * 4 * 16)), does 3 (.resp t (tri 6 0 8))] := by runs

/-- Under a list with a commitment of the adversary in the name of party 4 a party opens, and no response follows. -/
theorem front_forged : Answers true
    [deals (.name fun _ => 1), deals (.give 3), likes 3, does 3 (.begin s) (.handle 0), commits 4 5 1, commits 9 7 2, does 3 (.list s (tri 0 1 2)) .tag,
     does 3 (.opn s) (.img 6), does 3 (.resp s (tri 6 6 8))] := by runs

/-- The public data hold the images of all shares, which the simulator computes from the name and the key. -/
theorem front_keys (G : List Int → Rat) : ((script [.inr (.inr (.inl (.name (↑·)))), .inr (.inr (.inl .pub))]).out
      ((simRounds S true P Z.μ (· + 1) 0).on (crV S P Z (· + 1) [7])).sys).E
      (fun l => G (l.flatMap fun a => match a with | .inr (.inr (.inl (some p))) => [p.1, p.2 3] | _ => [])) = G [10, 2 * (3 + 3 * 5)] := by
  unfolds [simRounds, crV, cr, crP, keyR, RA.under, oracle, Mod.smul, S, Z]

end Frm.Test.Front
