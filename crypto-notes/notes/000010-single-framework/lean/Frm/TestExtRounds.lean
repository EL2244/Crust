import Frm.TestProg
import Frm.ConNetDef
/-! Tests of ideal commitments, of the signers in three and four rounds, and of the dealer that takes the known part from the adversary. -/
namespace Frm.Test.Rounds
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con Frm.Sig
open Frm.Lss (msum tags checkEach)

/-- Honest commitments are closed until they are opened, and those of the adversary hold the image of the value and are open at once. -/
theorem coms_run : Says (coms Nat (V := Nat) (· + 1))
    [hon (.commit 5 20) (.inl 0), adv (6, 30) 1, hon (.commit 7 40) (.inl 2), hon (.labels [(0, 5), (1, 6), (2, 7)]) (.inr true),
     hon (.labels [(0, 5), (1, 5)]) (.inr false), hon (.labels [(3, 5)]) (.inr false), hon (.values [(1, 31)]) (.inr true),
     hon (.values [(1, 30)]) (.inr false), hon (.values [(0, 20), (1, 31)]) (.inr false), hon (.opn 0) (.inr true),
     hon (.values [(0, 20), (1, 31)]) (.inr true), hon (.values [(2, 40)]) (.inr false)] := by
  steps [coms]

/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
/-- In the place of H, the identity, so that an answer shows the input of H. -/
def same : Res Int Int Int Int := ⟨Unit, .pure (), fun _ x => .pure (x, ()), fun _ x => .pure (x, ())⟩
/-- The signers with the weights i + 1 and the shares i + 20. -/
noncomputable def net (early : Bool) := (signers S early (fun _ (i : Nat) => i + 1) pol).on
  ((dealer (withImages S (.pure (10, fun i : Nat => i + 20))) pol.cor).par
    ((coms (CLab Nat Int) (V := Int) (· + 1)).par ((tags pol.cor (Echo Nat Int)).par same)))
abbrev Line := (SH Nat Int Int ⊕ (Nat × NA Nat Int Int) ⊕ DA Nat ⊕ (CLab Nat Int × Int) ⊕ Unit ⊕ Int) ×
  Option (SB (Pub Nat Int) Int ⊕ NC Int Int ⊕ Option (PK Nat Int ⊕ Int) ⊕ Nat ⊕ List (Nat × Echo Nat Int) ⊕ Int)
abbrev does (i : Nat) (x : NA Nat Int Int) (o : NC Int Int := .no) : Line := adv (.inl (i, x)) (.inl o)
abbrev deals (d : DA Nat) : Line := adv (.inr (.inl d)) (.inr (.inl none))
abbrev likes (i : Nat) : Line := hon (.approve (i, 8, none)) .unit
abbrev s : Sess Nat Int := (0, [3, 4, 9], 8)
abbrev commits (i : Nat) (v : Int) (h : Nat) : Line := adv (.inr (.inr (.inl ((i, s), v)))) (.inr (.inr (.inl h)))
/-- Values for the parties 3, 4 and 9. -/
def tri {α : Type} (a b c : α) (j : Nat) : α := if j = 3 then a else if j = 4 then b else c
def start : List Line := [deals .start, deals (.give 3), deals (.give 4), likes 3, likes 4, does 3 (.begin s) (.handle 0), does 4 (.begin s) (.handle 1),
  commits 9 7 2, commits 9 8 3, commits 3 1 4]
local macro "runs" : tactic => `(tactic| steps [net, start, List.cons_append, List.nil_append, signers, signer, test, echo, dealer, withImages, coms,
  tags, checkEach, msum, Mod.smul, tri, S, same, pol, Approved, E_one])

/-- A signer commits once, if it is honest, has the key, is in the allowed set and approved the message. -/
theorem signers_begin : Says (net false)
    [likes 3, likes 5, likes 9, does 3 (.begin s), deals .start, hon (.key 3) (.key none), deals (.give 3), deals (.give 4), deals (.give 5),
     deals (.give 9), hon (.key 3) (.key (some (.key 10))), adv (.inr (.inl .pub)) (.inr (.inl (some (.inl (10, fun i : Nat => 2 * (i + 20)))))),
     hon (.hash 2) (.y 2), does 9 (.begin s), does 5 (.begin s), does 4 (.begin s), does 3 (.begin (0, [3, 4], 8)), does 3 (.begin (0, [3, 4, 9], 6)),
     does 3 (.list s (tri 0 1 2)), does 3 (.begin s) (.handle 0), does 3 (.begin s), does 3 (.begin (1, [3, 4, 9], 8)) (.handle 1)] := by runs

/-- In four rounds a list needs the right labels and the own commitment, the opening waits for the echo, and the response k + c λ x needs
the committed values. -/
theorem four_rounds : Says (net false) (start ++
    [does 3 (.list s (tri 4 1 2)), does 3 (.list s (tri 0 1 1)), does 3 (.opn s), does 3 (.list s (tri 0 1 2)) .tag, does 3 (.list s (tri 0 1 2)),
     does 3 (.opn s), does 4 (.list s (tri 0 1 2)) .tag, does 3 (.resp s (tri 6 6 8)), does 3 (.opn s) (.img 6), does 3 (.opn s),
     does 3 (.resp s (tri 6 6 8)), does 4 (.opn s) (.img 6), does 3 (.resp s (tri 6 6 9)), does 3 (.resp s (tri 6 6 8)) (.val (3 + 8210 * 4 * 23)),
     does 3 (.resp s (tri 6 6 8)), does 4 (.resp s (tri 6 6 8)) (.val (3 + 8210 * 5 * 24)),
     adv (.inr (.inr (.inr (.inl ())))) (.inr (.inr (.inr (.inl [(4, s, [0, 1, 2]), (3, s, [0, 1, 2])]))))]) := by runs

/-- In three rounds the opening comes at once, and the response needs the echo on the same list. -/
theorem three_rounds : Says (net true) (start ++
      [does 3 (.list s (tri 0 1 2)) .tag, does 3 (.opn s) (.img 6), does 4 (.list s (tri 0 1 3)) .tag, does 4 (.opn s) (.img 6),
       does 3 (.resp s (tri 6 6 8)), does 4 (.resp s (tri 6 6 9))]) ∧
    Says (net true) (start ++
      [does 3 (.list s (tri 0 1 3)) .tag, does 3 (.opn s) (.img 6), does 4 (.list s (tri 0 1 3)) .tag, does 4 (.opn s) (.img 6),
       does 3 (.resp s (tri 6 6 9)) (.val (3 + 8220 * 4 * 23))]) := by
  constructor <;> runs

/-- The first name fixes key and shares for the parties named after it. The simulator draws the name and shows corrupt shares only. -/
theorem named_run :
    let Y : Split Nat Nat Nat Nat Nat := ⟨.pure 5, fun a x => 10 * x + a, fun a x i => a * i + x⟩
    Says (named Y) [adv .pub none, adv (.give 3) none, adv (.name 1) none, hon 3 none, adv (.name 2) none, adv .pub (some 51), adv (.give 3) none,
      adv (.give 4) none, hon 3 (some (51, 8)), hon 5 none] ∧
    Says ((simDeal pol.cor (.pure 2) (· * ·)).on (named Y)) [adv (.show 9) none, adv .start none, adv .pub (some (.inl 52)), adv (.give 3) none,
      hon 3 (some (52, 11)), adv (.show 9) (some (.inr 18)), adv (.show 3) none] := by
  constructor <;> steps [named, simDeal, Simu.on, pol]

/-- A list is written entry by entry: k zeros, a one, and the entry in k bits, from the low end. -/
theorem code_values : [[], [0], [1], [2], [0, 0], [1, 2], [2, 1], [5, 0, 3]].map code =
    [0, 0b0_1_0, 0b1_1_0, 0b10_1_00, 0b010_010, 0b10100_110, 0b110_10100, 0b11100_010_1011000] ∧
    sub ((1, [3, 4], 8) : Sess Nat Nat) (· - 2) = (code [1, 1, 2], [3, 4], 8) := by
  decide +kernel

end Frm.Test.Rounds
