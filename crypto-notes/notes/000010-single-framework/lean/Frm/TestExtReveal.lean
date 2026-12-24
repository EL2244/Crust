import Frm.TestProg
import Frm.ConCr
/-! Tests of the machine for commit, echo, reveal and respond, of the signer with an offset, and of the premise about coefficients. -/
namespace Frm.Test.Reveal
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con Frm.Sig
open Frm.Lss (msum ksum)

/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
/-- In the place of H, the identity, so that an answer shows the input of H. -/
def same : Res Int Int Int Int := ⟨Unit, .pure (), fun _ x => .pure (x, ()), fun _ x => .pure (x, ())⟩
def Z : Shr Nat Int := ⟨(↑·), fun _ i => i + 1⟩
abbrev Line := (SH Nat Int Int ⊕ RA Nat Int Int Int ⊕ Empty ⊕ Int) × Option (SB (Pub Nat Int) Int ⊕ RC Nat Int Int Int ⊕ Empty ⊕ Int)
abbrev gets (q : RA Nat Int Int Int) (c : RC Nat Int Int Int) : Line := adv (.inl q) (.inl c)
abbrev yes (q : RA Nat Int Int Int) : Line := gets q (.bit true)
abbrev no (q : RA Nat Int Int Int) : Line := gets q (.bit false)
abbrev likes (i : Nat) : Line := hon (.approve (i, 8, none)) .unit
abbrev s (n : Nat) : Sess Nat Int := (n, [3, 4, 9], 8)
private theorem lists_differ : (fun j : Nat => (j : Int)) ≠ (fun _ => 0) ∧ (fun _ => 0) ≠ fun j : Nat => (j : Int) :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide)⟩
local macro "runs" : tactic => `(tactic| steps [crP, keyR, RSt.to, coins, total, Con.hon, bad, Stage.list, Stage.open, prodF, setAt, msum, Mod.smul,
  S, Z, same, pol, Approved, E_one, lists_differ.1, lists_differ.2])

/-- The key exists after the first name. A session begins once for an honest member of an allowed set that has the key and approved. -/
theorem cr_begins : Says ((crP S pol Z).on ((keyR S).par same))
    [hon (.key 3) (.key none), no .pub, no (.give 3), likes 3, no (.begin 3 (s 0)), yes (.name fun _ => 1), no (.name fun _ => 2), gets .pub (.img 10),
     hon (.key 3) (.key none), likes 9, likes 5, gets .appr (.appr [(5, 8, none), (9, 8, none), (3, 8, none)]), no (.begin 3 (s 0)), yes (.give 3),
     yes (.give 4), yes (.give 5), yes (.give 9), hon (.key 3) (.key (some (.key 10))), hon (.hash 2) (.y 2), no (.begin 9 (s 0)), no (.begin 5 (s 0)),
     no (.begin 4 (s 0)), no (.begin 3 (0, [3, 4], 8)), no (.begin 3 (0, [3, 4, 9], 6)), yes (.begin 3 (s 0)), no (.begin 3 (s 0)),
     yes (.begin 3 (s 1))] := by runs

/-- Images are revealed when all honest members listed the same values, and the response k + c λ (a + μ x) comes once, when all have
revealed, with c from the key, the sum of honest images and listed corrupt images, and the message. -/
theorem cr_responds : Says ((crP S pol Z).on ((keyR S).par same))
    [yes (.name fun i => 10 * i), yes (.give 3), yes (.give 4), likes 3, likes 4, no (.list 3 (s 0) (↑·)), yes (.begin 3 (s 0)), no (.reveal 3 (s 0)),
     yes (.list 3 (s 0) (↑·)), no (.list 3 (s 0) (↑·)), no (.reveal 3 (s 0)), yes (.begin 4 (s 0)), no (.reveal 3 (s 0)), yes (.list 4 (s 0) (↑·)),
     no (.resp 3 (s 0)), gets (.reveal 3 (s 0)) (.img 6), no (.reveal 3 (s 0)), no (.resp 3 (s 0)), gets (.reveal 4 (s 0)) (.img 6),
     gets (.resp 3 (s 0)) (.val (3 + 8220 * 4 * (30 + 3 * 5))), no (.resp 3 (s 0)), gets (.resp 4 (s 0)) (.val (3 + 8220 * 5 * (40 + 4 * 5))),
     yes (.begin 3 (s 1)), yes (.begin 4 (s 1)), yes (.list 3 (s 1) (↑·)), yes (.list 4 (s 1) fun _ => 0), no (.reveal 3 (s 1)),
     no (.reveal 4 (s 1))] := by runs

/-- Each listed party has a nonce of its own, and the other parties have the value 0. -/
theorem coins_values (G : List Int → Rat) : (coins { S with uX := [1, 2] } [3, 4]).E (fun k => G [k 3, k 4, k 5]) =
    (unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [a, b, 0] := by
  simp [coins, prodF, setAt]

/-- The signer with an offset signs what all honest members approved, and stops otherwise. -/
theorem offs_run : Says (offs S pol [7])
    [hon (.key 3) (.key none), adv .pub (.pub 10), adv (.give 3) .unit, adv (.give 4) .unit, hon (.key 3) (.key (some (.key 10))),
     hon (.key 5) (.key none), stops (.sign 8 1), hon (.approve (3, 8, none)) .unit, stops (.sign 8 1), hon (.approve (4, 8, none)) .unit,
     adv .appr (.appr [(4, 8, none), (3, 8, none)]), stops (.sign 6 1), adv (.sign 8 1) (.sig 6 38), hon (.hash 1) (.y 7), adv (.hash 2) (.y 7),
     adv (.sign 8 1) (.sig 6 38), hon (.key 4) (.key (some (.key 10))), adv .appr (.appr [(4, 8, none), (3, 8, none)])] := by
  steps [offs, S, pol, lazy, look, E_one, Mod.smul, Pol.Signed, Pol.Gate, Approved]

/-- The challenge is H at the key, the image plus the offset and the message, in the table that both interfaces share. -/
theorem offs_hash (G) : ((script [.inl (.approve (3, 8, none)), .inl (.approve (4, 8, none)), .inl (.hash 1), .inr (.hash 1), .inr (.hash 8080),
      .inl (.hash 8080), .inr (.sign 8 1), .inr (.sign 8 2), .inr (.hash 8090)]).out (offs S pol [1, 2]).sys).E G =
    (unif [1, 2]).E fun a => (unif [1, 2]).E fun b => (unif [1, 2]).E fun c =>
      G [.inl .unit, .inl .unit, .inl (.y a), .inr (.y a), .inr (.y b), .inl (.y b), .inr (.sig 6 (3 + b * 5)), .inr (.sig 6 (3 + c * 5)), .inr (.y c)] := by
  unfolds [offs, S, pol, lazy, look, E_one, Mod.smul, Pol.Signed, Pol.Gate, Approved]

/-- Coefficients are admitted if allowed sets have no repeats and the products λ μ of their honest members, if any, add up to 1. -/
theorem ok_sides :
    let Z : Shr Nat Int := ⟨fun i => if i = 3 then 3 else 1, fun _ i => if i = 4 then -2 else 1⟩
    let P (W : List Nat) : Pol Nat := ⟨(· == 9), (· = W)⟩
    Z.Ok Int (P [3, 4, 9]) ∧ Z.Ok Int (P [9]) ∧ ¬ Z.Ok Int (P [5, 9, 9]) ∧ ¬ Z.Ok Int (P [3, 9]) := by
  refine ⟨?_, ?_, fun h => absurd (h _ rfl).1 (by decide), fun h => absurd ((h _ rfl).2 (by decide) 1) (by decide)⟩
  · rintro _ rfl; exact ⟨by decide, fun _ x => Int.one_mul x⟩
  · rintro _ rfl; exact ⟨by decide, fun h => absurd rfl h⟩

end Frm.Test.Reveal
