import Frm.TestProg
import Frm.ConComStd
/-! Tests of standard commitments, of the simulator that reduces them to commitments that open at once, and of the costs. -/
namespace Frm.Test.Standard
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con Frm.Sig
open Frm.Lss (msum tags checkEach)

/-- A commitment of the adversary starts closed and opens on its call, which does not open honest commitments. It reads all labels and the
opened values. -/
theorem comsStd_run : Says (comsStd Nat (V := Nat) (· + 1))
    [hon (.commit 5 20) (.inl 0), adv (.commit 6 30) (.inl 1), adv (.commit 7 40) (.inl 2), hon (.values [(1, 31)]) (.inr false), adv (.opn 0) (.inr []),
     adv .read (.inr [(5, none), (6, none), (7, none)]), adv (.opn 1) (.inr []), hon (.values [(1, 31)]) (.inr true), hon (.opn 0) (.inr true),
     adv .read (.inr [(5, some 20), (6, some 31), (7, none)]), adv (.opn 2) (.inr []), hon (.values [(2, 41)]) (.inr true)] := by
  steps [comsStd, coms, stdAdv, Com.view]

/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
/-- It gives the public key 10 and the share 20 to every party. -/
def shares : Res Nat (Option (PK Nat Int × Int)) Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (some ((10, fun _ => 40), 20), ()), fun _ _ => .pure ((), ())⟩
abbrev Line := (SH Nat Int Int ⊕ SdA Nat Int Int Int Int Unit) × Option (SB (Pub Nat Int) Int ⊕ SdC Nat Int Int Int Int Unit)
abbrev does (i : Nat) (x : NA Nat Int Int) (o : NC Int Int := .no) : Line := adv (.inl (i, x)) (.inl o)
abbrev asks (q : StA (CLab Nat Int) Int) (a : Nat ⊕ List (CLab Nat Int × Option Int)) : Line := adv (.inr (.inr (.inl q))) (.inr (.inr (.inl a)))
abbrev s : Sess Nat Int := (0, [3, 9], 8)
def pick {α : Type} (a b : α) (j : Nat) : α := if j = 3 then a else b
def session : List Line :=
  [hon (.approve (3, 8, none)) .unit, asks (.commit (9, s) 1) (.inl 0), asks (.commit (9, s) 7) (.inl 1), does 3 (.begin s) (.handle 2),
   does 3 (.list s (pick 2 1)) .tag, asks .read (.inr [((9, s), none), ((9, s), none), ((3, s), none)]), does 3 (.opn s) (.img 6),
   does 3 (.resp s (pick 6 8)), asks (.opn 1) (.inr []), asks .read (.inr [((9, s), none), ((9, s), some 8), ((3, s), some 6)]),
   does 3 (.resp s (pick 6 8)) (.val (3 + 7 * 20))]

/-- A signer responds only after the adversary opened its commitment in the list, and the simulator gives the same answers. -/
theorem std_sim :
    let P : Pol Nat := ⟨(· == 9), fun _ => True⟩
    Says (roundsStd S false (fun _ _ => 1) P (· + 1) [7] shares) session ∧
      Says ((simStdCom (K := Int) (· + 1)).on (rounds S false (fun _ _ => 1) P (· + 1) [7] shares)) session := by
  constructor <;> steps [session, roundsStd, rounds, simStdCom, fwd, track, Simu.on, signers, signer, test, echo, comsStd, coms, stdAdv, Com.view, tags,
    checkEach, oracle, lazy, look, shares, msum, Mod.smul, pick, S, Approved, E_one]

/-- The costs count calls of H and responses, and openings by signers. -/
theorem round_costs :
    let l {B : Type} (b : B) : List (SH Nat Nat Nat ⊕ (Nat × NA Nat Nat Nat) ⊕ DA Nat ⊕ B ⊕ Unit ⊕ Nat) :=
      [.inl (.hash 0), .inr (.inl (0, .resp (0, [], 0) id)), .inr (.inr (.inr (.inr (.inr 0)))), .inr (.inl (0, .opn (0, [], 0))), .inl (.key 0),
       .inr (.inr (.inr (.inl b)))]
    (l ((0, 0, [], 0), 0)).map nHash = [1, 1, 1, 0, 0, 0] ∧ (l ((0, 0, [], 0), 0)).map nOpen = [0, 0, 0, 1, 0, 0] ∧
      (l (StA.read (V := Nat))).map sHash = [1, 1, 1, 0, 0, 0] ∧ (l (StA.read (V := Nat))).map sOpen = [0, 0, 0, 1, 0, 0] := by
  decide

end Frm.Test.Standard
