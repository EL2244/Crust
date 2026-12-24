import Frm.TestStd
import Frm.CmaTag
import Frm.CmaWeak
import Frm.StdGuardDef
import Frm.SigWide
/-! Tests of reductions and simulators over the scheme as an oracle. Each answers its adversary's calls as the resource does and passes its output on. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ev

/-- H(x) is x + 100, the signature on m is m + 200, and the signed messages are noted. -/
def signer : Step (List Nat) (Nat ⊕ Nat) (Nat ⊕ Nat) := fun s q => .pure (match q with | .inl x => (.inl (x + 100), s) | .inr m => (.inr (m + 200), m :: s))
/-- Calls of every kind on the scheme as an oracle, and the answers under the public key 6. -/
def calls : List (TQ Nat Nat Nat) :=
  [.inl (.key 3), .inr (.give 3), .inl (.key 3), .inl (.key 4), .inl (.approve (3, 8, none)), .inr .appr, .inr .pub, .inl (.hash 1), .inr (.hash 2),
   .inr (.eval 8)]
def replies : List (TA Nat Nat Nat Nat Nat) :=
  [.inl (.key none), .inr .unit, .inl (.key (some 6)), .inl (.key none), .inl .unit, .inr (.appr [(3, 8, none)]), .inr (.pub 6), .inl (.y 101),
   .inr (.y 102), .inr (.out 208)]

/-- The adversaries against the single-party scheme answer with their oracles, or from the table of signatures in the weak game. -/
theorem reductions_answer (G) (G' : _ × List Nat → Rat) : ((Std.toAsk (script calls) 6).run signer []).E G = G (replies, [8]) ∧
    (((script calls).via (weakImpl (· + 1) 6 [(8, 208)]) ([], [])).run (fun s x => .pure (x + 100, x :: s)) []).E G' =
      G' ((replies, [(3, 8, none)], [3]), [9, 2, 1]) ∧
    ((weakImpl (Pt := Nat) (HY := Nat) (· + 1) 6 [(8, 208)] ([], []) (.inr (.eval 7))).run add 0).mass = 0 := by
  unfolds [Std.toAsk, toImpl, weakImpl, calls, replies, signer, look, mass]

/-- They output the message and the signature of the forger. With requests that carry a tag, the tag is dropped. -/
theorem reductions_output (G G') : ((toCma (.ret (3, 8, 9)) 6).run signer []).E G = G ((8, 9), []) ∧
    ((toWeak (HY := Nat) id (.ret (3, 8, 9)) 6 []).run add 0).E G' = G' ((8, 9), 0) ∧
    ((onCma (· / 10) (.ask (.inr (.eval 85)) fun _ => .ask (.inr (.hash 85)) fun a => .ret (3, 71, match a with | .inr (.y y) => y | _ => 0)) 6).run
      signer []).E G = G ((7, 185), [8]) := by
  unfolds [toCma, toWeak, onCma, toImpl, signer]

/-- The last step of the game accepts if the party has the key, the input is not trivial to forge and the verifier accepts. -/
theorem lastTf_values :
    let p (i m : Nat) (l : List (Appr Nat Nat)) := (((call (.inr (.give 3))).bind fun _ =>
      lastTf (fun l m => (4, m, none) ∈ l) vf ((i, m, 5, 8, 7), l)).out (alg.res pol true [7]).sys).Pr id
    [p 3 8 [], p 3 9 [(4, 8, none)], p 3 8 [(4, 8, none)], p 4 8 [], p 3 7 []] = [1, 1, 0, 0, 0] := by
  unfolds [lastTf, viaHash, vf, Alg.res, alg, lazy, look, E_one]

/-- The simulator passes each call on and reads the outputs of the algorithm through back. -/
theorem narrow_run : Says ((narrow Nat Nat Nat Nat Nat fun o : Nat × Nat × Nat => o.1 + o.2.1).on (alg.res pol false [7]))
    [adv .pub (.pub 6), adv (.give 3) .unit, hon (.approve (3, 8, none)) .unit, adv .appr (.appr [(3, 8, none)]), adv (.eval 8) (.out 13),
     adv (.hash 1) (.y 7)] := by
  steps [Simu.on, narrow, Alg.res, alg, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

open Frm.Std in
/-- The simulator for standard programs calls the algorithm once for a session, at its first opening, so that all values come from one output. -/
theorem simStd_once (G) :
    let F : Alg Nat Nat Nat Nat Nat Nat := ⟨.pure 5, id, fun _ _ => .coin (unif [1, 2]) .ret⟩
    let Γ := one false (fun _ => [0]) fun _ => 0
    ((script [.inl (.approve (3, 8, none)), .inr (.inr (.inl (.give 3))), .inr (.inl (.hold 3 0)), .inr (.inl (.bind 1 8)), .inr (.inl (.opn 1 8)),
      .inr (.inl (.opn 1 8)), .inr (.inl (.opn 1 6)), .inr (.inl (.opn 1 8))]).out ((simStd { Γ with W := fun _ _ => some [] } pol List.length
        (fun _ => none) 0 fun _ _ _ o => .ret [o, o + 10]).on (F.res pol false [7])).sys).E G =
    (unif [1, 2]).E fun o => G [.inl .unit, .inr (.inr (.inl (.inr true))), .inr (.inl (.pub (some 5))), .inr (.inl (.bit true)),
      .inr (.inl (.val (some o))), .inr (.inl (.val (some (o + 10)))), .inr (.inl (.val none)), .inr (.inl (.val none))] := by
  unfolds [Res.sys, Simu.on, simStd, simE, simS, replay, liftH, getPub, pubsOf, Alg.res, one, Prg.name, pol, Pol.Signed, Pol.Gate, Approved]

end Frm.Test

