import Frm.TestProg
import Frm.ConPre
/-! Tests of the simulators and the forger between the machine for commit and reveal, the signer with an offset and the plain signer. -/
namespace Frm.Test.Signer
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Con Frm.Sig
open Frm.Lss (msum)

/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
/-- The products λ μ of the parties 3 and 4 are 3 and −2. -/
def Z : Shr Nat Int := ⟨fun i => if i = 3 then 3 else 1, fun _ i => if i = 4 then -2 else 1⟩
/-- A signer with the offset c d, the identity in the place of H, and a nonce that grows by 1 with each signature. -/
def signer (c : Int) : Res (SH Nat Int Int) (SB (Pub Nat Int) Int) (OA Nat Int Int Int) (OC Nat Int Int Int Int) where
  σ := List (Appr Nat Int) × List Nat × Int
  init := .pure ([], [], 3)
  hon s q := .pure (match q with
    | .approve a => (.unit, (a :: s.1, s.2)) | .key i => (.key (if i ∈ s.2.1 then some (.key 10) else none), s) | .hash x => (.y x, s))
  adv s q := .pure (match q with
    | .hash x => (.y x, s) | .appr => (.appr s.1, s) | .pub => (.pub 10, s) | .give i => (.unit, (s.1, i :: s.2.1, s.2.2))
    | .sign m d => (.sig (2 * s.2.2) (s.2.2 + S.enc 10 (2 * s.2.2 + c * d) m * 5), (s.1, s.2.1, s.2.2 + 1)))
abbrev Line := (SH Nat Int Int ⊕ RA Nat Int Int Int ⊕ Empty ⊕ Int) × Option (SB (Pub Nat Int) Int ⊕ RC Nat Int Int Int ⊕ Empty ⊕ Int)
abbrev gets (q : RA Nat Int Int Int) (c : RC Nat Int Int Int) : Line := adv (.inl q) (.inl c)
abbrev yes (q : RA Nat Int Int Int) : Line := gets q (.bit true)
abbrev no (q : RA Nat Int Int Int) : Line := gets q (.bit false)
abbrev likes (i : Nat) : Line := hon (.approve (i, 8, none)) .unit
abbrev s (n : Nat) : Sess Nat Int := (n, [3, 4, 9], 8)
private theorem lists_differ : (fun j : Nat => (j : Int)) ≠ (fun _ => 0) ∧ (fun _ => 0) ≠ fun j : Nat => (j : Int) :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide)⟩
/-- One session with the challenge c. The images 12 and −6 add up to R = 6, and each response z has 2 z = image + c λ · 2 · 45. -/
def session (c : Int) : List Line :=
  [yes (.name fun i => 10 * i), yes (.give 3), yes (.give 4), likes 3, likes 4, no (.list 3 (s 0) (↑·)), yes (.begin 3 (s 0)), no (.reveal 3 (s 0)),
   yes (.list 3 (s 0) (↑·)), no (.list 3 (s 0) fun _ => 0), no (.reveal 3 (s 0)), yes (.begin 4 (s 0)), yes (.list 4 (s 0) (↑·)), no (.resp 3 (s 0)),
   gets (.reveal 3 (s 0)) (.img 12), no (.reveal 3 (s 0)), no (.resp 3 (s 0)), gets (.reveal 4 (s 0)) (.img (-6)),
   gets (.resp 3 (s 0)) (.val (6 + c * 45)), no (.resp 3 (s 0)), gets (.resp 4 (s 0)) (.val (-3 - c * 90))]
local macro "runs" : tactic => `(tactic| steps [session, simCr, simNet, simK, imgK, img, conv, offset, keepE, QSt.to, Simu.on, zs, coins, Shr.ν,
  Con.hon, bad, Stage.list, Stage.open, prodF, setAt, msum, Mod.smul, signer, S, Z, pol, Approved, E_one, lists_differ.1, lists_differ.2])

/-- The simulator refuses what the machine refuses before and at the begin of a session. -/
theorem sim_begins : Says ((simCr S pol Z).on (signer 1))
    [no .pub, no (.give 3), likes 3, no (.begin 3 (s 0)), yes (.name fun _ => 1), no (.name fun _ => 2), gets .pub (.img 10), hon (.key 3) (.key none),
     likes 9, likes 5, gets .appr (.appr [(5, 8, none), (9, 8, none), (3, 8, none)]), no (.begin 3 (s 0)), yes (.give 3), yes (.give 4), yes (.give 5),
     yes (.give 9), hon (.key 3) (.key (some (.key 10))), adv (.inr (.inr 2)) (.inr (.inr 2)), no (.begin 9 (s 0)), no (.begin 5 (s 0)),
     no (.begin 4 (s 0)), no (.begin 3 (0, [3, 4], 8)), yes (.begin 3 (s 0)), no (.begin 3 (s 0)), likes 4, yes (.begin 4 (s 0)),
     yes (.list 3 (s 0) (↑·)), yes (.list 4 (s 0) fun _ => 0), no (.reveal 3 (s 0))] := by runs

/-- One call of the signer, with the listed image 9 of the corrupt party as offset, serves all images and responses of a session. -/
theorem sim_responds : Says ((simCr S pol Z).on (signer 1)) (session 8160) := by runs
/-- With proofs of knowledge the list holds preimages, and the simulator names the preimage 9 of the offset 18. -/
theorem sim_preimages : Says ((simK S pol Z).on (signer 2)) (session 8250) := by runs

/-- Over the plain signer the offset is taken off both parts of the signature. -/
theorem plain_sim : Says ((simP S).on (S.alg.res pol false [7]))
    [hon (.approve (3, 8, none)) .unit, adv .pub (.pub 10), adv (.sign 8 1) (.sig 4 37), adv (.hash 1) (.y 7)] := by
  steps [simP, Simu.on, Alg.res, Sigma.alg, S, pol, lazy, look, E_one, Mod.smul, Pol.Signed, Pol.Gate, Approved]

/-- The forger answers H from its table, signs by setting H at the key, R plus the offset and the message, and gives up if this point has a
value. It outputs message and signature. -/
theorem forger_run :
    let H : Sys Int Int := ⟨Int, .pure 0, fun n x => .pure (x + n, n + 100)⟩
    let ans (l : List (OQ Nat Int Int Int)) := (((script l).via (implO S [7] 10) ([], [], [])).map (·.1)).out H
    (∀ G, (ans [.inl (.hash 1), .inr (.hash 2), .inl (.approve (3, 8, none)), .inr (.give 3), .inr (.give 4), .inl (.approve (4, 8, none)),
        .inr (.sign 8 1), .inl (.key 3), .inl (.key 5), .inr .appr, .inr .pub, .inr (.hash 7380), .inr (.hash 1), .inl (.hash 2)]).E G =
      G [.inl (.y 1), .inr (.y 102), .inl .unit, .inr .unit, .inr .unit, .inl .unit, .inr (.sig (-64) 3), .inl (.key (some (.key 10))), .inl (.key none),
        .inr (.appr [(4, 8, none), (3, 8, none)]), .inr (.pub 10), .inr (.y 7), .inr (.y 1), .inl (.y 102)]) ∧
    (ans [.inl (.hash 7380), .inr (.sign 8 1)]).mass = 0 ∧ ∀ G, ((toKoO S [7] (.ret (1, 2, 3, 4)) 10).out H).E G = G (2, 3, 4) := by
  unfolds [implO, toKoO, hashO, com, look, S, E_one, Mod.smul, mass]

/-- The costs count calls of H on either interface, and calls of the signer. -/
theorem offset_costs :
    let l : List (OQ Nat Nat Nat Nat) := [.inl (.hash 0), .inr (.hash 0), .inr (.sign 0 0), .inl (.key 0), .inr .pub]
    l.map oH = [1, 1, 0, 0, 0] ∧ l.map oS = [0, 0, 1, 0, 0] := by
  decide

end Frm.Test.Signer
