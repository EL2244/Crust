import Frm.TestStd
import Frm.KeyRelNamed
import Frm.KeyPre
/-! Tests of signatures under derived keys, of the maps between them and signatures under the key itself, and of the simulators for
standard sources with more holders of the key. -/
namespace Frm.Test.Related
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Key Frm.Sig

/-- H adds 1 to its input. -/
def H : Sys Int Int := ⟨Unit, .pure (), fun _ x => .pure (x + 1, ())⟩
def ev {α : Type} (T : Prog Int Int α) : List (α × Rat) := (T.out H).atoms
/-- The image is the double, the key is 5, the nonce 3, and the challenge is the value of H. -/
def S {In : Type} (enc : Int → Int → In → Int) : Sigma Int Int Int In Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], enc, id⟩
def enc (y R m : Int) : Int := y + 10 * R + 100 * m
def encW (y R : Int) (m : Int × Int) : Int := y + 10 * R + 100 * m.1 + 1000 * m.2
def τ (w : Int) : Int := 4 * w

/-- BLS under the key 5 + 4 w with generator 2: the signature is the derived key times H, and a shift by s adds s τ w H. -/
theorem bls_values :
    let e (y : Int) (m : Int × Int) : Int := y + 100 * m.1 + 1000 * m.2
    encD (2 : Int) (fun y m => y + 100 * m) τ 10 (1, 3) = 318 ∧
    ev (blsShift 2 (fun y m => y + 100 * m) τ (-1) 10 (1, 3) (some 7)) = [(some (7 - 4 * 319), 1)] ∧
    ev (blsNamed 2 e τ 5 (1, 3)) = [(some (9 * 3111), 1)] ∧ ev (blsNamedShift e τ (-1) 10 (1, 3) (some (9 * 3111))) = [(some (5 * 3111), 1)] ∧
    [some (9 * 3111), some (5 * 3111), none].map (fun σ => ((blsNamedVf 2 e τ (· * · * 3) 10 (1, 3) σ).out H).Pr id) = [1, 0, 0] ∧
    ((blsNamedVf 2 e τ (· - 2 * ·) 10 (1, 3) (some 3079)).out H).Pr id = 1 := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  unfolds [blsNamedVf, H, τ, Mod.smul]

/-- A signature under the key 5 + 4 w is (R, k + c (x + τ w)), the verifier accepts it and no other response, and a shift by s adds s c τ w. -/
theorem sigma_values :
    ev (sigNamed (S encW) τ 5 (1, 3)) = [((6, 3 + 3171 * 9), 1)] ∧
    ev (sigNamedShift (Pt := Nat) (S encW) τ (-1) (.key 10) (1, 3) (6, 3 + 3171 * 9)) = [((6, 3 + 3171 * 5), 1)] ∧
    ev (sigShift (Pt := Nat) (S enc) τ (-1) (.key 10) (1, 3) (6, 7)) = [((6, 7 - 379 * 4), 1)] ∧
    (shiftKey (S enc) 4 (.key 10) : Pub Nat Int) = .key 18 ∧
    [(Pub.key 10, 3 + 3171 * 9), (.key 10, 3 + 3171 * 5), (.slot [0] none, 0)].map
      (fun x => ((sigNamedVf (S encW) τ x.1 (1, 3) (6, x.2)).out H).Pr id) = [1, 0, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, ?_⟩
  unfolds [sigNamedVf, H, S, encW, τ, Mod.smul]

/-- The verifier for related keys uses the derived key, and an empty answer is rejected. -/
theorem verifiers :
    let vf (p m o : Int) : Prog Int Int Bool := .ret (o == p + 10 * m)
    ev (relVf vf (fun w p => p + 2 * w) 1 (2, 3) 35) = [(true, 1)] ∧ ev (relVf vf (fun w p => p + 2 * w) 1 (2, 3) 31) = [(false, 1)] ∧
      ev (someVf vf 1 3 (some 31)) = [(true, 1)] ∧ ev (someVf vf 1 3 none) = [(false, 1)] := by
  decide +kernel

/-- Answers of the signer are converted on the way to the adversary and the forgery on the way back. Calls whose tweak fails the test do
not reach the signer, and an empty forgery is given up. -/
theorem adversaries :
    let signer {In : Type} (f : In → Int) : Sys (Int ⊕ In) (Int ⊕ Int) := ⟨Int, .pure 0, fun n q => .pure (q.map (· + 1) (f · + n), n + 100)⟩
    let add (c p m o : Int) : Prog Int Int Int := .ask c fun y => .ret (o + y * (p + 2 * m))
    let Z : Tweak Int Int Int := ⟨id, fun _ p => p, fun _ x => x, (· < ·)⟩
    let B (keep : Bool) (_ : Int) : Prog (Int ⊕ Int × Int) (Int ⊕ Option Int) ((Int × Int) × Option Int) :=
      (script [.inl 1, .inr (7, 1), .inr (2, 3)]).map fun l => ((1, 2), if keep && l == [.inl 2, .inr none, .inr (some 105)] then some 8 else none)
    ((convert (add 1) (add 2) (fun _ => (script [.inl 4, .inr 6]).map fun l => (7, (l.map (Sum.elim id id)).sum)) 5).out (signer id)).atoms =
      [((7, 5 + (106 + 2 * 17) + 3 * 19), 1)] ∧
    ((screen Z (B true) 5).out (signer fun m => m.1 + m.2)).atoms = [(((1, 2), 8), 1)] ∧
    ((screen Z (B false) 5).out (signer fun m => m.1 + m.2)).atoms = [] := by
  decide +kernel

/-- A signer that shows its arguments: R is the offset plus 6, the response 50 plus the message, and H adds 1. -/
def signer : Res Unit Unit (Con.OA Nat (Int × Int) Int Int) (Con.OC Nat (Int × Int) Int Int Int) :=
  ⟨Unit, .pure (), fun _ _ => .pure ((), ()), fun _ q => .pure (match q with
    | .hash x => .y (x + 1) | .appr => .appr [] | .pub => .pub 10 | .give _ => .unit | .sign m d => .sig (d + 6) (50 + m.2), ())⟩

/-- The simulator asks with the offset 0 and adds c τ w to the response, and the forger takes it off again. -/
theorem offset_values : Says ((simOff (S enc) τ).on signer) [adv (.eval (1, 3)) (.out (6, 53 + 379 * 4)), adv .pub (.pub (.key 10))] ∧
    ((takeOff (S enc) τ (.ret (2, (1, 3), 6, 53 + 379 * 4))).out ⟨Unit, .pure (), fun _ q => match q with
      | .inl _ => .zero | .inr q => (signer.adv () q).map fun r => (.inr r.1, ())⟩).atoms = [((2, (1, 3), 6, 53), 1)] := by
  refine ⟨by steps [simOff, Simu.on, signer, S, enc, τ, Sigma.tweaked, Mod.smul], by decide +kernel⟩

def nw (i : Nat) : Bool := 5 ≤ i
def moves {A C : Type} (give : Nat → A) (ok : C) : List (((Nat × Nat) ⊕ MvA Nat ⊕ A) × Option (Option (Nat × Nat) ⊕ Option Nat ⊕ C)) :=
  [adv (.inl (.touch 3)) (.inl none), adv (.inl (.give 5)) (.inl none), adv (.inr (give 3)) (.inr ok), adv (.inr (give 5)) (.inr ok),
   adv (.inr (give 2)) (.inr ok), hon (5, 0) none, hon (3, 0) (some (6, 5)), adv (.inl (.touch 5)) (.inl none), adv (.inl (.touch 4)) (.inl none),
   adv (.inl (.give 5)) (.inl none), hon (5, 0) none, adv (.inl (.touch 3)) (.inl (some 6)), adv (.inr (give 7)) (.inr ok), adv (.inr (give 1)) (.inr ok),
   adv (.inl (.give 4)) (.inl none), hon (4, 0) none, adv (.inl (.give 6)) (.inl none), hon (6, 0) (some (6, 5)), hon (7, 0) none,
   adv (.inl (.touch 2)) (.inl (some 6))]

/-- On a standard source, with or without presignatures, a new party gets the key only by a gift after a touch of an old holder. -/
theorem moved_sims : Says ((simStdMoved Nat nw).on (Std.stdSrc (.pure 5) (· + 1) .pure List.length 1)) (moves .give (.inr true)) ∧
    Says ((simPreMoved Nat Nat nw).on (Pre.preSrc two' (fun _ p => p) 1)) (moves .give (.bit true)) ∧
    Says ((flagged Nat Nat _ _).on ((moved nw).on (Std.stdSrc (.pure 5) (· + 1) .pure List.length 1))) (moves .give (.inr true)) := by
  refine ⟨?_, ?_, ?_⟩ <;> steps [moves, simStdMoved, simPreMoved, flagged, moved, read1, Cache.keep, Simu.on, Std.stdSrc, Pre.preSrc, two', nw]

end Frm.Test.Related
