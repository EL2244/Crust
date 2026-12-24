import Frm.TestStd
import Frm.SelGame
/-! Tests of the reductions for presignatures, games with a hidden bit and LMS. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests

/-- The adversary of the game with presignatures passes on pre and fin, and stops if the game refuses a call. -/
theorem toPre_values (G) :
    let run (l : List (Pre.TQ Nat Nat Nat)) := ((Pre.toPre ((script l).map (3, 8, ·)) 6).via (Pre.oracles two' 5) (fun _ => none, [], [])).run (lazy [7]) []
    ((run [.inl (.key 3), .inr (.give 3), .inl (.key 3), .inl (.key 4), .inl (.approve (3, 8, none)), .inr .appr, .inr .pub, .inl (.hash 1),
        .inr (.hash 2), .inr (.pre 1), .inr (.fin 1 8)]).map (·.1.1)).E G =
      G (8, [.inl (.key none), .inr .unit, .inl (.key (some 6)), .inl (.key none), .inl .unit, .inr (.appr [(3, 8, none)]), .inr (.pub 6),
        .inl (.y 7), .inr (.y 7), .inr (.part 6), .inr (.out [5, 6, 106, 8, 7])]) ∧
      (run [.inr (.pre 1), .inr (.pre 1)]).mass = 0 ∧ (run [.inr (.fin 1 8)]).mass = 0 := by
  unfolds [Pre.toPre, Pre.toImpl, Pre.oracles, two', lazy, look, E_one, mass]

/-- The adversary of the game with a hidden bit keeps the first request, sees when the challenge is void, and evaluates accepted inputs only. -/
theorem toSingle_values (G) :
    let O : Step Unit (Nat ⊕ Nat ⊕ Nat) (Nat ⊕ Nat ⊕ List Nat) := fun _ q =>
      .pure (match q with | .inl x => .inl (x + 100) | .inr (.inl m) => .inr (.inl (m + 200)) | .inr (.inr _) => .inr (.inr [7]), ())
    let T (g : Bool) (l) : Guess Nat Nat Nat Nat Nat Nat (List Nat) (FA Nat Nat Nat) (FC Nat Nat Nat Nat Nat) := (script l).map fun _ => g
    let p (once g : Bool) (l) := ((sec.toSingle pol once (T g l) 6).run O ()).Pr (·.1)
    ((((script [.inl (.key 3), .inr (.inr (.give 3)), .inl (.key 3), .inl (.key 4), .inr (.inr .pub), .inl (.hash 1), .inr (.inr (.hash 2)),
        .inr (.inl .void), .inr (.inl (.chal 1)), .inr (.inl (.chal 2)), .inl (.approve (3, 9, none)), .inr (.inl .void), .inr (.inr (.eval 9)),
        .inl (.approve (3, 8, none)), .inr (.inl .void), .inr (.inr .appr)]).via (sec.answer pol false 6) {}).run O ()).map (·.1.1)).E G =
      G [.inl (.key none), .inr (.inr .unit), .inl (.key (some 6)), .inl (.key none), .inr (.inr (.pub 6)), .inl (.y 101), .inr (.inr (.y 102)),
        .inr (.inl (.inr false)), .inr (.inl (.inl [7])), .inr (.inl (.inl [7])), .inl .unit, .inr (.inl (.inr false)), .inr (.inr (.out 209)),
        .inl .unit, .inr (.inl (.inr true)), .inr (.inr (.appr [(3, 8, none), (3, 9, none)]))] ∧
      [p false true [], p false false [], p false true [.inr (.inl (.chal 1)), .inl (.approve (3, 8, none))],
        p false false [.inr (.inl (.chal 1)), .inl (.approve (3, 8, none))], p true true [.inr (.inl (.chal 1)), .inl (.approve (3, 8, none))],
        p false true [.inr (.inr (.eval 8))], p true true [.inl (.approve (3, 8, none)), .inr (.inr (.eval 8))]] = [1, 0, 0, 0, 1, 0, 0] := by
  unfolds [Sec.toSingle, Sec.answer, Sec.Void, dec_true, dec_false, and_assoc, sec, pol, Pol.Signed, Pol.Gate, Approved]

/-- The reduction for LMS answers pre with the index, once, and fin with one signature spread over the places of the table.
Beyond the tree it does not call the signer. -/
theorem lms_reduction (G) :
    let L : Pre.Lms 1 1 1 Nat Nat Nat Nat :=
      ⟨9, .zero, .pure 4, fun _ _ _ => id, fun _ _ => 0, fun _ _ _ _ => 0, (· + 50), fun k j α m => k + j + α + m, fun y _ => if y < 50 then 0 else 1⟩
    let O : Step (List Nat) (Pre.Lms.SQ Nat Nat) (Pre.Lms.SR 1 1 Nat Nat) := fun s q =>
      .pure (match q with | .inl x => (.inl x, s) | .inr (j, m) => (.inr (some ⟨j, 3, fun _ => m, fun _ => 70⟩), j :: s))
    let row (t : Pre.Pl 1 1 1 → Nat) := [t .rand, t .idx, t (.link 0 0), t (.link 0 1), t (.path 0), t (.seed 0 0)]
    let view : Pre.GA Nat (Pre.Lms.Out 1 1 1 Nat) Nat → List Nat
      | .inl y => [y] | .inr (.inl o) => o.toList | .inr (.inr o) => (o.map fun x => row x.1 ++ (x.2.map row).getD []).getD [0]
    ((((script [.inl 5, .inr (.inr (1, 8)), .inr (.inl 1), .inr (.inl 1), .inr (.inl 2), .inr (.inl 0), .inr (.inr (1, 8)), .inr (.inr (1, 8)),
        .inr (.inr (2, 8)), .inr (.inr (0, 60))]).via (L.impl 6) ([], [])).run O []).map fun r => (r.1.1.map view, r.2)).E G =
      G ([[5], [0], [51], [], [9], [50], [3, 9, 9, 9, 9, 9, 9, 9, 9, 8, 70, 9], [0], [4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
        [3, 9, 9, 9, 9, 9, 9, 9, 9, 60, 70, 9]], [0, 1]) := by
  unfolds [Pre.Lms.impl, Pre.Lms.answer, Pre.Lms.pp, Pre.Lms.spread, Pre.Lms.withRand]

end Frm.Test
