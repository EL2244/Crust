import Frm.TestProg
import Frm.PubPreDef
import Frm.PubSeedDef
/-! Tests of the simulators for sources whose slots publish a value; each answers as its source would. -/
namespace Frm.Test.Shown
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Pub Frm.Sig

/-- Each slot opens its value plus 1, and the opening of record 1 reads the key too. -/
def Z : Par Nat Nat := ⟨fun g => if g = 1 then [0, 1] else [g], fun g => match g with | 0 => none | g + 1 => some fun v => v (g + 1) + 1⟩
def F : Pre.Two Nat Nat Nat Nat Nat Nat Nat := { gen := .pure 5, pub := (· + 1), pre := fun k => .pure (k + 2, k + 2), fin := fun _ _ _ _ => .ret 0 }
abbrev Line := ((Nat × Nat) ⊕ PN Nat ⊕ Std.SA Nat) × Option (Option (Nat × Nat) ⊕ Option Nat ⊕ Nat ⊕ Bool)
abbrev sees (q : PN Nat) (o : Option Nat := none) : Line := adv (.inl q) (.inl o)
abbrev tells (q : Std.SA Nat) (b : Bool := true) : Line := adv (.inr q) (.inr (.inr b))
def slots : List Line :=
  [adv (.inr .pub) (.inr (.inl 5)), sees (.look 3 0), sees (.look 3 1), tells (.new 0 [3, 4]), tells (.new 0 [5]) false, tells (.hand 0 5) false,
   tells (.hand 1 3) false, tells (.hand 0 3), hon (3, 1) none, sees (.look 3 1), sees (.take 3 1), hon (3, 1) none, tells (.give 3), tells (.give 4),
   hon (3, 0) (some (6, 5)), sees (.look 4 1), tells (.new 1 [6]), tells (.hand 1 6), sees (.look 3 1) (some 8), hon (3, 1) none, sees (.take 4 1),
   sees (.look 6 2) (some 8), sees (.take 6 2), hon (4, 1) none, tells (.hand 0 4), hon (4, 1) (some (82, 7)), hon (3, 1) none, sees (.take 3 1),
   hon (3, 1) (some (82, 7)), hon (6, 2) (some (81, 7))]

/-- A slot shows its public part at a look by a party that holds all records read, and reaches a party that was handed it and took it. -/
theorem shown_sim :
    Says (mapSrc (fun p : Nat × Option Nat => match p.2 with | none => p.1 + 1 | some o => p.1 + 10 * o) id
      ((shown Z 0).on (Std.stdSrc (.pure 5) id (fun k => .pure (k + 2)) List.length 2))) slots ∧
    Says ((simShown Z.D (· + 1) (· - 1)).on (Pre.preSrc F (fun W p => W.length + 10 * (p + 1)) 2)) slots := by
  constructor <;> steps [slots, mapSrc, Pub.shown, simShown, QSt.has, Simu.on, Std.stdSrc, Pre.preSrc, Z, F, read1, readAll, Cache.keep, Cache.val]

/-- The image is the double, the key is 5 and each nonce 3. -/
def S : Sigma Int Int Int Nat Nat Nat :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun _ _ m => m, (↑·)⟩
abbrev Line' := ((Nat × Nat) ⊕ PN Nat ⊕ SA Nat) × Option (Option (Pub Nat Int × Int) ⊕ Option (Int × Int) ⊕ Option Int)
abbrev sees' (q : PN Nat) (o : Option (Int × Int) := none) : Line' := adv (.inl q) (.inl o)
abbrev tells' (q : SA Nat) : Line' := adv (.inr q) (.inr none)
def seeds : List Line' :=
  [adv (.inr .pub) (.inr (some 10)), tells' (.give 3), hon (3, 0) (some (.key 10, 5)), tells' (.new 0 [3, 4]), tells' (.new 0 [5]), tells' (.hand 0 5),
   sees' (.look 5 1), sees' (.look 3 1), sees' (.take 3 1), tells' (.hand 0 3), hon (3, 1) none, sees' (.look 3 0), sees' (.look 4 1),
   tells' (.new 1 [3]), tells' (.new 2 [6]), tells' (.hand 1 3), tells' (.hand 2 6), hon (3, 2) (some (.slot [3] none, 3)), sees' (.look 3 2),
   sees' (.look 3 1) (some (6, 0)), sees' (.take 4 1), sees' (.look 6 3) (some (6, 0)), sees' (.take 5 1), hon (4, 1) none, tells' (.hand 0 4),
   hon (4, 1) (some (.slot [3, 4] (some 6), 3)), hon (3, 1) none, sees' (.take 3 1), hon (3, 1) (some (.slot [3, 4] (some 6), 3)), hon (6, 3) none,
   sees' (.take 6 3), hon (6, 3) (some (.slot [6] (some 6), 3))]

/-- Nonces with an even number show their image at a look and are held after a take, and seeds are held as soon as they are handed. -/
theorem seed_sim : Says (mapSrc (seedView Nat Int Int).f id ((shown (nonces S) 0).on (src S (fun _ => false) 3))) seeds ∧
    Says ((simSeed Nat Int Int 3).on (src S even 3)) seeds := by
  constructor <;> steps [seeds, mapSrc, seedView, Pub.shown, Sig.shown, nonces, simSeed, Simu.on, src, iid, even, S, E_one, read1, readAll, Cache.keep,
    Cache.val]

/-- Over the source that draws all values at the start, the simulator gives the answers of the standard source. -/
theorem drawn_sim :
    let l := [adv .pub (.inl (.key 10)), adv (.give 3) (.inr true), hon (3, 0) (some (.key 10, 5)), adv (.hand 0 3) (.inr false),
      adv (.new 1 [3]) (.inr false), adv (.new 0 [3, 4]) (.inr true), adv (.new 0 [5]) (.inr false), adv (.hand 0 5) (.inr false),
      adv (.hand 0 3) (.inr true), hon (3, 1) (some (.slot [3, 4] none, 3)), hon (4, 1) none]
    Says (Std.stdSrc S.gen (fun x => .key (S.φ x)) (fun _ => unif S.uX) (.slot · none) 1) l ∧ Says ((simDrawn Nat Int 1).on (src S (fun _ => false) 1)) l := by
  constructor <;> steps [simDrawn, Simu.on, Std.stdSrc, src, Sig.shown, iid, S, E_one]

end Frm.Test.Shown
