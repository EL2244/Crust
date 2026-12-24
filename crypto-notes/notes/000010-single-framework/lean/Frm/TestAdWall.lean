import Frm.TestBox
import Frm.AdWallAllInst
/-! Tests of the distinguisher and the inverter in the obstacle for adaptive openings. -/
namespace Frm.Test.AdWall
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Ad.Eng Frm.Ad.Mut

def r : Req Nat Nat Int Int := ⟨0, [1, 2, 3], [0], fun v => 2 * v 0⟩

/-- All parties hold record 0 and no other, and the adversary reads its public data. -/
theorem told_run : Says (told Nat (· + 1) (.pure 5)) [hon (3, 0) (some (6, 5)), hon (3, 1) none, hon (3, 2) none, adv () 6, hon (4, 0) (some (6, 5))] := by
  steps [kst]

/-- The copy of F_open allows a delivery to a party that asked once all honest members have asked, and records it. -/
theorem bY_steps (G) :
    let s (c : List Nat) : Sm Nat Nat Int Int := (c, [(1, r, 5), (2, r, 5)], [(2, r)])
    (bY 4 (s [3]) (.inl (.inl (.allow 1 r)))).E G = G (.inl (.inl (.bit true)), [3], (s []).2.1, [(1, r), (2, r)]) ∧
      (bY 4 (s [3]) (.inl (.inl (.allow 3 r)))).E G = G (.inl (.inl (.bit false)), s [3]) ∧
      (bY 4 (s [4]) (.inl (.inl (.allow 1 r)))).E G = G (.inl (.inl (.bit false)), s [4]) ∧
      (bY 4 (s [3]) (.inl (.inl .log))).E G = G (.inl (.inl (.log (s []).2.1)), s [3]) ∧ (bY 4 (s [3]) (.inl (.inr ()))).E G = G (.inl (.inr 4), s [3]) ∧
      (bY 4 (s [3]) (.inr ())).E G = G (.inr [3], s [3]) := by
  unfolds [bY, mem, r]

/-- A layer with the shares 7 + 5 i of record 0. It shows the shares of corrupted parties plus a, and delivers the value of a list on a line plus b.
The state lists who opened, who was corrupted and what was delivered. -/
def layer (a b : Int) : Res (BH Nat Nat Int Int ⊕ Nat) (BB Nat Int ⊕ Unit) ((EN Nat Nat Int Int ⊕ Unit) ⊕ Unit) ((ED Nat Nat Int Int ⊕ Nat) ⊕ List Nat) where
  σ := List Nat × List Nat × List (Nat × Int)
  init := .pure ([], [], [])
  hon s q := .pure <| match q with
    | .inl (.opn i _) => (.inl (.bit true), i :: s.1, s.2)
    | .inl (.get i _) => (.inl (.val (s.2.2.lookup i)), s)
    | .inl (.info _ g) => (.inl (.pub none), if g = 0 then s else (s.1, s.2.1, [(3, 0)]))
    | .inr i => (.inr (), s.1, i :: s.2.1, s.2.2)
  adv s q := .pure <| match q with
    | .inl (.inl .tags) => (.inl (.inl (.tags (s.1.map fun i => (i, r, 2 * (7 + 5 * i))))), s)
    | .inl (.inl (.peek g j)) => (.inl (.inl (.share (if g = 0 ∧ j ∈ s.2.1 then some (7 + 5 * j + a) else none))), s)
    | .inl (.inl (.take i _ e)) =>
      (.inl (.inl (.bit true)), s.1, s.2.1, if e 3 = 2 * e 2 - e 1 ∧ i ∉ s.2.1 then s.2.2 ++ [(i, 2 * e 1 - e 2 + b)] else s.2.2)
    | _ => (.inr [], s)

/-- The test passes if the shares of the block fit their opening shares and these add up to the delivered value. It fails on shifted shares,
on a shifted value, and if nothing is delivered. -/
theorem test_values :
    let T (Js : List (List Nat)) (i : Nat) (J : List Nat) (a b : Int) :=
      ((All.test r Js (fun j => if j = 1 then (2 : Int) else -1) Nat (2 * ·) i J).out (layer a b).sys).E ind
    T [[1], [2]] 3 [1] 0 0 = 1 ∧ T [[1], [2]] 3 [2] 0 0 = 1 ∧ T [[1, 2]] 3 [1, 2] 0 0 = 1 ∧ T [[1], [2]] 3 [1] 1 0 = 0 ∧ T [[1], [2]] 3 [1] 0 1 = 0 ∧
      T [[1], [2]] 1 [1] 0 0 = 0 := by
  unfolds [All.test, All.opns, All.falls, All.shares, All.fetch, All.Fits, All.part, ent, shr, Eng.adv, Lss.msum, Mod.smul, layer, r, List.lookup]

/-- An answer with no entry for the party, or of another kind, reads as 0. -/
theorem reads_zero : ent (X := Int) (C := Nat) Int 2 (.inl (.inl (.tags [(1, r, 5)]))) = 0 ∧ ent (L := Nat) (X := Int) (O := Int) (C := Nat) Int 2 (.inr []) = 0 ∧
    shr (Pt := Nat) (L := Nat) (X := Int) (O := Int) (C := Nat) Int (.inl (.inl (.share none))) = 0 := by
  simp [ent, shr]

/-- A simulator that finds x with φ x = y from the log and the public data p = 1, and shows the shares x + 5 i of corrupted parties.
A second share in one run is larger by c. -/
noncomputable def finder (c : Rat) : SgT Nat Nat Rat Rat Nat :=
  ⟨Rat, 0, fun t q => match q with
    | .inl (.inl .tags) => .ask (.inl (.inl .log)) fun a => .ask (.inl (.inr ())) fun p => match a, p with
      | .inl (.inl (.log l)), .inl (.inr 1) => .ret (.inl (.inl (.tags l)), ((l.map fun x => x.2.2 / x.2.1.fn fun g => if g ∈ x.2.1.G then 1 else 0).sum) / l.length)
      | _, _ => Prog.fail
    | .inl (.inl (.peek g i)) => .ask (.inr ()) fun a => match a with
      | .inr f => .ret (.inl (.inl (.share (if g = 0 ∧ i ∈ f then some (t + 5 * i) else none))), t + c)
      | _ => Prog.fail
    | _ => Prog.fail⟩

/-- The inverter adds the weighted shares of all blocks, each block from the state after the opening shares. With Lagrange weights it finds x. -/
theorem inverter_values (G) :
    let r : Req Nat Nat Rat Rat := ⟨0, [1, 2, 3], [0], fun v => 2 * v 0⟩
    let a (j : Nat) : Rat := if j = 1 then 2 else -1
    (All.inverter (finder 9) r [[1], [2]] a 1 14).E G = G 7 ∧ (All.inverter (finder 9) r [[1, 2]] a 1 14).E G = G (-2) ∧
      (All.logOf (finder 0) (↑·) 1 0 [1, 2, 3] (3 * ·) 4 1 24).E G = G 6 ∧ (All.logOf (finder 1) (↑·) 2 0 [1, 2, 3, 4, 5, 6] (3 * ·) 4 1 24).E G = G (-15) := by
  unfolds [All.logOf, All.inverter, All.first, All.each, All.after, All.peeks, shr, bY, finder, Mod.smul, Arith.lag]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> decide +kernel

end Frm.Test.AdWall
