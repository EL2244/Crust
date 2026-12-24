import Frm.TestBox
import Frm.DlInt
/-! Tests of replicated shares from a dealer, over the integers. -/
namespace Frm.Test.Replicated
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss Frm.Dl

/-- Party 1 is corrupt. Share s is kept from party s. -/
def par : BoxPar Nat Int Int := ⟨(· == 1), fun _ => True, fun _ _ => True, 0⟩
def key : Req Nat Unit Int Int := ⟨(), [0, 1, 2], [0], (· 0)⟩
/-- Give the key to party 2, read the shares of party 1, and see the opening shares of party 2. -/
def view : Prog (BH Nat Unit Int Int ⊕ Lss.EA Nat Nat Unit Int Int ((Nat × Nat) ⊕ Std.SA Nat))
    (BB Unit Int ⊕ Lss.EC Nat Nat Unit Int Int (Option (Nat → Int) ⊕ Unit ⊕ Bool)) (List Int) :=
  .ask (.inr (.inr (.inl (.inr (.give 2))))) fun _ => .ask (.inr (.inr (.inl (.inl (0, 1))))) fun a => .ask (.inl (.opn 2 key)) fun _ =>
    .ask (.inr (.inr (.inr ()))) fun b => match a, b with
      | .inr (.inr (.inl (.inl (some y)))), .inr (.inr (.inr [x])) => .ret ([0, 1, 2].map y ++ [0, 1, 2].map x.2.2)
      | _, _ => .ret []

/-- The key 5 is shared as 1 + 2 + 2 with the coins 2. -/
theorem layer (G) : (view.out (repLayer Int Unit 3 (fun s => [s]) par (.pure 2) (.pure 5) (fun _ => ()) fun _ => ()).sys).E G =
    G [1, 0, 2, 1, 2, 0] := by
  unfolds [view, repLayer, Lss.engine, Lss.parties, onCall, who, tags, dealerG, dealerAt, gH, gA, stdBorn, Std.stdSrc, ensure, plain, coins,
    replicated, par, key, readAll, read1, Cache.keep, Cache.val, Par.ent, Par.row, msum, Mod.smul, List.range_succ, Res.sys, Proto.on, Res.par]

/-- The simulator shows the corrupt party its shares of 0, and puts the opened value in the share that this party does not have. -/
theorem simulated (G) : (view.out ((repSim Int Unit Int 3 (fun s => [s]) 1 par.cor (.pure 2) (fun _ => ()) fun _ => ()).on
      ((box par).on (Std.stdSrc (.pure 5) (fun _ => ()) (fun _ => .pure 0) (fun _ => ()) 0))).sys).E G = G [-4, 0, 2, -4, 7, 0] := by
  unfolds [view, repSim, Simu.comp, Simu.left, Simu.right, simG, simAt, gS, Lss.sim, Lss.step, getLog, box, stdBorn, Std.stdSrc, coins,
    replicated, par, key, readAll, read1, Cache.keep, Cache.val, Par.entry, Par.ell, Par.row, Vis.at, Vis.fix, msum, ksum, Mod.smul,
    List.range_succ, Res.sys, Proto.on, Simu.on]

end Frm.Test.Replicated
