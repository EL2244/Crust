import Frm.TestStd
import Frm.GameSecTwo
/-! Tests of the evaluation class on shares from an ordinary dealer. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ev Frm.Sec

/-- Party i has the value at i of a line through the secret. Other committees have no coins. -/
def line : Lss.Par Nat Nat Int := ⟨fun _ => 0, ([·]), fun _ _ => 1, fun _ k _ => k, fun c => if c = 0 then 1 else 0, fun _ _ => 0⟩
/-- The output is the key. -/
def showKey : Lev Int Int Nat Int Int Unit Unit :=
  ⟨.pure 5, (· + 1), fun _ _ => .ret (some id), fun _ _ => id, fun _ _ => id, fun _ _ _ => rfl⟩
abbrev Call := SH Nat Nat Unit ⊕ (Nat × Act (Unit × List Nat) Nat) ⊕ Lss.EA Nat Nat (Lab (Unit × List Nat) Nat) Int Int ((Nat × Nat) ⊕ Std.SA Nat) ⊕ Unit
/-- Of an answer of the layer: a bit, the share of party 9, or sender, input, step and opening share of each message. -/
def seen : SB Int Unit ⊕ Unit ⊕ Lss.EC Nat Nat (Lab (Unit × List Nat) Nat) Int Int (Option (Nat → Int) ⊕ Int ⊕ Bool) ⊕ Unit → List Int
  | .inr (.inr (.inl (.inl b))) | .inr (.inr (.inl (.inr (.inl (.inr (.inr b)))))) => [b.toNat]
  | .inr (.inr (.inl (.inr (.inl (.inl (some y)))))) => [y 9]
  | .inr (.inr (.inl (.inr (.inr l)))) => l.flatMap fun x => [x.1, x.2.1.lab.2.1, x.2.1.lab.2.2, x.2.2 x.1]
  | _ => []
/-- Read the share of party 9, ask for a further record, give the key to party 3, begin two approved inputs and read the messages. -/
def twoInputs : List Call :=
  [.inr (.inr (.inl (.inr (.inl (.inl (0, 9)))))), .inr (.inr (.inl (.inr (.inl (.inr (.new 0 [3])))))),
   .inr (.inr (.inl (.inr (.inl (.inr (.give 3)))))), .inl (.approve (3, 8, none)), .inl (.approve (3, 6, none)),
   .inr (.inl (3, .begin ((), [3, 4, 9]) 8)), .inr (.inl (3, .begin ((), [3, 4, 9]) 6)), .inr (.inr (.inl (.inr (.inr ()))))]

private theorem lin0 : Lin Int [0] fun v : Nat → Int => v 0 := ⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp)⟩

/-- The dealer shares the key on a line and draws no other record. On a reusable slot each input is opened at once, without an echo. -/
theorem dealt_opens (G) :
    (((script twoInputs).map (·.map seen)).out (dealtEval Unit showKey false pol [()] line pol.ok [2] (fun _ => 0) 5).sys).E G =
      G [[23], [0], [1], [], [], [], [], [3, 6, 1, 11, 3, 8, 1, 11]] ∧
    (((script twoInputs).map (·.map seen)).out (bareEval showKey pol [()] line [2] (fun _ => 0) 5).sys).E G =
      G [[23], [0], [1], [], [], [], [], [3, 6, 1, 11, 3, 8, 1, 11]] := by
  unfolds [twoInputs, seen, dealtEval, bareEval, Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn, advance, oracle, Lss.engine, Lss.parties,
    Lss.engineV, Lss.partiesV, Lss.paH, Lss.onCall, Lss.who, Lss.Par.ent, Lss.tags, Dl.dealer, Dl.ensure, Dl.plain, Std.stdSrc, Lss.coins, Lss.Par.row,
    Lss.msum, line, pol, E_one, List.range, List.range.loop, Mod.smul, linBox, read1, readAll, Cache.keep, Cache.val, Lev.prg, showKey, Std.hbind,
    HP.prog, Prg.name, Approved, lin0]

/-- With unchecked opening shares a party accepts no delivered list, not even its own correct one, and the simulator answers alike. -/
theorem bare_refuses (G) :
    let P : Pol Nat := ⟨fun _ => false, (· = [0])⟩
    let r : Req Nat (Lab (Unit × List Nat) Nat) Int Int := ⟨(((), [0]), 8, 1), [0], [0], (· 0)⟩
    let l : List Call := [.inr (.inr (.inl (.inr (.inl (.inr (.give 0)))))), .inl (.approve (0, 8, none)), .inr (.inl (0, .begin ((), [0]) 8)),
      .inr (.inr (.inl (.inl (0, r, fun _ k => if k = 0 then 5 else 0))))]
    (((script l).map (·.map seen)).out (bareEval showKey P [()] line [2] (fun _ => 0) 5).sys).E G = G [[1], [], [], [0]] ∧
    (((script l).map (·.map seen)).out ((bareSim showKey P line [2] fun _ => 0).on (showKey.alg.res P false [()])).sys).E G = G [[1], [], [], [0]] := by
  unfolds [seen, bareSim, Simu.on, Simu.comp, Simu.left, Simu.right, Dl.simD, Dl.setUp, Lss.simV, Lss.stepV, Lss.step, simRun, impl, value, hold,
    holdAll, Std.simStd, Std.simE, Std.simS, Std.replay, Std.liftH, Std.getPub, Std.pubsOf, Alg.res, Lev.alg, Lev.sim, Pol.Signed, Pol.Gate, bareEval, Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn, advance, oracle, Lss.engineV, Lss.partiesV, Lss.paH, Lss.paV,
    Lss.onCall, Lss.who, Lss.tags, Dl.dealer, Dl.ensure, Std.stdSrc, Lss.coins, line, E_one, linBox, read1, readAll, Cache.keep, Cache.val, Lev.prg,
    showKey, Std.hbind, HP.prog, Prg.name, Approved, lin0]

/-- The simulators give party 9 a share of 0 on a line, draw no other record, and make the opening shares from the output. -/
theorem dealt_simulated (G) :
    (((script twoInputs).map (·.map seen)).out ((dealtSim Unit showKey false pol line pol.ok [2] fun _ => 0).on
      (showKey.alg.res pol false [()])).sys).E G = G [[18], [0], [1], [], [], [], [], [3, 6, 1, 11, 3, 8, 1, 11]] ∧
    (((script twoInputs).map (·.map seen)).out ((bareSim showKey pol line [2] fun _ => 0).on
      (showKey.alg.res pol false [()])).sys).E G = G [[18], [0], [1], [], [], [], [], [3, 6, 1, 11, 3, 8, 1, 11]] := by
  unfolds [twoInputs, seen, dealtSim, bareSim, Res.sys, Simu.on, Simu.comp, Simu.left, Simu.right, Dl.simD, Dl.setUp, Lss.sim, Lss.simV, Lss.stepV,
    Lss.step, Lss.getLog, Lss.Par.entry, Lss.Par.share, Lss.Par.ell, Lss.Vis.at, Lss.Vis.fix, Lss.ksum, simRun, impl, value, hold, holdAll, party,
    infos, opn, advance, Std.simStd, Std.simE, Std.simS, Std.replay, Std.liftH, Std.getPub, Std.pubsOf, Alg.res, Lev.alg, Lev.sim, Lss.coins,
    Lss.Par.row, Lss.msum, line, pol, E_one, List.range, List.range.loop, Mod.smul, linBox, Lev.prg, showKey, Std.hbind, HP.prog, Prg.name,
    Pol.Signed, Pol.Gate, Approved, lin0]

end Frm.Test
