import Frm.TestProg
import Frm.RunSim
/-! Tests of the simulated resource for openings over the ideal execution. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests

/-- On a reusable slot each input has its own values, and a member that asks later gets the value opened before. -/
theorem simRun_many : Says ((simRun (prg false) pol par Unit Nat).on (ideal (prg false) pol 77 [7] still))
    [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (4, 6, none)) .unit, wake 3 (.begin 1 8),
     wake 3 (.begin 1 6), wake 4 (.begin 1 6), lets 3 (r1 6), wake 3 (.next 1 8), wake 3 (.next 1 6),
     logs [(3, r2 6, 106), (4, r1 6, 10), (3, r1 6, 10), (3, r1 8, 10)]] := by
  steps [Simu.on, simRun, impl, value, logged, hold, holdAll, SBox.Asked, party, infos, opn, advance, ideal, exec, oracle, lazy, look, E_one, still,
    pol, par, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed, Pol.Gate, Approved, r1, r2]

/-- Requests are refused as the resource for openings refuses them, and a party gets the value of its own request once it is allowed. -/
theorem impl_requests :
    let e (W G : List Nat) : Rq := ⟨(1, 8, 0), W, G, fun _ => 55⟩
    let t : SBox Nat Nat Nat Nat Nat := { log := [(4, r1 8, 1), (3, r0 8, 2), (3, r1 8, 3)], allowed := [(3, r1 8), (5, r1 8)] }
    Gives (wrap (impl (prg true) par) (ideal (prg true) pol 77 [7] still).adv) (t, {}, (), [])
      [(.inl (.opn 9 (e [3, 4, 9] [0])), some (.inl (.bit false))), (.inl (.opn 5 (e [3, 4, 9] [0])), some (.inl (.bit false))),
       (.inl (.opn 3 (e [3, 4] [0])), some (.inl (.bit false))), (.inl (.opn 3 (e [3, 4, 9] [0, 1, 2])), some (.inl (.bit false))),
       (.inl (.opn 3 (e [3, 4, 9] [0, 3])), some (.inl (.bit false))), (.inl (.opn 3 (e [3, 4, 9] [3, 0])), some (.inl (.bit false))),
       (.inl (.opn 3 (e [3, 4, 9] [0, 2])), some (.inl (.bit true))), (.inl (.get 3 (r1 8)), some (.inl (.val (some 3)))),
       (.inl (.get 3 (r0 8)), some (.inl (.val none))), (.inl (.get 4 (r1 8)), some (.inl (.val none))), (.inl (.get 5 (r1 8)), some (.inl (.val none))),
       (.inl (.info 3 2), some (.inl (.pub (some 3)))), (.inl (.info 3 3), some (.inl (.pub none))), (.inr 1, some (.inr 7))] := by
  dsimp only [ideal, exec, Proto.on, Res.par, oracle, still]
  repeat first
    | exact True.intro
    | refine ⟨_, fun G => by unfolds [impl, value, logged, hold, holdAll, lazy, look, E_one, par, prg, read1, Cache.keep, r0, r1]; rfl, ?_⟩

end Frm.Test
