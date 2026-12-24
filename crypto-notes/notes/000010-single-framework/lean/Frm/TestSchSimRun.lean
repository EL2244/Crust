import Frm.TestProg
import Frm.RunSim
/-! Tests of the simulator of the parties' protocol: over the ideal execution it gives the protocol's answers on the resource for openings. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests

private abbrev refused (i : Nat) (r : Rq) : Line := adv (.inr (.inl (.inl (.allow i r)))) (.inr (.inl (.inl (.bit false))))

/-- On a one-time slot: refusals, the echo, deliveries only after all honest members have asked, and the same value for each member. -/
theorem simRun_once : Says ((simRun (prg true) pol par Unit Nat).on (ideal (prg true) pol 77 [7] still))
    [hon (.approve (9, 8, none)) .unit, wake 9 (.begin 1 8), wake 3 (.begin 1 8), hon (.approve (3, 8, none)) .unit,
     hon (.approve (4, 8, some [3, 4, 9])) .unit, wake 4 (.begin 4 8), logs [], wake 3 (.begin 1 8), refused 3 (r0 8), refused 4 (r0 8),
     wake 3 (.next 1 8), wake 4 (.begin 1 8), refused 9 (r0 8), lets 3 (r0 8), wake 4 (.next 1 8),
     wake 3 (.next 1 8), lets 4 (r0 8), wake 4 (.next 1 8), logs [(4, r1 8, 10), (3, r1 8, 10), (4, r0 8, 55), (3, r0 8, 55)],
     adv (.inr (.inl (.inr ()))) (.inr (.inl (.inr 0))), adv (.inr (.inr 2)) (.inr (.inr 7))] := by
  steps [Simu.on, simRun, impl, value, logged, hold, holdAll, SBox.Asked, party, infos, opn, advance, ideal, exec, oracle, lazy, look, E_one, still,
    pol, par, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed, Pol.Gate, Approved, r0, r1,
    and_or_left, or_and_right, exists_or]

end Frm.Test
