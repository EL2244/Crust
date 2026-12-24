import Claims
import Base.Tests
import Frm.AdExtCost
import Frm.AdExtQuad
import Frm.AdMutMany
import Frm.AdOilRuns
import Frm.AdPadBls
import Frm.AdPadCost
import Frm.AdPadExact
import Frm.AdPadNeed
import Frm.AdSession
import Frm.AdTagRun
import Frm.AdWFairTop
import Frm.AdWMixNeed
import Frm.ArrClaimed
import Frm.ArrFairPin
import Frm.ArrIdle
import Frm.ArrLatEx
import Frm.ArrLatRing
import Frm.ArrMasked
import Frm.ArrMutOnly
import Frm.ArrMutSumDealt
import Frm.ArrNeed
import Frm.ArrOwn
import Frm.ArrRefuse
import Frm.ArrTraceMore
import Frm.ConBindInst
import Frm.ConDrawnEx
import Frm.ConLive
import Frm.DlListsAt
import Frm.DlListsEx
import Frm.DlVsPairServe
import Frm.DlWitness
import Frm.EvGames
import Frm.EvLatSum
import Frm.EvRfc
import Frm.EvRsaUnits
import Frm.EvRuns
import Frm.GameBudget
import Frm.GameSecPins
import Frm.GatMutDealer
import Frm.GatMutFixed
import Frm.GatMutProdDealer
import Frm.GatServeIdle
import Frm.GatServeProd
import Frm.InvEcdsaRuns
import Frm.InvGroup
import Frm.InvReusePair
import Frm.InvRfc
import Frm.InvVecAll
import Frm.KeyAffRun
import Frm.KeyEcdsaTied
import Frm.KeyPoolReal
import Frm.KeyPoolSlot
import Frm.KeyReshBadSet
import Frm.KeyReshMixed
import Frm.KeyReshMore
import Frm.LateCount
import Frm.LateForge
import Frm.LateSigns
import Frm.LateSumCost
import Frm.LateSumExact
import Frm.LssMutCode
import Frm.LssPoints
import Frm.LssTagServeInst
import Frm.MacMutSum
import Frm.PubOpens
import Frm.RunCount
import Frm.RunLast
import Frm.RunLiveFair
import Frm.RunMutKey
import Frm.RunMute
import Frm.SelDigits
import Frm.SelFinite
import Frm.SelRfc
import Frm.SigPins
import Frm.SigRfc
import Frm.SigRos
import Frm.SigVecBip
import Frm.StdDepth
import Frm.StdGuardInst
import Frm.StdKeyInv
import Frm.StdKeyPreBad
import Frm.SumRunsStd
import Frm.SumSplitGate
import Frm.SumStdEx
import Frm.TestBox
import Frm.TestCost
import Frm.TestFor
import Frm.TestGames
import Frm.TestGuard
import Frm.TestInv
import Frm.TestLive
import Frm.TestProg
import Frm.TestStd
import Frm.TestVer
import Frm.UovField
import Frm.UovRuns
import Frm.UovSpan
/-! Runs, witnesses, counterexamples, counts of calls and values of the games, in the order of the paper and in the form of Claims.lean.
Results in the namespaces Frm.Test and Comp.Tests check the property that their description names on fixed examples. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-! ## Resources and realization (Section 2) -/

-- With a nonempty answer type, a program asking a list of queries in turn and ignoring the answers stays within budget n
-- exactly when the query costs sum to at most n. The same holds for a program flipping a Boolean coin and asking them only on
-- true, if true has positive weight.
/--
info: Frm.Pin.budget_calls {Q A : Type} [Nonempty A] (c : Q → Nat) (l : List Q) (n : Nat) {d : Skel.Dist Bool}
  (hd : d.Supp true) :
  (Skel.Prog.Budget c (Frm.Pin.calls l) n ↔ (List.map c l).sum ≤ n) ∧
    (Skel.Prog.Budget c (Skel.Prog.coin d fun b => if b = true then Frm.Pin.calls l else Skel.Prog.ret ()) n ↔
      (List.map c l).sum ≤ n)
-/
#guard_msgs in #check Frm.Pin.budget_calls
/-- info: 'Frm.Pin.budget_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.budget_calls

-- Take the resource that answers every honest call without changing state, answers n adversary calls and then stops, allowing
-- every call, accepting every answer and charging 1 per adversary call. It does not stop under adversary budget m, by an
-- invariant, exactly when m ≤ n.
/--
info: Comp.countdown_live (n m : Nat) : Comp.Live (Comp.countdown n) Frm.any Frm.anyA Frm.any (fun x => 1) m ↔ m ≤ n
-/
#guard_msgs in #check Comp.countdown_live
/-- info: 'Comp.countdown_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.countdown_live

-- If every path of an oracle program spends at most n in query costs, then running it against any stateful oracle with a cost
-- counter started at m yields, in every outcome of positive probability, a final counter of at most m + n. This is bookkeeping
-- about costs, not a security bound.
/--
info: Skel.Prog.budget_run {Q A α σ : Type} {c : Q → Nat} {T : Skel.Prog Q A α} {n : Nat} (h : Skel.Prog.Budget c T n)
  (st : Skel.Step σ Q A) (s : σ) (m : Nat) (r : α × σ × Nat)
  (hr : (Skel.Prog.run (Skel.Prog.counted c st) T (s, m)).Supp r) : r.snd.snd ≤ m + n
-/
#guard_msgs in #check Skel.Prog.budget_run
/-- info: 'Skel.Prog.budget_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Skel.Prog.budget_run

-- For resources R, R′, budget n and error δ, the budgeted realization bound with adversarial queries costing 0 is equivalent to
-- the unbudgeted one-sided bound R →_δ R′ over all distinguishers, since free queries never bind the budget. Nothing is said
-- about positive query costs.
/--
info: Comp.leB_free {H B A C : Type} (n : Nat) (δ : Rat) (R R' : Comp.Res H B A C) :
  Comp.LeB (fun x => 0) n δ R R' ↔ Comp.Le δ R R'
-/
#guard_msgs in #check Comp.leB_free
/-- info: 'Comp.leB_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.leB_free

-- The resource that stops at once, with no output on either interface, realizes every resource I with error 0 under every
-- simulator. Realization is one-sided and requires nothing about the real system not stopping.
/--
info: Frm.stopped_realizes {H B A C A' C' : Type} (σ : Comp.Simu A' C' A C) (I : Comp.Res H B A C) :
  Comp.Realizes 0 (Frm.stopped H B A' C') σ I
-/
#guard_msgs in #check Frm.stopped_realizes
/-- info: 'Frm.stopped_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.stopped_realizes

-- Expectation, mass, probability, binding, uniform and independent draws have the expected values on small distributions, by
-- evaluation.
/--
info: Comp.Tests.dist_values :
  (Comp.Tests.part.E fun x => if x = true then 5 else 7) = 31 / 6 ∧
    Comp.Tests.part.mass = 5 / 6 ∧
      Comp.Tests.part.Pr id = 1 / 3 ∧
        Comp.Tests.part.Pr not = 1 / 2 ∧
          (Skel.Dist.pure 4).atoms = [(4, 1)] ∧
            Skel.Dist.zero.atoms = [] ∧
              (Skel.Dist.unif [1, 2, 2]).atoms = [(1, 1 / 3), (2, 1 / 3), (2, 1 / 3)] ∧
                (Comp.Tests.part.bind fun b => if b = true then Comp.Tests.part else Skel.Dist.pure b).atoms =
                    [(true, 1 / 9), (false, 1 / 6), (false, 1 / 2)] ∧
                  (Skel.Dist.map not Comp.Tests.part).atoms = [(false, 1 / 3), (true, 1 / 2)] ∧
                    (Skel.iid Comp.Tests.part 2).atoms =
                        [([true, true], 1 / 9), ([true, false], 1 / 6), ([false, true], 1 / 6),
                          ([false, false], 1 / 4)] ∧
                      (Skel.Dist.map (fun e => [e 0, e 1, e 2])
                            (Skel.prodF (fun j => Skel.Dist.unif [j, j + 5]) (fun x => 9) [0, 2])).atoms =
                        [([0, 9, 2], 1 / 4), ([0, 9, 7], 1 / 4), ([5, 9, 2], 1 / 4), ([5, 9, 7], 1 / 4)]
-/
#guard_msgs in #check Comp.Tests.dist_values
/-- info: 'Comp.Tests.dist_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.dist_values

-- Support, equality of distributions, tests and one-sided closeness hold and fail on small distributions as intended; closeness
-- holds with the distance and fails at a smaller error.
/--
info: Comp.Tests.dist_relations :
  (Comp.Tests.part.Supp true ∧ ¬Comp.Tests.null.Supp true ∧ ¬(Skel.Dist.pure true).Supp false) ∧
    (Comp.Tests.null.Eqv Skel.Dist.zero ∧
        ¬Comp.Tests.part.Eqv (Skel.Dist.map not Comp.Tests.part) ∧
          ¬Comp.Tests.part.Eqv Skel.Dist.zero ∧ ¬Skel.Dist.zero.Eqv Comp.Tests.part) ∧
      (Skel.Test Skel.ind ∧
          (¬Skel.Test fun b => if b = true then 3 / 2 else 0) ∧ ¬Skel.Test fun b => if b = true then -1 / 2 else 1) ∧
        Skel.Close 0 Comp.Tests.part Comp.Tests.part ∧
          Skel.Close 0 Skel.Dist.zero Comp.Tests.part ∧
            Skel.Close (1 / 2) Comp.Tests.part (Skel.Dist.pure true) ∧
              ¬Skel.Close (1 / 3) Comp.Tests.part (Skel.Dist.pure true) ∧
                Skel.Close (2 / 3) (Skel.Dist.pure true) Comp.Tests.part ∧
                  ¬Skel.Close (1 / 2) (Skel.Dist.pure true) Comp.Tests.part
-/
#guard_msgs in #check Comp.Tests.dist_relations
/-- info: 'Comp.Tests.dist_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.dist_relations

-- The lazy random oracle, sequencing, wrapping and failure of programs give the expected answers and states, by evaluation.
/--
info: Comp.Tests.programs :
  Comp.Tests.answers { σ := List (Nat × Nat), init := Skel.Dist.pure [], step := Skel.lazy [3, 4] } [0, 1, 0] =
      [([3, 3, 3], 1 / 4), ([3, 4, 3], 1 / 4), ([4, 3, 4], 1 / 4), ([4, 4, 4], 1 / 4)] ∧
    Skel.look [(1, 5), (2, 6), (1, 7)] 1 = some 5 ∧
      Skel.look [(1, 5), (2, 6)] 2 = some 6 ∧
        Skel.look [(1, 5)] 3 = none ∧
          (Skel.Prog.run Comp.Tests.add
                  ((Skel.Prog.coin Comp.Tests.part fun b =>
                        Skel.Prog.ask (if b = true then 1 else 2) Skel.Prog.ret).bind
                    fun a => Skel.Prog.ask 0 fun b => Skel.Prog.ret (a, b))
                  4).atoms =
              [(((4, 5), 5), 1 / 3), (((4, 6), 6), 1 / 2)] ∧
            (Skel.Prog.run Comp.Tests.add
                    (Skel.Prog.via Comp.Tests.twice
                      (Skel.Prog.coin Comp.Tests.part fun b =>
                        Skel.Prog.ask (if b = true then 1 else 2) fun a =>
                          Skel.Prog.ask 0 fun b => Skel.Prog.ret (a, b))
                      1)
                    0).atoms =
                [((((1001, 2033), 3), 4), 1 / 3), ((((1002, 2055), 3), 6), 1 / 2)] ∧
              (Skel.Prog.run Comp.Tests.add ((Comp.call 1).bind fun x => Skel.Prog.fail) 0).atoms = []
-/
#guard_msgs in #check Comp.Tests.programs
/-- info: 'Comp.Tests.programs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.programs

-- A counter alone, under a protocol, under a simulator and beside a second resource gives the expected answers, by evaluation.
/--
info: Comp.Tests.resources :
  Comp.Tests.answers Comp.Tests.count.sys [Sum.inl 3, Sum.inr 2, Sum.inl 0] =
      [([Sum.inl 1, Sum.inr 104, Sum.inl 8], 1 / 2), ([Sum.inl 2, Sum.inr 105, Sum.inl 10], 1 / 2)] ∧
    Comp.Tests.answers (Comp.Tests.proto.on Comp.Tests.count).sys
          [Sum.inl 1, Sum.inr (Sum.inl 5), Sum.inr (Sum.inr 2), Sum.inl 0] =
        [([Sum.inl 1012, Sum.inr (Sum.inl 6), Sum.inr (Sum.inr 109), Sum.inl 4198], 1 / 2),
          ([Sum.inl 1023, Sum.inr (Sum.inl 7), Sum.inr (Sum.inr 110), Sum.inl 4220], 1 / 2)] ∧
      Comp.Tests.answers (Comp.Tests.simu.on Comp.Tests.count).sys [Sum.inr 2, Sum.inl 1, Sum.inr 1] =
          [([Sum.inr 4112, Sum.inl 6, Sum.inr 5177], 1 / 2), ([Sum.inr 4124, Sum.inl 12, Sum.inr 5243], 1 / 2)] ∧
        Comp.Tests.answers (Comp.Tests.count.par Comp.Tests.shaky).sys
            [Sum.inl (Sum.inl 3), Sum.inl (Sum.inr 4), Sum.inr (Sum.inr 5), Sum.inr (Sum.inl 2), Sum.inl (Sum.inr 0),
              Sum.inl (Sum.inl 0)] =
          [([Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 7), Sum.inr (Sum.inr 4), Sum.inr (Sum.inl 104), Sum.inl (Sum.inr 5),
                Sum.inl (Sum.inl 8)],
              1 / 4),
            ([Sum.inl (Sum.inl 2), Sum.inl (Sum.inr 7), Sum.inr (Sum.inr 4), Sum.inr (Sum.inl 105), Sum.inl (Sum.inr 5),
                Sum.inl (Sum.inl 10)],
              1 / 4)]
-/
#guard_msgs in #check Comp.Tests.resources
/-- info: 'Comp.Tests.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.resources

-- Composed, extended and absorbed simulators, protocols and resources give the same answers as the systems that they stand for.
/--
info: Comp.Tests.simulators :
  have two := [Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inl 0];
  have four :=
    [Sum.inr (Sum.inl 2), Sum.inr (Sum.inr 3), Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 4), Sum.inr (Sum.inr 5),
      Sum.inr (Sum.inl 3)];
  have three :=
    [Sum.inl 1, Sum.inr (Sum.inl 5), Sum.inr (Sum.inr 2), Sum.inr (Sum.inr 3), Sum.inl 0, Sum.inr (Sum.inl 1)];
  Comp.Tests.answers ((Comp.Simu.id Nat Nat).on Comp.Tests.count).sys two =
      Comp.Tests.answers Comp.Tests.count.sys two ∧
    Comp.Tests.answers ((Comp.Tests.simu.comp Comp.Tests.simu').on Comp.Tests.count).sys two =
        Comp.Tests.answers (Comp.Tests.simu.on (Comp.Tests.simu'.on Comp.Tests.count)).sys two ∧
      Comp.Tests.answers ((Comp.Tests.simu.left Nat Nat).on (Comp.Tests.count.par Comp.Tests.shaky)).sys four =
          Comp.Tests.answers ((Comp.Tests.simu.on Comp.Tests.count).par Comp.Tests.shaky).sys four ∧
        Comp.Tests.answers ((Comp.Tests.simu.right Nat Nat).on (Comp.Tests.shaky.par Comp.Tests.count)).sys four =
            Comp.Tests.answers (Comp.Tests.shaky.par (Comp.Tests.simu.on Comp.Tests.count)).sys four ∧
          ((Comp.Tests.simu.absorb (Comp.Tests.script two)).out Comp.Tests.count.sys).atoms =
              Comp.Tests.answers (Comp.Tests.simu.on Comp.Tests.count).sys two ∧
            ((Comp.Tests.proto.absorb (Comp.Tests.script three)).out Comp.Tests.count.sys).atoms =
                Comp.Tests.answers (Comp.Tests.proto.on Comp.Tests.count).sys three ∧
              ((Comp.absorbRes Comp.Tests.shaky (Comp.Tests.script four)).out Comp.Tests.count.sys).atoms =
                  Comp.Tests.answers (Comp.Tests.count.par Comp.Tests.shaky).sys four ∧
                ((Comp.absorbRes' Comp.Tests.shaky (Comp.Tests.script four)).out Comp.Tests.count.sys).atoms =
                  Comp.Tests.answers (Comp.Tests.shaky.par Comp.Tests.count).sys four
-/
#guard_msgs in #check Comp.Tests.simulators
/-- info: 'Comp.Tests.simulators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.simulators

-- Realization fails if the ideal system stops more often, answers honest calls otherwise or has a simulator that answers
-- otherwise.
/--
info: Comp.Tests.realizes_sides :
  ¬Comp.Realizes (1 / 3) { σ := Nat, init := Skel.Dist.pure 7, hon := Comp.Tests.add, adv := Comp.Tests.add }
        (Comp.Simu.id Nat Nat) Comp.Tests.shaky ∧
    ¬Comp.Realizes (1 / 2) Comp.Tests.shaky (Comp.Simu.id Nat Nat) Comp.Tests.count ∧
      ¬Comp.Realizes (1 / 3) Comp.Tests.shaky Comp.Tests.simu Comp.Tests.shaky ∧
        Comp.Le 0 Comp.Tests.count Comp.Tests.count
-/
#guard_msgs in #check Comp.Tests.realizes_sides
/-- info: 'Comp.Tests.realizes_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.realizes_sides

-- A budget covers the most expensive path of positive probability, and the cost of a simulator covers all of its calls.
/--
info: Comp.Tests.budgets :
  have T :=
    Skel.Prog.ask 2 fun a =>
      Skel.Prog.coin Comp.Tests.part fun b =>
        if (a && b) = true then Skel.Prog.ask 3 fun x => Skel.Prog.ret () else Skel.Prog.ret ();
  (Skel.Prog.Budget id T 5 ∧
      ¬Skel.Prog.Budget id T 4 ∧
        ¬Skel.Prog.Budget id T 1 ∧ Skel.Prog.Budget id (Skel.Prog.coin Comp.Tests.null fun x => T) 0) ∧
    Comp.Tests.simu.Cost (fun a => 2 * a + 1) id ∧ ¬Comp.Tests.simu.Cost (fun a => 2 * a) id
-/
#guard_msgs in #check Comp.Tests.budgets
/-- info: 'Comp.Tests.budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.budgets

-- Each clause in the definitions of programs and resources that do not stop, apart from monotonicity of the invariant, refuses
-- a system that the other clauses admit.
/--
info: Comp.Tests.liveness :
  have T := Skel.Prog.ask 2 fun a => Skel.Prog.coin (Skel.Dist.pure 1) fun b => Skel.Prog.ret (a + b);
  ((Comp.Tot (fun x => x = 2) (fun q a => a = q + 1) T fun x => x = 4) ∧
      (¬Comp.Tot (fun x => x = 3) (fun q a => a = q + 1) T fun x => x = 4) ∧
        (¬Comp.Tot (fun x => x = 2) (fun q a => a ≤ q + 1) T fun x => x = 4) ∧
          ¬Comp.Tot (fun x => x = 2) (fun x1 x2 => x1 = x2) (Skel.Prog.coin Comp.Tests.part fun x => Skel.Prog.ret 0)
              fun x => True) ∧
    (Comp.sides (fun x1 x2 => x1 = x2) (fun x1 x2 => x1 < x2) (Sum.inl 1) (Sum.inl 1) ∧
        Comp.sides (fun x1 x2 => x1 = x2) (fun x1 x2 => x1 < x2) (Sum.inr 1) (Sum.inr 2) ∧
          ¬Comp.sides (fun x1 x2 => x1 = x2) (fun x1 x2 => x1 < x2) (Sum.inl 1) (Sum.inl 2) ∧
            ¬Comp.sides (fun x1 x2 => x1 = x2) (fun x1 x2 => x1 < x2) (Sum.inr 1) (Sum.inr 1) ∧
              ¬Comp.sides (fun x1 x2 => x1 = x2) (fun x1 x2 => x1 = x2) (Sum.inl 1) (Sum.inr 1)) ∧
      Comp.Live Comp.Tests.capped (fun x => True) (fun h b => b = h + 1) (fun x => True) id 3 ∧
        ¬Comp.Live Comp.Tests.capped (fun x => True) (fun x x_1 => True) (fun x => True) id 4 ∧
          ¬Comp.Live Comp.Tests.capped (fun x => True) (fun x x_1 => True) (fun x => x = 2) (fun x => x - 1) 2 ∧
            ¬Comp.Live Comp.Tests.capped (fun x => x = 0) (fun h b => b = h) (fun x => False) id 0 ∧
              ¬Comp.Live
                    { σ := Bool, init := Comp.Tests.part, hon := fun s h => Skel.Dist.pure (h, s),
                      adv := fun s a => Skel.Dist.pure (a, s) }
                    (fun x => False) (fun x x_1 => True) (fun x => False) id 0 ∧
                ¬Comp.Live
                    { σ := Nat, init := Skel.Dist.pure 0,
                      hon := fun s h => if s = 0 then Skel.Dist.pure (h, 1) else Skel.Dist.zero, adv := Comp.Tests.add }
                    (fun x => True) (fun x x_1 => True) (fun x => False) id 0
-/
#guard_msgs in #check Comp.Tests.liveness
/-- info: 'Comp.Tests.liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Tests.liveness

-- In the resource for openings a record keeps the data of its first read, and a party that does not hold it reads nothing.
/--
info: Frm.Test.box_reads :
  Frm.Test.Says ((Frm.box Frm.Test.par).on Frm.Test.drift)
    [Frm.Test.hon (Frm.BH.info 1 1) (Frm.BB.pub none), Frm.Test.hon (Frm.BH.info 2 1) (Frm.BB.pub (some 2)),
      Frm.Test.hon (Frm.BH.info 3 1) (Frm.BB.pub (some 2)), Frm.Test.hon (Frm.BH.info 3 2) (Frm.BB.pub (some 5)),
      Frm.Test.hon (Frm.BH.info 1 1) (Frm.BB.pub none), Frm.Test.adv (Sum.inr ()) (Sum.inr 5)]
-/
#guard_msgs in #check Frm.Test.box_reads
/-- info: 'Frm.Test.box_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.box_reads

-- The resource for openings refuses each kind of inadmissible request and logs none of them.
/--
info: Frm.Test.box_refuses :
  Frm.Test.Says ((Frm.box Frm.Test.par).on Frm.Test.drift)
    [Frm.Test.hon (Frm.BH.opn 9 (Frm.Test.req 0 [3, 4, 9] [1])) (Frm.BB.bit false),
      Frm.Test.hon (Frm.BH.opn 5 (Frm.Test.req 0 [3, 4, 9] [1])) (Frm.BB.bit false),
      Frm.Test.hon (Frm.BH.opn 3 (Frm.Test.req 0 [3, 4] [1])) (Frm.BB.bit false),
      Frm.Test.hon (Frm.BH.opn 3 (Frm.Test.req 0 [3, 4, 9] [0, 1, 2])) (Frm.BB.bit false),
      Frm.Test.hon (Frm.BH.opn 2 (Frm.Test.req 0 [2, 4, 9] [1, 2])) (Frm.BB.bit false),
      Frm.Test.hon (Frm.BH.opn 2 (Frm.Test.req 0 [2, 4, 9] [2, 1])) (Frm.BB.bit false),
      Frm.Test.adv (Sum.inl Frm.BN.log) (Sum.inl (Frm.BD.log [])), Frm.Test.adv (Sum.inr ()) (Sum.inr 3),
      Frm.Test.hon (Frm.BH.info 3 1) (Frm.BB.pub (some 1))]
-/
#guard_msgs in #check Frm.Test.box_refuses
/-- info: 'Frm.Test.box_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.box_refuses

-- The adversary sees a value at the first request, and a party gets it only after all honest members have asked and the
-- adversary allows it.
/--
info: Frm.Test.box_opens :
  have r := Frm.Test.req 0 [3, 4, 9] [1, 2];
  have r' := Frm.Test.req 1 [3, 4, 9] [1];
  Frm.Test.Says ((Frm.box Frm.Test.par).on Frm.Test.drift)
    [Frm.Test.hon (Frm.BH.opn 3 r') (Frm.BB.bit true),
      Frm.Test.adv (Sum.inl Frm.BN.log) (Sum.inl (Frm.BD.log [(3, r', 7710)])),
      Frm.Test.hon (Frm.BH.opn 4 r) (Frm.BB.bit true), Frm.Test.hon (Frm.BH.get 4 r) (Frm.BB.val none),
      Frm.Test.adv (Sum.inl (Frm.BN.allow 4 r)) (Sum.inl (Frm.BD.bit false)),
      Frm.Test.hon (Frm.BH.get 4 r) (Frm.BB.val none), Frm.Test.hon (Frm.BH.opn 3 r) (Frm.BB.bit true),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val none),
      Frm.Test.adv (Sum.inl (Frm.BN.allow 9 r)) (Sum.inl (Frm.BD.bit false)),
      Frm.Test.adv (Sum.inl (Frm.BN.allow 3 r)) (Sum.inl (Frm.BD.bit true)),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val (some 2210)), Frm.Test.hon (Frm.BH.get 4 r) (Frm.BB.val none),
      Frm.Test.adv (Sum.inl (Frm.BN.allow 4 r)) (Sum.inl (Frm.BD.bit true)),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val (some 2210)), Frm.Test.hon (Frm.BH.get 3 r') (Frm.BB.val none),
      Frm.Test.adv (Sum.inl Frm.BN.log) (Sum.inl (Frm.BD.log [(3, r, 2210), (4, r, 2210), (3, r', 7710)]))]
-/
#guard_msgs in #check Frm.Test.box_opens
/-- info: 'Frm.Test.box_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.box_opens

-- Both interfaces of the random oracle share one table.
/--
info: Frm.Test.oracle_shared (G : List (Nat ⊕ Nat) → Rat) :
  ((Comp.Tests.script [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]).out (Frm.oracle [3, 4]).sys).E G =
    (Skel.Dist.unif [3, 4]).E fun a => (Skel.Dist.unif [3, 4]).E fun b => G [Sum.inl a, Sum.inr a, Sum.inr b, Sum.inl b]
-/
#guard_msgs in #check Frm.Test.oracle_shared
/-- info: 'Frm.Test.oracle_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.oracle_shared

-- The premise that maps read only the records named holds for a map that does so and fails for one that does not.
/--
info: Frm.Test.reads_sides :
  { cor := fun x => false, Q := fun x => True, adm := fun G φ => G = [1] ∧ φ = fun x => x 1, x0 := 0 }.Reads ∧
    ¬{ cor := fun x => false, Q := fun x => True, adm := fun G φ => G = [1] ∧ φ = fun x => x 2, x0 := 0 }.Reads ∧
      (Frm.Rd [1] fun v => v 1) ∧ ¬Frm.Rd [1] fun v => v 2
-/
#guard_msgs in #check Frm.Test.reads_sides
/-- info: 'Frm.Test.reads_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.reads_sides

-- The condition on linear maps holds for a linear map of the records named, and fails for one that reads another record, for an
-- affine and for a quadratic map.
/--
info: Frm.Test.lin_sides :
  (Frm.Lin Int [1, 2] fun v => v 1 + 2 * v 2) ∧
    (¬Frm.Lin Int [1] fun v => v 1 + 2 * v 2) ∧
      (¬Frm.Lin Int [1] fun v => v 1 + 1) ∧ ¬Frm.Lin Int [1] fun v => v 1 * v 1
-/
#guard_msgs in #check Frm.Test.lin_sides
/-- info: 'Frm.Test.lin_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.lin_sides

/-! ## Error against one distinguisher (Section 2) -/

-- Take a uniform bit b read by honest parties, where the adversary may guess a uniform password k ∈ K and learns b on a correct
-- guess. Against each distinguisher making at most q guesses, with honest reads free, this resource realizes the unchecked bit
-- with error q/|K|, via the simulator rejecting every guess.
/--
info: Comp.Pw.locked_at (K : Type) [Arith.FinT K] {D : Skel.Prog (Unit ⊕ K) (Bool ⊕ Option Bool) Bool} {q : Nat}
  (h : Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) D q) :
  Comp.RealizesAt D (↑q * (1 / ↑(Arith.card K))) (Comp.Pw.locked K) (Comp.Pw.refuse K) Comp.Pw.plain
-/
#guard_msgs in #check Comp.Pw.locked_at
/-- info: 'Comp.Pw.locked_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Pw.locked_at

-- For resources R, R′ and any cost of adversarial calls, R is one-sidedly within δ of R′, with [0,1]-valued tests, for all
-- distinguishers whose adversarial calls cost at most n exactly when Pr[D outputs true with R] ≤ Pr[D outputs true with R′] + δ
-- for every such one-bit D. Honest calls are free.
/--
info: Comp.leB_iff {H B A C : Type} {δ : Rat} {c : A → Nat} {n : Nat} {R R' : Comp.Res H B A C} :
  Comp.LeB c n δ R R' ↔
    ∀ (D : Skel.Prog (H ⊕ A) (B ⊕ C) Bool), Skel.Prog.Budget (Comp.advCost H c) D n → Frm.Ev.pr R D ≤ Frm.Ev.pr R' D + δ
-/
#guard_msgs in #check Comp.leB_iff
/-- info: 'Comp.leB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.leB_iff

-- For any source S, F_open[S] with a back door realizes F_open[S] with error q/|K| against each distinguisher running the
-- program with a lazily sampled H and trying at most q passwords. The back door is a uniform password in finite K whose correct
-- guess reveals any function of the whole state; the simulator answers every guess with nothing.
/--
info: Frm.door_at {Pt Pb In Sl X O HX HY A C Z : Type} (K : Type) [Arith.FinT K] (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (uY : List HY) (B : Frm.BoxPar Pt X O) (S : Frm.Src Pt Pb X A C) (z : ((Frm.box B).on S).σ → Z)
  {q : Nat}
  {D :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ K) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ Option Z) ⊕ HY) Bool}
  (b :
    Skel.Prog.Budget
      (Comp.advCost (Frm.SH Pt In HX) (Sum.elim (fun x => 0) (Sum.elim (Sum.elim (fun x => 0) fun x => 1) fun x => 0)))
      D q) :
  Comp.RealizesAt (Frm.toLayer Γ P uY D) (↑q * (1 / ↑(Arith.card K))) (Comp.Pw.door K ((Frm.box B).on S) z)
    (Comp.Pw.shut K (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) Z) ((Frm.box B).on S)
-/
#guard_msgs in #check Frm.door_at
/-- info: 'Frm.door_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.door_at

-- The same layer has the error q/|K| against the forgery game and against the game of any level, with the parties and H inside,
-- of an adversary that tries at most q passwords.
/--
info: Frm.door_games {Pt Pb In Sl X O Out HX HY A C Z : Type} (K : Type) [Arith.FinT K] (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (uY : List HY) (B : Frm.BoxPar Pt X O) (S : Frm.Src Pt Pb X A C) (z : ((Frm.box B).on S).σ → Z)
  (once : Bool) (tf : List (Frm.Appr Pt In) → In → Prop) (vf : Pb → In → Out → Skel.Prog HX HY Bool) {q : Nat}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ K) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ Option Z) ⊕ HY) (Pt × In × Out)}
  (b :
    Skel.Prog.Budget
      (Comp.advCost (Frm.SH Pt In HX) (Sum.elim (fun x => 0) (Sum.elim (Sum.elim (fun x => 0) fun x => 1) fun x => 0)))
      T q)
  (G :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ K) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ Option Z) ⊕ HY) Bool) :
  G ∈ [Frm.game P once vf T, (Skel.Prog.via Frm.note T []).bind (Frm.Ev.lastTf tf vf)] →
    Comp.RealizesAt (Frm.toLayer Γ P uY G) (↑q * (1 / ↑(Arith.card K))) (Comp.Pw.door K ((Frm.box B).on S) z)
      (Comp.Pw.shut K (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) Z) ((Frm.box B).on S)
-/
#guard_msgs in #check Frm.door_games
/-- info: 'Frm.door_games' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.door_games

-- For resources whose adversarial answer turns true from call n+1 on or never, with a fixed honest bit, each adversarial call
-- costing 1 and honest calls free: they are 0-close within budget n but not δ-close within n+1, and differing honest bits are
-- not δ-close within budget 0, for every δ < 1.
/--
info: Comp.leB_exact (n : Nat) {δ : Rat} (hδ : δ < 1) :
  Comp.LeB (fun x => 1) n 0 (Comp.gate false (some n)) (Comp.gate false none) ∧
    ¬Comp.LeB (fun x => 1) (n + 1) δ (Comp.gate false (some n)) (Comp.gate false none) ∧
      ¬Comp.LeB (fun x => 1) 0 δ (Comp.gate true none) (Comp.gate false none)
-/
#guard_msgs in #check Comp.leB_exact
/-- info: 'Comp.leB_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.leB_exact

-- A resource tells the adversary whether more than n honest calls were made, and another always answers no. They are 0-close
-- for distinguishers with at most n honest calls, but not δ-close within a budget of one adversarial call, for every δ < 1.
/--
info: Comp.leB_honest (n : Nat) {δ : Rat} (hδ : δ < 1) :
  (∀ (α : Type) (T : Skel.Prog (Unit ⊕ Unit) (Unit ⊕ Bool) α),
      Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) T n →
        Skel.Close 0 (T.out (Comp.worn (some n)).sys) (T.out (Comp.worn none).sys)) ∧
    ¬Comp.LeB (fun x => 1) 1 δ (Comp.worn (some n)) (Comp.worn none)
-/
#guard_msgs in #check Comp.leB_honest
/-- info: 'Comp.leB_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.leB_honest

-- In the bound that counts honest requests, a request and an activation cost 1 each, reading a value costs 0, and a call at the
-- adversary's interface of the layer has its given cost.
/--
info: Frm.request_costs {Pt In Sl X O HX A : Type} (c : A → Nat) (i : Pt) (r : Frm.Req Pt (Frm.Lab Sl In) X O)
  (x : Frm.Act Sl In) (a : A) :
  Frm.reqCost c (Sum.inl (Frm.BH.opn i r)) = 1 ∧
    Frm.reqCost c (Sum.inl (Frm.BH.get i r)) = 0 ∧
      Frm.actCost c (Sum.inr (Sum.inl (i, x))) = 1 ∧ Frm.actCost c (Sum.inr (Sum.inr (Sum.inl a))) = c a
-/
#guard_msgs in #check Frm.request_costs
/-- info: 'Frm.request_costs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.request_costs

-- A simulator making, per call, j calls of H, k Binds and l Opens, charged h, b and o each, stays within budget n exactly when
-- jh + kb + lo ≤ n. A program whose every step makes k calls of H makes at most L calls per step exactly when k ≤ L.
/--
info: Frm.costs_count {Pt Pb In Sl X O HX HY A C : Type} (h b o : Nat) (c : A → Nat) (x : HX) (a : Sl) (m : In) (p : List Pb)
  (j k l n : Nat) :
  ((Frm.caller
            (fun x_1 =>
              List.replicate j (Sum.inr (Sum.inr x)) ++ List.replicate k (Sum.inl (Frm.EA.bind a m)) ++
                List.replicate l (Sum.inl (Frm.EA.opn a m)))
            ()).Cost
        (fun x => n) (Frm.iCost h b o c) ↔
      j * h + k * b + l * o ≤ n) ∧
    ∀ (Γ : Frm.Prg Pt Pb In Sl X O HX HY),
      Nonempty HY →
        ∀ (v : Option ((Nat → X) → O)) (L : Nat),
          (Γ.next = fun x_2 x_3 x_4 x_5 => Frm.hashes x v k) → (Γ.Calls L ↔ k ≤ L)
-/
#guard_msgs in #check Frm.costs_count
/-- info: 'Frm.costs_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.costs_count

-- For resources R, R′ with the same interfaces, adversarial query cost c and budget n, R realizes R′ with error δ against every
-- distinguisher whose adversarial queries cost at most n on every path, honest queries free, exactly when R realizes R′ with
-- error δ outright once R alone stops at the first over-budget query.
/--
info: Comp.leB_capped {H B A C : Type} {δ : Rat} {n : Nat} {c : A → Nat} {R R' : Comp.Res H B A C} :
  Comp.LeB c n δ R R' ↔ Comp.Le δ (Comp.capped c n R) R'
-/
#guard_msgs in #check Comp.leB_capped
/-- info: 'Comp.leB_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.leB_capped

-- For the delivery meters of MAC openings, verified sums and tagged openings, a program making a list of adversary delivery
-- calls in sequence, ignoring the answers, stays within budget n exactly when the list has at most n entries. Each delivery
-- costs one unit; honest calls of H cost nothing.
/--
info: Frm.deliveries_count {Pt L X O R T H A Z : Type} [Nonempty Z] {lam : Nat} (n : Nat) :
  (∀ (l : List (Frm.Mac.Dlv Pt R L X O)),
      Skel.Prog.Budget (Comp.advCost H Frm.Mac.deliveries) (Frm.Lss.calls (List.map (fun q => Sum.inr (Sum.inl q)) l))
          n ↔
        l.length ≤ n) ∧
    (∀ (l : List (Pt × Frm.Req Pt L X O × O × (Fin lam → O))),
        Skel.Prog.Budget (Comp.advCost H Frm.Mac.Vs.deliveries)
            (Frm.Lss.calls (List.map (fun q => Sum.inr (Sum.inl (Sum.inl q))) l)) n ↔
          l.length ≤ n) ∧
      ∀ (l : List (Frm.Lss.Dlv Pt R L X O × (Pt → Nat × T))),
        Skel.Prog.Budget (Comp.advCost H ((Frm.Tag.openShape Pt R L X O).cost A))
            (Frm.Lss.calls (List.map (fun q => Sum.inr (Sum.inl q)) l)) n ↔
          l.length ≤ n
-/
#guard_msgs in #check Frm.deliveries_count
/-- info: 'Frm.deliveries_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.deliveries_count

-- Without a bound on the number of guesses, the resource fails to realize the unchecked bit with small error. It reveals a
-- uniform bit b to honest parties and releases b to an adversary that guesses a uniform password in a nonempty finite K. Every
-- simulator has statistical error at least 1/2.
/--
info: Comp.Pw.locked_not (K : Type) [Arith.FinT K] [Nonempty K] {δ : Rat} (σ : Comp.Simu K (Option Bool) Empty Empty)
  (h : Comp.Realizes δ (Comp.Pw.locked K) σ Comp.Pw.plain) : 1 / 2 ≤ δ
-/
#guard_msgs in #check Comp.Pw.locked_not
/-- info: 'Comp.Pw.locked_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Pw.locked_not

-- A resource holds a uniform bit b and a uniform key k from a finite nonempty K, gives b to honest queries, and gives b for a
-- guess w only when w = k. Against distinguishers making at most q guesses, honest queries free, it realizes a plain uniform
-- bit with error q/|K| via a simulator refusing every guess. With |K| guesses, every simulator has error at least 1/2.
/--
info: Comp.Pw.budget_counts (K : Type) [Arith.FinT K] [Nonempty K] :
  (∀ (q : Nat),
      Comp.LeB (fun x => 1) q (↑q * (1 / ↑(Arith.card K))) (Comp.Pw.locked K) ((Comp.Pw.refuse K).on Comp.Pw.plain)) ∧
    ∀ (σ : Comp.Simu K (Option Bool) Empty Empty) (δ : Rat),
      Comp.LeB (fun x => 1) (Arith.univ K).length δ (Comp.Pw.locked K) (σ.on Comp.Pw.plain) → 1 / 2 ≤ δ
-/
#guard_msgs in #check Comp.Pw.budget_counts
/-- info: 'Comp.Pw.budget_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Pw.budget_counts

-- The error against one distinguisher is one-sided, is attained and depends on the simulator.
/--
info: Frm.Test.realizesAt_sides :
  have D := Skel.Prog.ask (Sum.inl 0) fun a => Skel.Prog.ret (a == Sum.inl 1);
  Comp.RealizesAt D (1 / 2) Comp.Tests.count Comp.Tests.simu Comp.Tests.shaky ∧
    ¬Comp.RealizesAt D (1 / 3) Comp.Tests.count Comp.Tests.simu Comp.Tests.shaky ∧
      Comp.RealizesAt D 0 Comp.Tests.shaky Comp.Tests.simu Comp.Tests.count ∧
        Comp.RealizesAt (Skel.Prog.ask (Sum.inr 0) fun a => Skel.Prog.ret (a == Sum.inr 7)) 0 Comp.Tests.shaky
            (Comp.Simu.id Nat Nat) Comp.Tests.shaky ∧
          ¬Comp.RealizesAt (Skel.Prog.ask (Sum.inr 0) fun a => Skel.Prog.ret (a == Sum.inr 7)) (1 / 3) Comp.Tests.shaky
              Comp.Tests.simu Comp.Tests.shaky
-/
#guard_msgs in #check Frm.Test.realizesAt_sides
/-- info: 'Frm.Test.realizesAt_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.realizesAt_sides

/-! ## Allowed sets and approvals (Section 2) -/

-- If fewer than T parties are corrupt (|Cs| < T), then on the empty approval log the trivial-forgery events of TS-UF-0, TS-UF-1
-- and TS-UF-4 for threshold T all fail, for every input.
/--
info: Frm.Ev.level_empty {Pt In : Type} {Cs : List Pt} {T : Nat} {m : In} (hT : Cs.length < T) :
  ¬Frm.Ev.tf0 Cs [] m ∧ ¬Frm.Ev.tf1 Cs T [] m ∧ ¬Frm.Ev.tf4 Cs T [] m
-/
#guard_msgs in #check Frm.Ev.level_empty
/-- info: 'Frm.Ev.level_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level_empty

-- An input is accepted on the approvals of all honest members of an allowed set, or of one on reusable slots, and on no others.
/--
info: Frm.Test.approvals :
  Frm.honest Frm.Test.pol.cor [3, 9, 4] = [3, 4] ∧
    (Frm.Test.pol.Signed true [(3, 8, none), (4, 8, some [3, 4, 9])] 8 ∧
        ¬Frm.Test.pol.Signed true [(3, 8, none), (4, 8, some [3, 4])] 8 ∧
          ¬Frm.Test.pol.Signed true [(3, 8, none), (4, 6, none), (9, 8, none)] 8) ∧
      Frm.Test.pol.Signed false [(4, 8, none)] 8 ∧
        ¬Frm.Test.pol.Signed false [(9, 8, none), (5, 8, none), (3, 6, none), (4, 8, some [])] 8
-/
#guard_msgs in #check Frm.Test.approvals
/-- info: 'Frm.Test.approvals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.approvals

/-! ## Levels of unforgeability (Section 2) -/

-- Small example with parties 0–3, party 2 corrupt and T = 3, so T − f = 2. With only party 0 approving m for all sets, m has an
-- honest signer but not 2. With party 0 approving m for {0,1,2} and party 1 for {1,2,3}, m has 2 honest signers, but no set W
-- has at least 2 honest members who all approved m for W.
/--
info: Frm.Ev.levels_differ :
  (Frm.Ev.tf0 [2] [(0, (), none)] () ∧ ¬Frm.Ev.tf1 [2] 3 [(0, (), none)] ()) ∧
    Frm.Ev.tf1 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [1, 2, 3])] () ∧
      ¬Frm.Ev.tf4 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [1, 2, 3])] ()
-/
#guard_msgs in #check Frm.Ev.levels_differ
/-- info: 'Frm.Ev.levels_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.levels_differ

-- Small example with corrupt party 2, threshold 3 and set {0,1,2}. Honest parties 0 and 1 approving the same request for this
-- set meet the level-4 condition (2 ≥ 3 − 1). If party 0 approves request false and party 1 approves request true, no request
-- meets it.
/--
info: Frm.Ev.requests_differ :
  Frm.Ev.tf4 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [0, 1, 2])] () ∧
    ¬∃ y, Frm.Ev.tf4 [2] 3 [(0, false, some [0, 1, 2]), (1, true, some [0, 1, 2])] y
-/
#guard_msgs in #check Frm.Ev.requests_differ
/-- info: 'Frm.Ev.requests_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.requests_differ

-- Take the forgery game parametrized by a predicate of trivial forgeries, and let the predicate be acceptance under the corrupt
-- set and allowed sets: approval by all honest members of an allowed set for one-time slots, by one honest member otherwise.
-- This game equals the forgery game for every verifier, resource and adversary.
/--
info: Frm.Ev.forgeTf_signed {Pt Pb In Out HX HY A C : Type} (P : Frm.Pol Pt) (once : Bool)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) (R : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB Pb HY ⊕ C) (Pt × In × Out)) :
  Frm.Ev.forgeTf (P.Signed once) vf R T = Frm.forge P once vf R T
-/
#guard_msgs in #check Frm.Ev.forgeTf_signed
/-- info: 'Frm.Ev.forgeTf_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.forgeTf_signed

-- With one corrupt party and threshold 3, the three levels need one signer, two signers, and two signers that name one set.
/--
info: Frm.Test.level_values :
  ((Frm.Ev.thr [9] 3).cor 9 = true ∧
      ¬(Frm.Ev.thr [9] 3).cor 3 = true ∧
        (Frm.Ev.thr [9] 3).ok [1, 2, 3] ∧ ¬(Frm.Ev.thr [9] 3).ok [1, 2] ∧ ¬(Frm.Ev.thr [9] 3).ok [1, 2, 2]) ∧
    (Frm.Ev.tf0 [9] [(3, 8, none)] 8 ∧ ¬Frm.Ev.tf0 [9] [(9, 8, none), (3, 6, none)] 8) ∧
      (Frm.Ev.tf1 [9] 3 [(3, 8, none), (4, 8, some [])] 8 ∧
          ¬Frm.Ev.tf1 [9] 3 [(3, 8, none), (3, 8, some []), (9, 8, none), (4, 6, none)] 8) ∧
        (Frm.Ev.tf4 [9] 3 [(3, 8, some [3, 4, 9]), (4, 8, some [3, 4, 9])] 8 ∧
            ¬Frm.Ev.tf4 [9] 3 [(3, 8, some [3, 4, 9]), (4, 8, some [3, 4])] 8 ∧
              ¬Frm.Ev.tf4 [9] 3 [(3, 8, some [3, 3])] 8 ∧ ¬Frm.Ev.tf4 [9] 3 [(3, 8, some [3, 9])] 8) ∧
          Frm.Ev.Free [(3, 8, none)] ∧
            ¬Frm.Ev.Free [(3, 8, none), (3, 8, some [])] ∧
              Frm.Ev.Named [(3, 8, some [])] ∧ ¬Frm.Ev.Named [(3, 8, some []), (3, 8, none)]
-/
#guard_msgs in #check Frm.Test.level_values
/-- info: 'Frm.Test.level_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.level_values

-- Values of the forgery game of level 0 for small adversaries.
/--
info: Frm.Test.forgeTf_values :
  have T := fun i m =>
    Skel.Prog.ask (Sum.inr (Frm.FA.give 3)) fun x =>
      Skel.Prog.ask (Sum.inl (Frm.SH.approve (3, 8, none))) fun x => Skel.Prog.ret (i, m, 5, 2, 7);
  have win := Frm.Ev.forgeTf (Frm.Ev.tf0 [9]) Frm.Test.vf (Frm.Test.alg.res Frm.Test.pol false [7]);
  win (T 3 9) = 1 ∧ win (T 3 8) = 0 ∧ win (T 4 9) = 0 ∧ win (T 3 1) = 0
-/
#guard_msgs in #check Frm.Test.forgeTf_values
/-- info: 'Frm.Test.forgeTf_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.forgeTf_values

/-! ## The realization theorem (Section 3) -/

-- If each map of the program is computed with at most L calls of H, the simulator for Γ over F_open costs on Exec at most L
-- calls of H, one Bind and one Open per party activation. It passes other adversary and H queries on at equal cost and answers
-- F_open's log and allow queries for free. Reading approvals and Load are not counted.
/--
info: Frm.simRun_cost {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (h b o : Nat) (c : A → Nat) :
  (Frm.simRun Γ P B A C).Cost (Sum.elim (fun x => h * L + (b + o)) (Sum.elim (Sum.elim (fun x => 0) c) fun x => h))
    (Frm.iCost h b o c)
-/
#guard_msgs in #check Frm.simRun_cost
/-- info: 'Frm.simRun_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.simRun_cost

-- If the MPC layer answers every honest query, and every adversary query within a budget n, with total probability 1, then Γ
-- over the MPC layer ∥ H does the same under the same budget, with party activations and H calls costing nothing. This says
-- nothing about outputs or about termination of sessions.
/--
info: Frm.scheme_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) {uY : List HY}
  (h : uY ≠ []) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C} {okA : A → Prop} {c : A → Nat}
  {n : Nat} (l : Comp.Live R Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.scheme Γ P uY R) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim okA Frm.any))
    (Sum.elim (fun x => 0) (Sum.elim c fun x => 0)) n
-/
#guard_msgs in #check Frm.scheme_live
/-- info: 'Frm.scheme_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.scheme_live

-- If the source does not stop on honest reads, nor on adversary calls passing a filter within a cost budget n, then F_open over
-- it does not stop on honest requests, on network calls (which cost nothing), or on the source's adversary calls under the same
-- filter and budget. This concerns only stopping, not delivery of values.
/--
info: Frm.box_live {Pt Pb X O A C L : Type} (B : Frm.BoxPar Pt X O) {S : Frm.Src Pt Pb X A C} {okA : A → Prop} {c : A → Nat}
  {n : Nat} (l : Comp.Live S Frm.any Frm.anyA okA c n) :
  Comp.Live ((Frm.box B).on S) Frm.any Frm.anyA (Sum.elim Frm.any okA) (Sum.elim (fun x => 0) c) n
-/
#guard_msgs in #check Frm.box_live
/-- info: 'Frm.box_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.box_live

-- For every program and every corrupt set and allowed sets, with H sampled lazily and uniformly from a list, suppose the source
-- does not stop on honest reads or on adversary calls passing a filter within budget n. Then Exec does not stop on honest
-- calls, on Load, Bind, Open, on viewing approvals, on H queries (all costless), or on filtered source calls within n.
/--
info: Frm.ideal_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) {uY : List HY}
  (hY : uY ≠ []) {S : Frm.Src Pt Pb X A C} (x0 : X) {okA : A → Prop} {c : A → Nat} {n : Nat}
  (l : Comp.Live S Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.ideal Γ P x0 uY S) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim okA Frm.any))
    (Sum.elim (fun x => 0) (Sum.elim c fun x => 0)) n
-/
#guard_msgs in #check Frm.ideal_live
/-- info: 'Frm.ideal_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.ideal_live

-- Without the echo, realization fails. Take a one-time slot opening k + m·x over F_open, with x fixed, k uniform in a finite
-- ring K, and an allowed set with two distinct honest members. If one simulator independent of x realizes the ideal execution
-- for every x with error δ, under any corrupt and allowed sets, then δ ≥ 1 − 1/|K|.
/--
info: Frm.Mut.echo_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} {W : List Pt} (P P' : Frm.Pol Pt)
  {i j : Pt} (hW : P.ok W) (hi : i ∈ W) (hj : j ∈ W) (ci : P.cor i = false) (cj : P.cor j = false) (ne : i ≠ j)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ (Frm.BN Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.Mut.scheme' { echo := false } (Frm.Mut.prog true W Frm.Mut.response) P []
          ((Frm.box (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog true W Frm.Mut.response) P' 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.echo_key
/-- info: 'Frm.Mut.echo_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.echo_key

-- If the echo label omits the input, realization fails. Take a one-time slot opening k + m·x over F_open, x fixed, k uniform in
-- a finite ring K, and allowed set {i, j, c} with i ≠ j honest and c corrupt. If one simulator independent of x realizes the
-- ideal execution for every x with error δ, under any corrupt and allowed sets, then δ ≥ 1 − 1/|K|.
/--
info: Frm.Mut.label_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} (P P' : Frm.Pol Pt) {i j c : Pt}
  (hW : P.ok [i, j, c]) (ci : P.cor i = false) (cj : P.cor j = false) (cc : P.cor c = true) (ne : i ≠ j)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ (Frm.BN Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.Mut.scheme' { tag := fun x => 0 } (Frm.Mut.prog true [i, j, c] Frm.Mut.response) P []
          ((Frm.box (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog true [i, j, c] Frm.Mut.response) P' 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.label_key
/-- info: 'Frm.Mut.label_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.label_key

-- If a party may begin a session on a slot again, realization fails. Take a one-time slot opening k + m·x over F_open, x fixed,
-- k uniform in a finite ring K, and allowed set {i, j, c} with i ≠ j honest and c corrupt. If one simulator independent of x
-- realizes the ideal execution for every x with error δ, under any corrupt and allowed sets, then δ ≥ 1 − 1/|K|.
/--
info: Frm.Mut.fresh_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} (P P' : Frm.Pol Pt) {i j c : Pt}
  (hW : P.ok [i, j, c]) (ci : P.cor i = false) (cj : P.cor j = false) (cc : P.cor c = true) (ne : i ≠ j)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ (Frm.BN Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.Mut.scheme' { fresh := false } (Frm.Mut.prog true [i, j, c] Frm.Mut.response) P []
          ((Frm.box (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog true [i, j, c] Frm.Mut.response) P' 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.fresh_key
/-- info: 'Frm.Mut.fresh_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.fresh_key

-- If parties skip testing their own approval, the protocol over the resource for openings does not realize the ideal execution
-- with error below 1 − 1/|K|. This holds for a simulator independent of the key x, on either kind of slot, for a set {i, j, c}
-- with i, j honest and c corrupt whose single map opens x, provided every allowed set has an honest member.
/--
info: Frm.Mut.approval_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} (P : Frm.Pol Pt) {i j c : Pt}
  (hW : P.ok [i, j, c]) (ci : P.cor i = false) (cj : P.cor j = false) (cc : P.cor c = true) (ne : i ≠ j) (once : Bool)
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ (Frm.BN Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.Mut.scheme' { approved := false } (Frm.Mut.prog once [i, j, c] Frm.Mut.plain) P []
          ((Frm.box (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog once [i, j, c] Frm.Mut.plain) P 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.approval_key
/-- info: 'Frm.Mut.approval_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.approval_key

-- Take a resource for openings that delivers a request once the asking party has made it, without waiting for the other honest
-- members. The protocol over it does not realize the ideal execution with error below 1 − 1/|K|, under any acceptance rule, for
-- a simulator independent of the key x, with one-time slots opening k + m·x and an allowed set with two honest members.
/--
info: Frm.Mut.agreement_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} {W : List Pt} (P P' : Frm.Pol Pt)
  {i j : Pt} (hW : P.ok W) (hi : i ∈ W) (hj : j ∈ W) (ci : P.cor i = false) (cj : P.cor j = false) (ne : i ≠ j)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ (Frm.BN Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.scheme (Frm.Mut.prog true W Frm.Mut.response) P []
          ((Frm.Mut.hasty (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog true W Frm.Mut.response) P' 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.agreement_key
/-- info: 'Frm.Mut.agreement_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.agreement_key

-- A run of the ideal execution on a one-time slot: it binds once, to an accepted input, and opens the values in order.
/--
info: Frm.Test.exec_once :
  Frm.Test.Says (Frm.ideal (Frm.Test.prg true) Frm.Test.pol 77 [7] Frm.Test.still)
    [Frm.Test.hon (Frm.SH.key 0) (Frm.SB.key none),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key (some 1)), Frm.Test.hon (Frm.SH.hash 2) (Frm.SB.y 7),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 3 0)) (Sum.inl (Frm.EC.pub (some 1))),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 1 1)) (Sum.inl (Frm.EC.pub none)),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 3 1)) (Sum.inl (Frm.EC.pub (some 2))),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl Frm.EA.appr) (Sum.inl (Frm.EC.appr [(4, 8, none), (3, 8, none)])),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 8)) (Sum.inl (Frm.EC.val none)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 6)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit true)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.approve (3, 6, none)) Frm.SB.unit, Frm.Test.hon (Frm.SH.approve (4, 6, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 6)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 6)) (Sum.inl (Frm.EC.val (some 10))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 6)) (Sum.inl (Frm.EC.val (some 108))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 8)) (Sum.inl (Frm.EC.val (some 128))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 8)) (Sum.inl (Frm.EC.val none)),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 1 8)) (Sum.inl (Frm.EC.val none)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 1 8)) (Sum.inl (Frm.EC.bit false))]
-/
#guard_msgs in #check Frm.Test.exec_once
/-- info: 'Frm.Test.exec_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.exec_once

-- A run of the ideal execution on a reusable slot: it binds only if one honest party holds all records, and serves each
-- accepted input.
/--
info: Frm.Test.exec_many :
  Frm.Test.Says (Frm.ideal (Frm.Test.prg false) Frm.Test.pol 77 [7] Frm.Test.still)
    [Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl (Frm.EA.hold 9 0)) (Sum.inl (Frm.EC.pub (some 1))),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 9 3)) (Sum.inl (Frm.EC.pub (some 4))),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 3 0)) (Sum.inl (Frm.EC.pub (some 1))),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 3 3)) (Sum.inl (Frm.EC.pub none)),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 4 3)) (Sum.inl (Frm.EC.pub (some 4))),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.key 4) (Frm.SB.key (some 1)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 8)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 4 0)) (Sum.inl (Frm.EC.pub (some 1))),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 8)) (Sum.inl (Frm.EC.bit true)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 6)) (Sum.inl (Frm.EC.bit false)),
      Frm.Test.hon (Frm.SH.approve (3, 6, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl (Frm.EA.opn 3 6)) (Sum.inl (Frm.EC.val none)),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 3 6)) (Sum.inl (Frm.EC.bit true)),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 3 6)) (Sum.inl (Frm.EC.val (some 10))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 3 8)) (Sum.inl (Frm.EC.val (some 10))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 3 6)) (Sum.inl (Frm.EC.val (some 126))),
      Frm.Test.adv (Sum.inl (Frm.EA.opn 3 8)) (Sum.inl (Frm.EC.val (some 128))),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 6 0)) (Sum.inl (Frm.EC.pub (some 1))),
      Frm.Test.adv (Sum.inl (Frm.EA.hold 6 5)) (Sum.inl (Frm.EC.pub (some 6))),
      Frm.Test.adv (Sum.inl (Frm.EA.bind 5 8)) (Sum.inl (Frm.EC.bit false))]
-/
#guard_msgs in #check Frm.Test.exec_many
/-- info: 'Frm.Test.exec_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.exec_many

-- A party begins a session only if it is honest, belongs to the allowed set of the slot, holds the records and approved the
-- input.
/--
info: Frm.Test.run_refuses :
  Frm.Test.Says (Frm.scheme (Frm.Test.prg true) Frm.Test.pol [7] ((Frm.box Frm.Test.par).on Frm.Test.still))
      [Frm.Test.hon (Frm.SH.key 0) (Frm.SB.key none), Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key (some 1)),
        Frm.Test.hon (Frm.SH.hash 2) (Frm.SB.y 7), Frm.Test.wake 3 (Frm.Act.begin 1 8),
        Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
        Frm.Test.hon (Frm.SH.approve (3, 8, some [3, 4])) Frm.SB.unit,
        Frm.Test.hon (Frm.SH.approve (3, 6, none)) Frm.SB.unit, Frm.Test.wake 3 (Frm.Act.begin 1 8),
        Frm.Test.hon (Frm.SH.approve (9, 8, none)) Frm.SB.unit, Frm.Test.wake 9 (Frm.Act.begin 1 8),
        Frm.Test.hon (Frm.SH.approve (6, 8, none)) Frm.SB.unit, Frm.Test.wake 6 (Frm.Act.begin 1 8),
        Frm.Test.wake 6 (Frm.Act.begin 5 8), Frm.Test.wake 4 (Frm.Act.begin 2 8), Frm.Test.wake 4 (Frm.Act.begin 4 8),
        Frm.Test.logs [], Frm.Test.wake 4 (Frm.Act.begin 1 8), Frm.Test.logs [(4, Frm.Test.r0 8, 55)]] ∧
    Frm.Test.Says (Frm.scheme (Frm.Test.prg true) Frm.Test.pol [7] Frm.Test.spy)
      [Frm.Test.hon (Frm.SH.approve (9, 8, none)) Frm.SB.unit,
        Frm.Test.adv (Sum.inl (9, Frm.Act.begin 1 8)) (Sum.inl ()),
        Frm.Test.hon (Frm.SH.approve (6, 8, none)) Frm.SB.unit,
        Frm.Test.adv (Sum.inl (6, Frm.Act.begin 1 8)) (Sum.inl ()),
        Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
        Frm.Test.adv (Sum.inl (4, Frm.Act.begin 2 8)) (Sum.inl ()),
        Frm.Test.adv (Sum.inl (4, Frm.Act.begin 1 8)) (Sum.inl ()),
        Frm.Test.adv (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl [4]))]
-/
#guard_msgs in #check Frm.Test.run_refuses
/-- info: 'Frm.Test.run_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.run_refuses

-- A run of the protocol on a one-time slot: the echo comes first, each step waits for its delivery, and no second input is
-- begun.
/--
info: Frm.Test.run_once :
  Frm.Test.Says (Frm.scheme (Frm.Test.prg true) Frm.Test.pol [7] ((Frm.box Frm.Test.par).on Frm.Test.still))
    [Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit, Frm.Test.hon (Frm.SH.approve (3, 6, none)) Frm.SB.unit,
      Frm.Test.hon (Frm.SH.approve (4, 8, some [3, 4, 9])) Frm.SB.unit, Frm.Test.wake 3 (Frm.Act.begin 1 8),
      Frm.Test.wake 3 (Frm.Act.begin 1 6), Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 4 (Frm.Act.begin 1 8),
      Frm.Test.logs [(4, Frm.Test.r0 8, 55), (3, Frm.Test.r0 8, 55)], Frm.Test.lets 3 (Frm.Test.r0 8),
      Frm.Test.lets 4 (Frm.Test.r0 8), Frm.Test.wake 3 (Frm.Act.next 1 6), Frm.Test.wake 3 (Frm.Act.begin 1 8),
      Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 4 (Frm.Act.next 1 8),
      Frm.Test.logs [(4, Frm.Test.r1 8, 10), (3, Frm.Test.r1 8, 10), (4, Frm.Test.r0 8, 55), (3, Frm.Test.r0 8, 55)],
      Frm.Test.lets 3 (Frm.Test.r1 8), Frm.Test.lets 4 (Frm.Test.r1 8), Frm.Test.wake 3 (Frm.Act.next 1 8),
      Frm.Test.wake 4 (Frm.Act.next 1 8), Frm.Test.lets 3 (Frm.Test.r2 8), Frm.Test.lets 4 (Frm.Test.r2 8),
      Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 4 (Frm.Act.next 1 8), Frm.Test.lets 3 Frm.Test.r3,
      Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 3 (Frm.Act.begin 1 6),
      Frm.Test.logs
        [(4, Frm.Test.r3, 128), (3, Frm.Test.r3, 128), (4, Frm.Test.r2 8, 108), (3, Frm.Test.r2 8, 108),
          (4, Frm.Test.r1 8, 10), (3, Frm.Test.r1 8, 10), (4, Frm.Test.r0 8, 55), (3, Frm.Test.r0 8, 55)]]
-/
#guard_msgs in #check Frm.Test.run_once
/-- info: 'Frm.Test.run_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.run_once

-- A run of the protocol on a reusable slot: there is no echo, and each input has its own session.
/--
info: Frm.Test.run_many :
  Frm.Test.Says (Frm.scheme (Frm.Test.prg false) Frm.Test.pol [7] ((Frm.box Frm.Test.par).on Frm.Test.still))
    [Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit, Frm.Test.hon (Frm.SH.approve (3, 6, none)) Frm.SB.unit,
      Frm.Test.hon (Frm.SH.approve (4, 6, none)) Frm.SB.unit, Frm.Test.wake 3 (Frm.Act.begin 1 8),
      Frm.Test.wake 3 (Frm.Act.begin 1 6), Frm.Test.wake 3 (Frm.Act.begin 1 6), Frm.Test.wake 4 (Frm.Act.begin 1 6),
      Frm.Test.lets 3 (Frm.Test.r1 6), Frm.Test.wake 3 (Frm.Act.next 1 8), Frm.Test.wake 3 (Frm.Act.next 1 6),
      Frm.Test.logs [(3, Frm.Test.r2 6, 106), (4, Frm.Test.r1 6, 10), (3, Frm.Test.r1 6, 10), (3, Frm.Test.r1 8, 10)]]
-/
#guard_msgs in #check Frm.Test.run_many
/-- info: 'Frm.Test.run_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.run_many

-- Honest callers, the adversary and the program call the same H, in the ideal execution and in the protocol.
/--
info: Frm.Test.run_hash :
  (∀ (G : List (Frm.SB Nat Nat ⊕ Frm.EC Nat Nat Nat Nat ⊕ Nat ⊕ Nat) → Rat),
      ((Comp.Tests.script
                  [Sum.inl (Frm.SH.approve (3, 8, none)), Sum.inr (Sum.inl (Frm.EA.hold 3 0)),
                    Sum.inr (Sum.inl (Frm.EA.hold 3 1)), Sum.inr (Sum.inl (Frm.EA.bind 1 8)), Sum.inl (Frm.SH.hash 9),
                    Sum.inr (Sum.inl (Frm.EA.opn 1 8)), Sum.inl (Frm.SH.hash 8), Sum.inr (Sum.inr (Sum.inr 9))]).out
              (Frm.ideal (Frm.Test.prg false) Frm.Test.pol 77 [3, 4] Frm.Test.still).sys).E
          G =
        (Skel.Dist.unif [3, 4]).E fun a =>
          (Skel.Dist.unif [3, 4]).E fun b =>
            G
              [Sum.inl Frm.SB.unit, Sum.inr (Sum.inl (Frm.EC.pub (some 1))), Sum.inr (Sum.inl (Frm.EC.pub (some 2))),
                Sum.inr (Sum.inl (Frm.EC.bit true)), Sum.inl (Frm.SB.y a),
                Sum.inr (Sum.inl (Frm.EC.val (some (3 + b)))), Sum.inl (Frm.SB.y b), Sum.inr (Sum.inr (Sum.inr a))]) ∧
    ∀ (G : List (Frm.SB Nat Nat ⊕ Unit ⊕ (Frm.BD Nat (Frm.Lab Nat Nat) Nat Nat ⊕ Nat) ⊕ Nat) → Rat),
      ((Comp.Tests.script
                  [Sum.inl (Frm.SH.approve (3, 8, none)), Sum.inl (Frm.SH.hash 9),
                    Sum.inr (Sum.inl (3, Frm.Act.begin 1 8)), Sum.inl (Frm.SH.hash 8), Sum.inr (Sum.inr (Sum.inr 9)),
                    Sum.inr (Sum.inr (Sum.inl (Sum.inl Frm.BN.log)))]).out
              (Frm.scheme (Frm.Test.prg false) Frm.Test.pol [3, 4] ((Frm.box Frm.Test.par).on Frm.Test.still)).sys).E
          G =
        (Skel.Dist.unif [3, 4]).E fun a =>
          (Skel.Dist.unif [3, 4]).E fun b =>
            G
              [Sum.inl Frm.SB.unit, Sum.inl (Frm.SB.y a), Sum.inr (Sum.inl ()), Sum.inl (Frm.SB.y b),
                Sum.inr (Sum.inr (Sum.inr a)),
                Sum.inr
                  (Sum.inr
                    (Sum.inl
                      (Sum.inl
                        (Frm.BD.log
                          [(3, { lab := (1, 8, 1), W := [3, 4, 9], G := [0, 1], fn := fun v => v 0 + b }, 3 + b)]))))]
-/
#guard_msgs in #check Frm.Test.run_hash
/-- info: 'Frm.Test.run_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.run_hash

/-! ## Completeness and rounds (Section 3) -/

-- For a list V of parties without repeats, the honest delivery schedule of a session, on every execution path, asks the MPC
-- layer to allow at most d+1 requests of any one party on a one-time slot and at most d on a reusable slot. It begins the
-- session for every party in V, then runs d+1 or d delivery rounds.
/--
info: Frm.Live.session_budget {Pt Pb In Sl X O HX HY A C : Type} {a : Sl} {m : In} {V : List Pt} (i : Pt) (n : V.Nodup)
  (once : Bool) (d : Nat) :
  Skel.Prog.Budget (Frm.Live.toParty i) (Frm.Live.session once V a m d) (if once = true then d + 1 else d)
-/
#guard_msgs in #check Frm.Live.session_budget
/-- info: 'Frm.Live.session_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.session_budget

-- Openings on a linear sharing over the ordinary dealer of the standard source, with coins of total probability 1 and ideal
-- tags, are complete with error 0: the resource that shows a value once all honest members asked realizes this layer, with a
-- relay that plays corrupt parties honestly. Honest rows recover for every allowed set, there is one committee, maps are linear
-- and the default value is 0.
/--
info: Frm.Live.dealer_complete {Pt R K Pb L X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} (hx : B.x0 = 0) (hQ : S.Quorum B.cor B.Q) (hL : Frm.Lss.Linear K B)
  (hc : ∀ (i : Pt), S.com i = 0) {U : Skel.Dist (Nat → X)} (hU : U.mass = 1) (gen : Skel.Dist X) (pub : X → Pb)
  (D : X → Skel.Dist X) (mk : List Pt → Pb) (n : Nat) :
  Frm.Live.Complete 0 B (Frm.Std.stdSrc gen pub D mk n) (Frm.Lss.engine S B (Frm.Dl.dealer S B.cor U gen pub D mk n))
    (Frm.Live.lssRelay S B.cor L X O (Frm.Std.SA Pt) (Pb ⊕ Bool))
-/
#guard_msgs in #check Frm.Live.dealer_complete
/-- info: 'Frm.Live.dealer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.dealer_complete

-- On Shamir shares of degree d from the ordinary dealer, with distinct invertible point differences and a duplicate-free
-- allowed set W with at least d+1 honest members, an echo and two openings under the fixed honest relay give a Schnorr-type
-- signature verifying with probability 1. It assumes a key of total probability 1, masks, and slot index g below n.
/--
info: Frm.Live.schnorr_shamir {Pt K X : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {Y In HX HY : Type} [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) {pt inv : Pt → K} {bad : Nat → List Pt} {d : Nat} {W : List Pt}
  (hp : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) (ok : P.ok W) (nd : W.Nodup)
  (hW : d + 1 ≤ (List.filter (fun j => !P.cor j) W).length) (hg : S.gen.mass = 1) (hX : S.uX ≠ [])
  {U : Skel.Dist (Nat → X)} (hU : U.mass = 1) {uY : List HY} (hY : uY ≠ []) {n g : Nat} (lt : g < n) (m : In) :
  have Sh := Frm.Lss.shamir (fun x => 0) (fun x => d) pt inv bad;
  have B := Frm.Ev.linBox K P.cor (fun W => W.Nodup ∧ d + 1 ≤ (List.filter (fun j => !P.cor j) W).length) 0;
  have V := List.filter (fun i => !P.cor i) W;
  1 ≤
    Frm.Ev.pr
      (Frm.scheme (Frm.Sig.late S) P uY
        (Frm.Lss.engine Sh B
          (Frm.Dl.dealer Sh P.cor U S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
      ((((Frm.Live.lssRelay Sh P.cor (Frm.Lab Nat In) X (Y × X) (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool)).left HX
                HY).right
            (Pt × Frm.Act Nat In) Unit).absorb
        (Frm.Live.honestRun (Frm.Live.setup V W (some g)) true V none g m 2 (Frm.Live.verify S m)))
-/
#guard_msgs in #check Frm.Live.schnorr_shamir
/-- info: 'Frm.Live.schnorr_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.schnorr_shamir

-- If the resource for verified sums on the source realizes a resource R with error δ, then for every cap on released honest
-- parties, the resource whose network releases a value to all honest members of the whole set W once each has requested it also
-- realizes R with error δ. Requests outside this rule stop the run.
/--
info: Frm.Live.Complete.fair {Pt Pb L X O A C A' C' : Type} {B : Frm.BoxPar Pt X O} {S : Frm.Src Pt Pb X A C} {δ : Rat}
  {R : Comp.Res (Frm.BH Pt L X O) (Frm.BB Pb O) A' C'}
  {ρ : Comp.Simu (Frm.Ad.VN Pt L X O ⊕ A) (Frm.Ad.VD Pt L X O ⊕ C) A' C'} (c : Frm.Live.Complete δ B S R ρ)
  (cap : Option Nat) :
  Comp.Realizes δ ((Frm.Arr.fair B Frm.Late.whole cap).on S) ((Frm.Live.carry B.cor L X O A C).comp ρ) R
-/
#guard_msgs in #check Frm.Live.Complete.fair
/-- info: 'Frm.Live.Complete.fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.Complete.fair

-- Take a request on no records whose set W lies in Q, whose map is admissible, and whose only honest member is i. Suppose a
-- resource, from any state, never gives i the map's value at the constant x₀. Then the resource for verified sums over a source
-- realizes it, with any simulator, only with error at least the source's initial mass.
/--
info: Frm.Live.complete_gives {Pt Pb L X O A C A' C' : Type} {δ : Rat} {B : Frm.BoxPar Pt X O} {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt L X O) (Frm.BB Pb O) A' C'}
  {ρ : Comp.Simu (Frm.Ad.VN Pt L X O ⊕ A) (Frm.Ad.VD Pt L X O ⊕ C) A' C'} {i : Pt} {r : Frm.Req Pt L X O} (G : r.G = [])
  (ci : B.cor i = false) (hi : i ∈ r.W) (q : B.Q r.W) (ad : B.adm [] r.fn)
  (one : ∀ (j : Pt), j ∈ r.W → B.cor j = false → j = i)
  (no :
    ∀ (s : R.σ) (x : Frm.BB Pb O × R.σ),
      (R.hon s (Frm.BH.get i r)).Supp x → x.fst ≠ Frm.BB.val (some (r.fn fun x => B.x0)))
  (c : Frm.Live.Complete δ B S R ρ) : S.init.mass ≤ δ
-/
#guard_msgs in #check Frm.Live.complete_gives
/-- info: 'Frm.Live.complete_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.complete_gives

-- For every source, corrupt set, family Q and admissible maps, a layer over the source with no network interface realizes
-- F_open on that source with error 0. It reads records and answers requests and public data as F_open does, but never delivers
-- an opened value. The simulator relays the adversary's source calls and never allows a delivery.
/--
info: Frm.deaf_realizes {Pt Pb L X O A C : Type} (B : Frm.BoxPar Pt X O) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 ((Frm.deaf B).on S) (Frm.passOn (Frm.BN Pt L X O) (Frm.BD Pt L X O) A C) ((Frm.box B).on S)
-/
#guard_msgs in #check Frm.deaf_realizes
/-- info: 'Frm.deaf_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.deaf_realizes

-- With verified openings the adversary sees who asked, and sees or delivers a value only after all honest members have asked.
/--
info: Frm.Test.vbox_opens :
  have r := Frm.Test.req 0 [3, 4, 9] [1, 2];
  Frm.Test.Says ((Frm.Ad.vbox Frm.Test.par).on Frm.Test.drift)
    [Frm.Test.adv (Sum.inl (Frm.Ad.VN.look (Frm.Test.req 0 [9] []))) (Sum.inl (Frm.Ad.VD.val none)),
      Frm.Test.hon (Frm.BH.opn 3 r) (Frm.BB.bit true),
      Frm.Test.adv (Sum.inl Frm.Ad.VN.log) (Sum.inl (Frm.Ad.VD.log [(3, r)])),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.look r)) (Sum.inl (Frm.Ad.VD.val none)),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.allow 3 r)) (Sum.inl (Frm.Ad.VD.bit false)),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val none), Frm.Test.hon (Frm.BH.opn 4 r) (Frm.BB.bit true),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.look r)) (Sum.inl (Frm.Ad.VD.val (some 2110))),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.allow 9 r)) (Sum.inl (Frm.Ad.VD.bit false)),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val none),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.allow 3 r)) (Sum.inl (Frm.Ad.VD.bit true)),
      Frm.Test.hon (Frm.BH.get 4 r) (Frm.BB.val none),
      Frm.Test.adv (Sum.inl (Frm.Ad.VN.allow 4 r)) (Sum.inl (Frm.Ad.VD.bit true)),
      Frm.Test.hon (Frm.BH.get 3 r) (Frm.BB.val (some 2110)),
      Frm.Test.adv (Sum.inl Frm.Ad.VN.log) (Sum.inl (Frm.Ad.VD.log [(4, r), (3, r)]))]
-/
#guard_msgs in #check Frm.Test.vbox_opens
/-- info: 'Frm.Test.vbox_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.vbox_opens

-- The values that a complete session has to deliver, on a small program.
/--
info: Frm.Test.delivered_values :
  Frm.Live.delivered (Frm.Test.prg true) [3, 4] 3 [10, 108] =
      [[some 55, some 55], [some 10, some 10], [some 108, some 108], [none, none]] ∧
    Frm.Live.delivered (Frm.Test.prg false) [3] 1 [10, 108] = [[some 10]] ∧
      ∀ (G : Nat × Nat × List (List (Option Nat)) → Rat),
        (Frm.Live.law (Frm.Test.prg true) [7] (Skel.Dist.pure 20) (fun y g => (g + 1, y + g)) [3] 1 8 2 fun y l =>
                Skel.Prog.ask 0 fun h => Skel.Prog.ret (y, h, l)).E
            G =
          G (20, 7, [[some 55], [some 27], [some 80]])
-/
#guard_msgs in #check Frm.Test.delivered_values
/-- info: 'Frm.Test.delivered_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.delivered_values

-- Before the third step a party has had the first two values, and on a one-time slot the echo.
/--
info: Frm.Test.earlier :
  have b := fun l => { c := fun x => none, log := [], allowed := List.map (fun x => (3, x)) l };
  Frm.Live.Earlier true (b [Frm.Test.r0 8, Frm.Test.r1 8, Frm.Test.r2 8]) 3 Frm.Test.r3 ∧
    Frm.Live.Earlier false (b [Frm.Test.r1 8, Frm.Test.r2 8]) 3 Frm.Test.r3 ∧
      ¬Frm.Live.Earlier true (b [Frm.Test.r1 8, Frm.Test.r2 8]) 3 Frm.Test.r3 ∧
        ¬Frm.Live.Earlier false (b [Frm.Test.r2 8]) 3 Frm.Test.r3 ∧
          ¬Frm.Live.Earlier false (b [Frm.Test.r1 8]) 3 Frm.Test.r3 ∧
            ¬Frm.Live.Earlier false (b [Frm.Test.r1 6, Frm.Test.r2 6]) 3 Frm.Test.r3 ∧
              ¬Frm.Live.Earlier false (b [Frm.Test.r1 8, Frm.Test.r2 8]) 4 Frm.Test.r3
-/
#guard_msgs in #check Frm.Test.earlier
/-- info: 'Frm.Test.earlier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.earlier

/-! ## Last opening (Section 3) -/

-- The resource for openings with a port that, once all honest members of W (some exist) have requested r, returns φ(ξ) and
-- permits delivery if V r, realizes with error 0 the MPC layer delivering only requests in V. Its simulator weights opening
-- shares by co. It assumes Y deals Z's records, linear maps, honest rows recovering for checked W, and all rows recovering with
-- co for W in Q.
/--
info: Frm.Lss.mixed_serves {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} {co : List Pt → Pt × R → K} {V : Frm.Req Pt L X O → Prop}
  {Z : Frm.Src Pt Pb X A C} {Y : Frm.Src Pt Pb (R → X) (Nat × Pt ⊕ A) (Option (R → X) ⊕ C)}
  (D : Frm.Lss.Deals S B.cor B.x0 Z Y) (hQ : ∀ (r : Frm.Req Pt L X O), V r → S.Quorum B.cor fun x => x = r.W)
  (hL : Frm.Lss.Linear K B)
  (hco : ∀ (W : List Pt), B.Q W → ∃ c, (∀ (j : Pt), j ∈ W → S.com j = c) ∧ S.Recovers c (Frm.Sum.allRows S W) (co W)) :
  Comp.Realizes 0 ((Frm.Lss.fairMixed B V).on Z) (Frm.Lss.combiner S co B.cor V A C) (Frm.Lss.engineV S B V Y)
-/
#guard_msgs in #check Frm.Lss.mixed_serves
/-- info: 'Frm.Lss.mixed_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.mixed_serves

-- For any n, λ and set V of requests, the resource for openings over Z realizes the MAC layer with error 0 via the relay
-- simulator. Each value is released only once every honest member of its set requests it, and only V-requests reach honest
-- members, at most n in total. The MAC source matches Z, the scheme hides corrupt rows, allowed sets recover, and maps are
-- linear.
/--
info: Frm.Mac.mixed_serves {Pt R K Pb L X O A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} {lam : Nat} {V : Frm.Req Pt L X O → Prop} {Z : Frm.Src Pt Pb X A C}
  {Y : Comp.Res (Pt × Nat ⊕ Pt) (Option (Pb × Frm.Mac.Hold Pt R X) ⊕ (Pt → Nat → K)) A' C'}
  {own : Frm.Req Pt L X O → Skel.Prog A' C' (Pt → (R → O) × Frm.Mac.Tri Pt R O)} {pass : A → Skel.Prog A' C' C}
  (D : Frm.Mac.Gives S B.cor B.x0 Z Y own pass) (hS : S.Hides B.cor) (hQ : Frm.Mac.Sets S B.Q) (hL : Frm.Lss.Linear K B)
  (n : Nat) :
  Comp.Realizes 0 ((Frm.Mac.fairV B V n).on Z) (Frm.Mac.relayV S B.cor V own pass) (Frm.Mac.engineV S B lam n V Y)
-/
#guard_msgs in #check Frm.Mac.mixed_serves
/-- info: 'Frm.Mac.mixed_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.mixed_serves

-- For a program of depth d ≥ 1 with admissible steps, a source whose reads draw no coins, no session budget, and sessions only
-- on approved allowed sets: if the opening resource that shows every value to the network and delivers steps before d realizes
-- the MPC layer with error δ, the single session machine realizes the scheme over that layer with error δ.
/--
info: Frm.Last.complete {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {V : Frm.Req Pt (Frm.Lab Sl In) X O → Prop} {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O} {ρ : Frm.Arr.Rule Pt Pb In Sl O}
  {uY : List HY} {S : Frm.Src Pt Pb X A C} {d : Nat} {A' C' : Type}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {κ : Comp.Simu (Frm.Req Pt (Frm.Lab Sl In) X O ⊕ A) (O ⊕ C) A' C'} {δ : Rat} (hc : B.cor = P.cor)
  (hm : Frm.Key.Maps Γ B.adm) (he : B.adm [] fun x => Γ.o0) (hS : Frm.Arr.Still S)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Arr.Echo.May Γ P B.Q q l)
  (hd : ∀ (a : Sl) (p : List Pb) (m : In) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none)
  (pos : 0 < d) (hV : Frm.Last.Before d Γ.once P.ok V) (cap : ρ.cap = none)
  (k : Comp.Realizes δ ((Frm.Lss.fairMixed B V).on S) κ R) :
  Comp.Realizes δ (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S)
    ((Frm.Arr.Echo.net Γ P.cor A C).comp
      ((((Frm.Last.drop Pt (Frm.Lab Sl In) X O A C).comp κ).left HX HY).right (Pt × Frm.Act Sl In) Unit))
    (Frm.scheme Γ P uY R)
-/
#guard_msgs in #check Frm.Last.complete
/-- info: 'Frm.Last.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Last.complete

-- Let the program stop by depth d ≥ 1 using maps the opening resource accepts, reads of the source change nothing, and the rule
-- have cap n and well-formed calls. If the opening resource delivering steps before d to at most n getters realizes the MPC
-- layer with error δ, the single-machine sessions realize the scheme on that layer with error δ.
/--
info: Frm.Last.complete_cap {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {V : Frm.Req Pt (Frm.Lab Sl In) X O → Prop} {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O} {ρ : Frm.Arr.Rule Pt Pb In Sl O}
  {uY : List HY} {S : Frm.Src Pt Pb X A C} {d : Nat} {A' C' : Type}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {κ : Comp.Simu (Frm.Req Pt (Frm.Lab Sl In) X O ⊕ A) (O ⊕ C) A' C'} {δ : Rat} (hc : B.cor = P.cor)
  (hm : Frm.Key.Maps Γ B.adm) (he : B.adm [] fun x => Γ.o0) (hS : Frm.Arr.Still S)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Arr.Echo.May Γ P B.Q q l)
  (hd : ∀ (a : Sl) (p : List Pb) (m : In) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none)
  (pos : 0 < d) (hV : Frm.Last.Before d Γ.once P.ok V) {n : Nat} (cap : ρ.cap = some n)
  (k : Comp.Realizes δ ((Frm.Mac.fairV B V n).on S) κ R) :
  Comp.Realizes δ (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S)
    ((Frm.Arr.Echo.net Γ P.cor A C).comp
      ((((Frm.Last.drop Pt (Frm.Lab Sl In) X O A C).comp κ).left HX HY).right (Pt × Frm.Act Sl In) Unit))
    (Frm.scheme Γ P uY R)
-/
#guard_msgs in #check Frm.Last.complete_cap
/-- info: 'Frm.Last.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Last.complete_cap

-- Honest parties hold rows of a linear sharing of a source whose reads draw no coins and send opening shares over authenticated
-- channels, receiving only steps before d ≥ 1. Then, with error 0 and no budget, the network obtains the value list of every
-- approved session one machine runs. All rows of each openable set must determine the value, and with an echo or d > 1, the
-- honest rows of each allowed set must.
/--
info: Frm.Last.lss_complete {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {ρ : Frm.Arr.Rule Pt Pb In Sl O} {uY : List HY} {S : Frm.Src Pt Pb X A C} {d : Nat}
  (hc : B.cor = P.cor) (hm : Frm.Key.Maps Γ B.adm) (he : B.adm [] fun x => Γ.o0) (hS : Frm.Arr.Still S)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Arr.Echo.May Γ P B.Q q l)
  (hd : ∀ (a : Sl) (p : List Pb) (m : In) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none)
  (pos : 0 < d) {R K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {M : Frm.Lss.Par Pt R K}
  {co : List Pt → Pt × R → K} {Y : Frm.Src Pt Pb (R → X) (Nat × Pt ⊕ A) (Option (R → X) ⊕ C)} {Q₂ : List Pt → Prop}
  (cap : ρ.cap = none) (D : Frm.Lss.Deals M B.cor B.x0 S Y) (hQ : M.Quorum B.cor Q₂) (hL : Frm.Lss.Linear K B)
  (hco : ∀ (W : List Pt), B.Q W → ∃ c, (∀ (j : Pt), j ∈ W → M.com j = c) ∧ M.Recovers c (Frm.Sum.allRows M W) (co W))
  (h₂ : Γ.once = true ∨ 1 < d → ∀ (W : List Pt), P.ok W → Q₂ W) :
  have V := fun r => ¬d ≤ r.lab.snd.snd ∧ Q₂ r.W;
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S)
    ((Frm.Arr.Echo.net Γ P.cor A C).comp
      ((((Frm.Last.drop Pt (Frm.Lab Sl In) X O A C).comp (Frm.Lss.combiner M co B.cor V A C)).left HX HY).right
        (Pt × Frm.Act Sl In) Unit))
    (Frm.scheme Γ P uY (Frm.Lss.engineV M B V Y))
-/
#guard_msgs in #check Frm.Last.lss_complete
/-- info: 'Frm.Last.lss_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Last.lss_complete

-- With MAC-checked openings whose d-th, last opening is not delivered to honest parties, a driver that activates every honest
-- member and delivers each earlier opening runs the protocol to completion. For each session the configuration allows within
-- the cap n, no outcome is likelier under the configuration than under the protocol. We assume a dealer giving rows, hiding
-- shares, recovering quorums and linear maps.
/--
info: Frm.Last.mac_complete {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {ρ : Frm.Arr.Rule Pt Pb In Sl O} {uY : List HY} {S : Frm.Src Pt Pb X A C} {d : Nat}
  (hc : B.cor = P.cor) (hm : Frm.Key.Maps Γ B.adm) (he : B.adm [] fun x => Γ.o0) (hS : Frm.Arr.Still S)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Arr.Echo.May Γ P B.Q q l)
  (hd : ∀ (a : Sl) (p : List Pb) (m : In) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none)
  (pos : 0 < d) {R K A₂ C₂ : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {M : Frm.Lss.Par Pt R K}
  {lam n : Nat} {Y : Comp.Res (Pt × Nat ⊕ Pt) (Option (Pb × Frm.Mac.Hold Pt R X) ⊕ (Pt → Nat → K)) A₂ C₂}
  {own : Frm.Req Pt (Frm.Lab Sl In) X O → Skel.Prog A₂ C₂ (Pt → (R → O) × Frm.Mac.Tri Pt R O)}
  {pass : A → Skel.Prog A₂ C₂ C} (cap : ρ.cap = some n) (D : Frm.Mac.Gives M B.cor B.x0 S Y own pass)
  (hM : M.Hides B.cor) (hQ : Frm.Mac.Sets M B.Q) (hL : Frm.Lss.Linear K B) {U : List Pt → Prop}
  (hU : ∀ (W : List Pt), P.ok W → U W) :
  have V := fun r => ¬d ≤ r.lab.snd.snd ∧ U r.W;
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S)
    ((Frm.Arr.Echo.net Γ P.cor A C).comp
      ((((Frm.Last.drop Pt (Frm.Lab Sl In) X O A C).comp (Frm.Mac.relayV M B.cor V own pass)).left HX HY).right
        (Pt × Frm.Act Sl In) Unit))
    (Frm.scheme Γ P uY (Frm.Mac.engineV M B lam n V Y))
-/
#guard_msgs in #check Frm.Last.mac_complete
/-- info: 'Frm.Last.mac_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Last.mac_complete

-- Without the consistency test, Shamir openings over an Sh-form dealer (the adversary may fix coefficients) and constant source
-- 0 do not realize F_open. The receiver checks its own opening share and others' tags and interpolates at 0. For an allowed
-- linear request on qualified W with distinct invertible points, an honest and a corrupt member, and a non-zero target module,
-- every simulator has error ≥ 1.
/--
info: Frm.Lss.shamir_untested {Pt L X O : Type} {B : Frm.BoxPar Pt X O} {F : Type} [Lean.Grind.Field F] [Frm.Mod F X]
  [Frm.Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt} {δ : Rat} (h0 : B.x0 = 0)
  {r : Frm.Req Pt L X O} (hp : Frm.Lss.Points pt inv r.W) (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn)
  {v : O} (hv : v ≠ 0) {i j : Pt} (hi : i ∈ r.W) (ci : B.cor i = false) (hj : j ∈ r.W) (cj : B.cor j = true)
  {τ :
    Comp.Simu (Frm.Lss.EA Pt Pt L X O (Frm.Lss.DN Pt X ⊕ Empty)) (Frm.Lss.EC Pt Pt L X O (Option (Pt → X) ⊕ Empty))
      (Frm.BN Pt L X O ⊕ Empty) (Frm.BD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Lss.untested (Frm.Lss.shamir com deg pt inv bad) B
        (fun W e => Frm.Lss.msum F W fun b => Frm.Mod.smul (Frm.Lss.lag pt inv W 0 b) (e b b))
        ((Frm.Lss.deal (Frm.Lss.shamir com deg pt inv bad) B.cor B.x0).on (Frm.Lss.const Pt B.x0)))
      τ ((Frm.box B).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Lss.shamir_untested
/-- info: 'Frm.Lss.shamir_untested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_untested

-- Theorem 1 fails if openings may deliver wrong values. Let the adversary add an offset to every delivered value. Take the
-- one-time, depth-two program opening 0, then v·x, on records holding a fixed x and a uniform k, with allowed parties {i,j,c},
-- i≠j honest and c corrupt. Then any simulator realizing the ideal execution for every x has error ≥ 1 − 1/|K|.
/--
info: Frm.Mut.check_key {Pt K : Type} [Lean.Grind.CommRing K] [Arith.FinT K] {δ : Rat} (P P' : Frm.Pol Pt) {i j c : Pt}
  (hW : P.ok [i, j, c]) (ci : P.cor i = false) (cj : P.cor j = false) (cc : P.cor c = true) (ne : i ≠ j)
  (σ :
    Comp.Simu (Pt × Frm.Act Unit K ⊕ ((Frm.BN Pt (Frm.Lab Unit K) K K ⊕ K) ⊕ Empty) ⊕ Empty)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit K) K K ⊕ Empty) ⊕ Empty) (Frm.EA Pt K Unit ⊕ Empty ⊕ Empty)
      (Frm.EC Pt K K K ⊕ Empty ⊕ Empty))
  (h :
    ∀ (x : K),
      Comp.Realizes δ
        (Frm.scheme (Frm.Mut.prog true [i, j, c] Frm.Mut.scaled) P []
          ((Frm.Mut.unchecked (Frm.Mut.reads P.cor)).on (Frm.Mut.fixed Pt x)))
        σ (Frm.ideal (Frm.Mut.prog true [i, j, c] Frm.Mut.scaled) P' 0 [] (Frm.Mut.fixed Pt x))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Mut.check_key
/-- info: 'Frm.Mut.check_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.check_key

/-! ## Simulation from the output (Section 3) -/

-- Suppose Sim makes at most c calls of H on every input. Then each step of the simulator of Theorem sim_realizes makes at most
-- one call of the scheme oracle per Open and none otherwise, and at most c calls of H per Open, one per direct call of H, and
-- none otherwise.
/--
info: Frm.Std.simStd_cost {Pt Pb In Sl X O Out HX HY : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (mk : List Pt → Pb) (idx : Sl → Option Nat) (n : Nat) {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  {c : Nat} (h : ∀ (a : Sl) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c)
  (o0 : Out) :
  (Frm.Std.simStd Γ P mk idx n sim).Cost (Frm.Std.oHash c) Frm.Std.fHash ∧
    (Frm.Std.simStd Γ P mk idx n sim).Cost Frm.Std.oOpn Frm.Std.fEval
-/
#guard_msgs in #check Frm.Std.simStd_cost
/-- info: 'Frm.Std.simStd_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.simStd_cost

-- For every program and scheme, Exec of the program on the standard source with key k ← Gen, and F_alg, are exact mixtures over
-- Gen of the same systems with the key fixed. Every distinguisher's expected payoff equals the Gen-weighted average of its
-- payoffs at fixed keys, with no error term, and this holds for any key distribution.
/--
info: Frm.Std.mixes {Pt Pb In Sl X O Out HX HY : Type} {uY : List HY} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (F : Frm.Alg X Pb In Out HX HY) (P : Frm.Pol Pt) (x0 : X) (D : X → Skel.Dist X) (mk : List Pt → Pb) (n : Nat) :
  (Frm.Mix F.gen (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc F.gen F.pub D mk n)) fun k =>
      Frm.ideal Γ P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)) ∧
    Frm.Mix F.gen (F.res P Γ.once uY) fun k => (F.at k).res P Γ.once uY
-/
#guard_msgs in #check Frm.Std.mixes
/-- info: 'Frm.Std.mixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.mixes

-- For a scheme with presignatures, the ideal execution on the standard source with random oracle H, and the game with
-- presignatures, are each the mixture over k ← Gen of the same system with key fixed to k. Every distinguisher's expected
-- payoff equals the Gen-average of its fixed-key payoffs, exactly, with no bound or simulator.
/--
info: Frm.Pre.mixes {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY} (Γ : Frm.Prg Pt Pb In Nat X O HX HY)
  (F : Frm.Pre.Two X Pb Pp In Out HX HY) (P : Frm.Pol Pt) (x0 : X) (mk : List Pt → Pp → Pb) (n : Nat) :
  (Frm.Mix F.gen (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc F mk n)) fun k =>
      Frm.ideal Γ P x0 uY (Frm.Pre.preSrc (F.at k) mk n)) ∧
    Frm.Mix F.gen (Frm.Pre.preRes F P uY) fun k => Frm.Pre.preRes (F.at k) P uY
-/
#guard_msgs in #check Frm.Pre.mixes
/-- info: 'Frm.Pre.mixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.mixes

-- For any kind of slot and any assignment of records to slots, the one-map program that opens pad + m·x is 0-simulatable from
-- the output with depth 1 by the simulator z ↦ [z]. The scheme outputs a fresh uniform element of the finite ring K, has a
-- constant public key and draws each pad uniformly.
/--
info: Frm.Std.mask_outSim {K Pt Pb HX HY : Type} {uY : List HY} [Lean.Grind.CommRing K] [Arith.FinT K] (once : Bool)
  (idx rd : Bool → Nat) (W : List Pt) (p : Pb) (mk : List Pt → Pb) :
  Frm.Std.OutSim (Frm.Std.mask HX HY once idx rd W) (Frm.Std.noise K p) (fun x => Unif.unifT K) mk
    (fun a => some (idx a)) 1 uY (fun x x_1 x_2 z => Skel.Prog.ret [z]) 0
-/
#guard_msgs in #check Frm.Std.mask_outSim
/-- info: 'Frm.Std.mask_outSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.mask_outSim

-- On two one-time slots, each reading its own record, the ideal execution of the program opening pad + m·k realizes F_alg with
-- error 0 and the standard simulator z ↦ [z]. The source is standard with fixed key k, constant public key and uniform pads,
-- and F_alg's scheme outputs fresh uniform elements of K.
/--
info: Frm.Std.mask_realizes {K Pt Pb HX HY : Type} {uY : List HY} [Lean.Grind.CommRing K] [Arith.FinT K] (W : List Pt)
  (P : Frm.Pol Pt) (p : Pb) (mk : List Pt → Pb) (hY : uY ≠ []) (k : K) :
  Comp.Realizes 0
    (Frm.ideal (Frm.Std.mask HX HY true Bool.toNat Bool.toNat W) P 0 uY
      (Frm.Std.stdSrc (Skel.Dist.pure k) (fun x => p) (fun x => Unif.unifT K) mk 2))
    (Frm.Std.simStd (Frm.Std.mask HX HY true Bool.toNat Bool.toNat W) P mk (fun a => some a.toNat) 2 fun x x_1 x_2 z =>
      Skel.Prog.ret [z])
    (((Frm.Std.noise K p).at k).res P true uY)
-/
#guard_msgs in #check Frm.Std.mask_realizes
/-- info: 'Frm.Std.mask_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.mask_realizes

-- This counterexample shows that the simulator must be efficient. For any scheme F and any program of standard shape on the
-- standard source with F's Gen and public key, Exec(Prg, Src) →_0 F_alg. The simulator never calls F_alg's oracle; it draws a
-- key from Gen conditioned on the public key and runs the program on it.
/--
info: Frm.Std.any_realizes {Pt Pb In Sl X O Out HX HY : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {idx : Sl → Option Nat}
  {d : Nat} {uY : List HY} (F : Frm.Alg X Pb In Out HX HY) (D : X → Skel.Dist X) (mk : List Pt → Pb) (P : Frm.Pol Pt)
  (x0 : X) (n : Nat) (hY : uY ≠ []) (hs : Frm.Std.Shape Γ idx d) :
  Comp.Realizes 0 (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc F.gen F.pub D mk n))
    ((Frm.Std.simStd Γ P mk idx n (Frm.Std.fromKey Γ D idx d)).comp
      (Frm.Std.own (Frm.Std.keyAlg F) (Frm.Std.given F.gen F.pub)))
    (F.res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.any_realizes
/-- info: 'Frm.Std.any_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.any_realizes

-- The simulator must be efficient: for every scheme with presignatures and every program of finite depth whose one-time slot g
-- reads only the key and record g+1, the ideal execution on the standard source with a random oracle realizes the scheme with
-- presignatures with error 0. The simulator draws a key given the public key and never signs.
/--
info: Frm.Pre.any_realizes {Pt Pb Pp In X O Out HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (P : Frm.Pol Pt)
  (uY : List HY) {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {d : Nat} (mk : List Pt → Pp → Pb) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hs : Frm.Pre.Shape Γ d) :
  Comp.Realizes 0 (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc F mk n))
    ((Frm.Pre.simPre Γ P mk n fun a p m z => (Frm.Std.trace Γ a p m (Frm.Std.two z.fst z.snd) d []).prog).comp
      (Frm.Pre.own (Frm.Pre.keyTwo F) (Frm.Std.given F.gen F.pub)))
    (Frm.Pre.preRes F P uY)
-/
#guard_msgs in #check Frm.Pre.any_realizes
/-- info: 'Frm.Pre.any_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.any_realizes

-- Let F's public key be constant and Gen have total probability 1. For any program of standard shape on the standard source
-- with this Gen, Exec(Prg, Src) →_0 F_alg. The simulator never calls F_alg's oracle; it draws a fresh key from Gen and runs the
-- program on it.
/--
info: Frm.Std.any_realizes_const {Pt Pb In Sl X O Out HX HY : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} (F : Frm.Alg X Pb In Out HX HY) {p : Pb}
  (hp : ∀ (k : X), F.pub k = p) (hm : F.gen.mass = 1) (D : X → Skel.Dist X) (mk : List Pt → Pb) (P : Frm.Pol Pt)
  (x0 : X) (n : Nat) (hY : uY ≠ []) (hs : Frm.Std.Shape Γ idx d) :
  Comp.Realizes 0 (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc F.gen F.pub D mk n))
    ((Frm.Std.simStd Γ P mk idx n (Frm.Std.fromKey Γ D idx d)).comp (Frm.Std.own (Frm.Std.keyAlg F) fun x => F.gen))
    (F.res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.any_realizes_const
/-- info: 'Frm.Std.any_realizes_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.any_realizes_const

-- Efficiency of Sim is needed. For a deterministic scheme that makes no calls of H and whose public-key map is injective on the
-- support of Gen, the program with reusable slots that opens the key in one step is 0-simulatable from the output. The simulator
-- is unbounded: it recovers x by inverting pub.
/--
info: Frm.Std.leak_sim {Pt Pb In X HX HY Out : Type} (G : Frm.Prg Pt Pb In (List Pt) X X HX HY) (gen : Skel.Dist X)
  (pub : X → Pb) (sg : X → In → Out) (hi : ∀ (a b : X), gen.Supp a → gen.Supp b → pub a = pub b → a = b) (x0 : X)
  (D : X → Skel.Dist X) (mk : List Pt → Pb) (uY : List HY) :
  Frm.Std.OutSim (Frm.Std.leak G) { gen := gen, pub := pub, eval := fun k m => Skel.Prog.ret (sg k m) } D mk
    (fun x => none) 1 uY (Frm.Std.simLeak gen pub x0) 0
-/
#guard_msgs in #check Frm.Std.leak_sim
/-- info: 'Frm.Std.leak_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.leak_sim

-- Take the key-opening program with reusable slots and an allowed set with an honest member. Let ks list distinct keys in the
-- support of Gen with equal pk and equal Eval. If one simulator makes Exec, with the source fixed to k, realize F_alg at k with
-- error δ for every k in ks, then δ ≥ 1 − 1/|ks|.
/--
info: Frm.Std.leak_fails {Pt Pb In X Out HX HY : Type} {δ : Rat} {F : Frm.Alg X Pb In Out HX HY} {ks : List X} {uY : List HY}
  (G : Frm.Prg Pt Pb In (List Pt) X X HX HY) (h : Frm.Std.Alike F ks) {P : Frm.Pol Pt} {i : Pt} {W : List Pt}
  (hW : P.ok W) (hi : i ∈ W) (hc : P.cor i = false) (m : In) (x0 : X) (D : X → Skel.Dist X) (mk : List Pt → Pb)
  (n : Nat)
  {σ :
    Comp.Simu (Frm.EA Pt In (List Pt) ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In X ⊕ (Pb ⊕ Bool) ⊕ HY) (Frm.FA Pt In HX)
      (Frm.FC Pt Pb In Out HY)}
  (r :
    ∀ (k : X),
      k ∈ ks →
        Comp.Realizes δ (Frm.ideal (Frm.Std.leak G) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)) σ
          ((F.at k).res P false uY)) :
  1 - 1 / ↑ks.length ≤ δ
-/
#guard_msgs in #check Frm.Std.leak_fails
/-- info: 'Frm.Std.leak_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.leak_fails

-- For a finite nonempty key set X, the scheme with uniform key generation on X, constant public key p and an evaluation e
-- ignoring the key has all keys of X alike: they are distinct, nonempty in number, each of positive probability, and any two
-- give the same public key and evaluation.
/--
info: Frm.Std.blind_alike {Pb In X Out HX HY : Type} [Arith.FinT X] (x : X) (p : Pb) (e : In → Skel.Prog HX HY Out) :
  Frm.Std.Alike (Frm.Std.blind X p e) (Arith.univ X)
-/
#guard_msgs in #check Frm.Std.blind_alike
/-- info: 'Frm.Std.blind_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.blind_alike

-- For distinct keys ks with equal public key, presignature laws and finishing, where presignature 0 never fails, and an allowed
-- set W with exactly one honest member: if one simulator makes Exec of the one-time program on W that opens the key, on the
-- standard source with one presignature and key k, realize F_alg with presignatures and key k for every k in ks, its error is ≥
-- 1 − 1/(length of ks).
/--
info: Frm.Pre.leak_fails {Pt Pb Pp In X Out HX HY : Type} {δ : Rat} {uY : List HY} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {ks : List X} (hn : ks.Nodup) (h0 : ks ≠ []) {k0 : X} (h : ∀ (k : X), k ∈ ks → Frm.Pre.Same F k k0)
  (hm : (F.pre (F.leaf 0 k0)).mass = 1) {P : Frm.Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W)
  (hc : ∀ (j : Pt), j ∈ W → (P.cor j = false ↔ j = i)) (m : In) (o0 x0 : X) (mk : List Pt → Pp → Pb)
  {σ :
    Comp.Simu (Frm.EA Pt In Nat ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In X ⊕ Frm.Pre.SC Pb Pp ⊕ HY) (Frm.Pre.QA Pt In HX)
      (Frm.Pre.QC Pt Pb Pp In Out HY)}
  (r :
    ∀ (k : X),
      k ∈ ks →
        Comp.Realizes δ (Frm.ideal (Frm.Std.leakOnce W o0) P x0 uY (Frm.Pre.preSrc (F.at k) mk 1)) σ
          (Frm.Pre.preRes (F.at k) P uY)) :
  1 - 1 / ↑ks.length ≤ δ
-/
#guard_msgs in #check Frm.Pre.leak_fails
/-- info: 'Frm.Pre.leak_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.leak_fails

-- Consider the program opening ν + m·k on a standard source with fixed key k, constant public key and two uniform nonce
-- records, with 0 ≠ 1 in K and an allowed set with exactly one honest member. If both one-time slots, or a reusable slot's
-- several inputs, read one record, any simulator independent of k realizing the uniform-output oracle for every k has error ≥ 1
-- − 1/|K|.
/--
info: Frm.Std.mask_fails {Pt Pb K HX HY : Type} {δ : Rat} {uY : List HY} [Lean.Grind.CommRing K] [Arith.FinT K] (once : Bool)
  (idx rd : Bool → Nat) (a : Bool) (h1 : ∀ (a : Bool), idx a ≤ 1) (ha : once = true → a = true) (r0 : rd false = 0)
  (r1 : rd a = 0) (h01 : 0 ≠ 1) {P : Frm.Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W)
  (hc : ∀ (j : Pt), j ∈ W → (P.cor j = false ↔ j = i)) (p : Pb) (mk : List Pt → Pb)
  {σ :
    Comp.Simu (Frm.EA Pt K Bool ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb K K ⊕ (Pb ⊕ Bool) ⊕ HY) (Frm.FA Pt K HX)
      (Frm.FC Pt Pb K K HY)}
  (r :
    ∀ (k : K),
      Comp.Realizes δ
        (Frm.ideal (Frm.Std.mask HX HY once idx rd W) P 0 uY
          (Frm.Std.stdSrc (Skel.Dist.pure k) (fun x => p) (fun x => Unif.unifT K) mk 2))
        σ (((Frm.Std.noise K p).at k).res P once uY)) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Std.mask_fails
/-- info: 'Frm.Std.mask_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.mask_fails

-- For the program that opens the key x and any scheme with deterministic output, with depth bound 0 the program is
-- 0-simulatable from the output by the simulator returning the empty list, since depth 0 counts no opened value. The condition
-- therefore needs a depth that counts every map.
/--
info: Frm.Std.leak_depth {Pt Pb In X Out HX HY : Type} {uY : List HY} (G : Frm.Prg Pt Pb In (List Pt) X X HX HY)
  (gen : Skel.Dist X) (pub : X → Pb) (sg : X → In → Out) (D : X → Skel.Dist X) (mk : List Pt → Pb) :
  Frm.Std.OutSim (Frm.Std.leak G) { gen := gen, pub := pub, eval := fun k m => Skel.Prog.ret (sg k m) } D mk
    (fun x => none) 0 uY (fun x x_1 x_2 x_3 => Skel.Prog.ret []) 0
-/
#guard_msgs in #check Frm.Std.leak_depth
/-- info: 'Frm.Std.leak_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.leak_depth

-- If g recovers every key in the support of Gen from its public key, the ideal execution of every standard-shaped program over
-- a standard source with such a key k realizes F_alg at k with error 0. The simulator computes k from the public key and runs the
-- program itself without calling F_alg's evaluation; its efficiency is not addressed.
/--
info: Frm.Std.any_realizes_key {Pt Pb In Sl X O Out HX HY : Type} {uY : List HY} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {idx : Sl → Option Nat} {d : Nat} (F : Frm.Alg X Pb In Out HX HY) {g : Pb → X}
  (hg : ∀ (k : X), F.gen.Supp k → g (F.pub k) = k) (D : X → Skel.Dist X) (mk : List Pt → Pb) (P : Frm.Pol Pt) (x0 : X)
  (n : Nat) (hY : uY ≠ []) (hs : Frm.Std.Shape Γ idx d) {k : X} (hk : F.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))
    ((Frm.Std.simStd Γ P mk idx n (Frm.Std.fromKey Γ D idx d)).comp
      (Frm.Std.own (Frm.Std.keyAlg F) fun p => Skel.Dist.pure (g p)))
    ((F.at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.any_realizes_key
/-- info: 'Frm.Std.any_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.any_realizes_key

-- For a scheme with presignatures whose public key determines the key (g(pk(k)) = k on the support of Gen), take a one-time
-- program of depth d whose slot j names records 0 and j+1. Exec over the standard source with such a key k realizes the scheme with
-- presignatures at k with error 0. The simulator recovers k from pk and draws presignatures itself.
/--
info: Frm.Pre.any_realizes_key {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {d : Nat} (F : Frm.Pre.Two X Pb Pp In Out HX HY) {g : Pb → X} (hg : ∀ (k : X), F.gen.Supp k → g (F.pub k) = k)
  (mk : List Pt → Pp → Pb) (P : Frm.Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hs : Frm.Pre.Shape Γ d) {k : X}
  (hk : F.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc (F.at k) mk n))
    ((Frm.Pre.simPre Γ P mk n fun a p m z => (Frm.Std.trace Γ a p m (Frm.Std.two z.fst z.snd) d []).prog).comp
      (Frm.Pre.own (Frm.Pre.keyTwo F) fun p => Skel.Dist.pure (g p)))
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.any_realizes_key
/-- info: 'Frm.Pre.any_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.any_realizes_key

-- For ECDSA with g ≠ 0, as a signer on records in K⁴ and with a public R on records in K², inv recovers every key in the
-- support of Gen from its public key, while no map recovers every record from its public key.
/--
info: Frm.Std.ecdsa_inverts {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) {g : G} (conv : G → K)
  (pt : In → HX) (hs : HY → K) (hg : g ≠ 0) :
  (have F := Frm.Key.Ecdsa.alg u g conv pt hs;
    (∀ (x0 k : Frm.Inv.V K), F.gen.Supp k → Frm.Std.inv F.gen F.pub x0 (F.pub k) = k) ∧
      ∀ (f : Frm.Key.Ecdsa.PK Pt G → Frm.Inv.V K), ¬∀ (k : Frm.Inv.V K), f (F.pub k) = k) ∧
    have F := Frm.Inv.ecdsaTwo u g conv pt hs;
    (∀ (x0 k : K × K), F.gen.Supp k → Frm.Std.inv F.gen F.pub x0 (F.pub k) = k) ∧
      ∀ (f : Frm.Inv.Pub Pt G G → K × K), ¬∀ (k : K × K), f (F.pub k) = k
-/
#guard_msgs in #check Frm.Std.ecdsa_inverts
/-- info: 'Frm.Std.ecdsa_inverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.ecdsa_inverts

-- If a program stops on d or more values, its trace is the same for any two bounds on the number of steps that reach d, so the
-- bound in trace cuts nothing off.
/--
info: Frm.Std.trace_enough {Pt Pb In Sl X O HX HY : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {a : Sl} {p : List Pb} {m : In}
  {d : Nat} (h : ∀ (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none) (v : Nat → X) (i j : Nat)
  (vs : List O) : d ≤ i + vs.length → d ≤ j + vs.length → Frm.Std.trace Γ a p m v i vs = Frm.Std.trace Γ a p m v j vs
-/
#guard_msgs in #check Frm.Std.trace_enough
/-- info: 'Frm.Std.trace_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.trace_enough

-- The scheme as an oracle answers on accepted inputs and stops on all others.
/--
info: Frm.Test.alg_res :
  Frm.Test.Says (Frm.Test.alg.res Frm.Test.pol true [7])
      [Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key none), Frm.Test.adv Frm.FA.pub (Frm.FC.pub 6),
        Frm.Test.adv (Frm.FA.give 3) Frm.FC.unit, Frm.Test.adv (Frm.FA.give 4) Frm.FC.unit,
        Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key (some 6)), Frm.Test.hon (Frm.SH.key 5) (Frm.SB.key none),
        Frm.Test.stops (Frm.FA.eval 8), Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit,
        Frm.Test.stops (Frm.FA.eval 8), Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
        Frm.Test.adv Frm.FA.appr (Frm.FC.appr [(4, 8, none), (3, 8, none)]), Frm.Test.stops (Frm.FA.eval 6),
        Frm.Test.adv (Frm.FA.eval 8) (Frm.FC.out (5, 8, 7)), Frm.Test.adv (Frm.FA.eval 8) (Frm.FC.out (5, 8, 7)),
        Frm.Test.hon (Frm.SH.key 4) (Frm.SB.key (some 6)), Frm.Test.hon (Frm.SH.hash 1) (Frm.SB.y 7),
        Frm.Test.adv (Frm.FA.hash 1) (Frm.FC.y 7),
        Frm.Test.adv Frm.FA.appr (Frm.FC.appr [(4, 8, none), (3, 8, none)])] ∧
    Frm.Test.Says (Frm.Test.alg.res Frm.Test.pol false [7])
      [Frm.Test.stops (Frm.FA.eval 8), Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit,
        Frm.Test.adv (Frm.FA.eval 8) (Frm.FC.out (5, 8, 7))]
-/
#guard_msgs in #check Frm.Test.alg_res
/-- info: 'Frm.Test.alg_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.alg_res

-- In the scheme as an oracle, honest parties, the adversary and the algorithm call the same H.
/--
info: Frm.Test.alg_hash (G : List (Frm.SB Nat Nat ⊕ Frm.FC Nat Nat Nat (Nat × Nat × Nat) Nat) → Rat) :
  ((Comp.Tests.script
              [Sum.inl (Frm.SH.approve (3, 8, none)), Sum.inl (Frm.SH.hash 1), Sum.inr (Frm.FA.hash 1),
                Sum.inr (Frm.FA.hash 2), Sum.inl (Frm.SH.hash 2), Sum.inr (Frm.FA.eval 8), Sum.inr (Frm.FA.hash 8),
                Sum.inr (Frm.FA.eval 8)]).out
          (Frm.Test.alg.res Frm.Test.pol false [3, 4]).sys).E
      G =
    (Skel.Dist.unif [3, 4]).E fun a =>
      (Skel.Dist.unif [3, 4]).E fun b =>
        (Skel.Dist.unif [3, 4]).E fun c =>
          G
            [Sum.inl Frm.SB.unit, Sum.inl (Frm.SB.y a), Sum.inr (Frm.FC.y a), Sum.inr (Frm.FC.y b),
              Sum.inl (Frm.SB.y b), Sum.inr (Frm.FC.out (5, 8, c)), Sum.inr (Frm.FC.y c),
              Sum.inr (Frm.FC.out (5, 8, c))]
-/
#guard_msgs in #check Frm.Test.alg_hash
/-- info: 'Frm.Test.alg_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.alg_hash

-- A run of the standard source: the key goes to the parties named, and each record is drawn once and goes to members of its
-- set.
/--
info: Frm.Test.std_src :
  Frm.Test.Says (Frm.Std.stdSrc (Skel.Dist.pure 5) Sum.inl (fun k => Skel.Dist.pure (k + 10)) Sum.inr 2)
    [Frm.Test.hon (3, 0) none, Frm.Test.adv Frm.Std.SA.pub (Sum.inl (Sum.inl 5)),
      Frm.Test.adv (Frm.Std.SA.give 3) (Sum.inr true), Frm.Test.adv (Frm.Std.SA.give 4) (Sum.inr true),
      Frm.Test.hon (3, 0) (some (Sum.inl 5, 5)), Frm.Test.hon (5, 0) none,
      Frm.Test.adv (Frm.Std.SA.hand 1 3) (Sum.inr false), Frm.Test.hon (3, 2) none,
      Frm.Test.adv (Frm.Std.SA.new 2 [3]) (Sum.inr false), Frm.Test.adv (Frm.Std.SA.new 1 [3, 4]) (Sum.inr true),
      Frm.Test.adv (Frm.Std.SA.new 1 [5]) (Sum.inr false), Frm.Test.hon (3, 2) none,
      Frm.Test.adv (Frm.Std.SA.hand 1 5) (Sum.inr false), Frm.Test.adv (Frm.Std.SA.hand 0 3) (Sum.inr false),
      Frm.Test.adv (Frm.Std.SA.hand 1 3) (Sum.inr true), Frm.Test.hon (4, 2) none, Frm.Test.hon (3, 1) none,
      Frm.Test.adv (Frm.Std.SA.new 0 [6]) (Sum.inr true), Frm.Test.adv (Frm.Std.SA.hand 1 4) (Sum.inr true),
      Frm.Test.hon (3, 2) (some (Sum.inr [3, 4], 15)), Frm.Test.hon (4, 0) (some (Sum.inl 5, 5)),
      Frm.Test.hon (5, 2) none]
-/
#guard_msgs in #check Frm.Test.std_src
/-- info: 'Frm.Test.std_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.std_src

-- A run of the standard source with public presignatures.
/--
info: Frm.Test.pre_src :
  Frm.Test.Says (Frm.Pre.preSrc Frm.Test.two' (fun W p => W.length + 10 * p) 2)
    [Frm.Test.hon (3, 0) none, Frm.Test.adv Frm.Std.SA.pub (Frm.Pre.SC.pub 6),
      Frm.Test.adv (Frm.Std.SA.give 3) (Frm.Pre.SC.bit true), Frm.Test.adv (Frm.Std.SA.give 4) (Frm.Pre.SC.bit true),
      Frm.Test.hon (3, 0) (some (6, 5)), Frm.Test.hon (5, 0) none,
      Frm.Test.adv (Frm.Std.SA.hand 1 3) (Frm.Pre.SC.bit false), Frm.Test.hon (3, 2) none,
      Frm.Test.adv (Frm.Std.SA.new 2 [3]) (Frm.Pre.SC.part none),
      Frm.Test.adv (Frm.Std.SA.new 1 [3, 4]) (Frm.Pre.SC.part (some 6)),
      Frm.Test.adv (Frm.Std.SA.new 1 [5]) (Frm.Pre.SC.part none), Frm.Test.hon (3, 2) none,
      Frm.Test.adv (Frm.Std.SA.hand 1 5) (Frm.Pre.SC.bit false),
      Frm.Test.adv (Frm.Std.SA.hand 0 3) (Frm.Pre.SC.bit false),
      Frm.Test.adv (Frm.Std.SA.hand 1 3) (Frm.Pre.SC.bit true), Frm.Test.hon (4, 2) none, Frm.Test.hon (3, 1) none,
      Frm.Test.adv (Frm.Std.SA.new 0 [6]) (Frm.Pre.SC.part (some 5)),
      Frm.Test.adv (Frm.Std.SA.hand 1 4) (Frm.Pre.SC.bit true), Frm.Test.hon (3, 2) (some (62, 106)),
      Frm.Test.hon (4, 0) (some (6, 5)), Frm.Test.hon (5, 2) none]
-/
#guard_msgs in #check Frm.Test.pre_src
/-- info: 'Frm.Test.pre_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.pre_src

-- A run of the scheme with presignatures: each is drawn once and finished once, on an accepted input.
/--
info: Frm.Test.pre_res :
  Frm.Test.Says (Frm.Pre.preRes Frm.Test.two' Frm.Test.pol [7])
    [Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key none), Frm.Test.adv Frm.Pre.QA.pub (Frm.Pre.QC.pub 6),
      Frm.Test.adv (Frm.Pre.QA.give 3) Frm.Pre.QC.unit, Frm.Test.adv (Frm.Pre.QA.give 4) Frm.Pre.QC.unit,
      Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key (some 6)), Frm.Test.hon (Frm.SH.key 5) (Frm.SB.key none),
      Frm.Test.adv (Frm.Pre.QA.pre 1) (Frm.Pre.QC.part 6), Frm.Test.stops (Frm.Pre.QA.pre 1),
      Frm.Test.stops (Frm.Pre.QA.fin 1 8), Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit,
      Frm.Test.stops (Frm.Pre.QA.fin 1 8), Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
      Frm.Test.adv Frm.Pre.QA.appr (Frm.Pre.QC.appr [(4, 8, none), (3, 8, none)]), Frm.Test.stops (Frm.Pre.QA.fin 1 6),
      Frm.Test.stops (Frm.Pre.QA.fin 2 8), Frm.Test.adv (Frm.Pre.QA.pre 2) (Frm.Pre.QC.part 7),
      Frm.Test.adv (Frm.Pre.QA.fin 1 8) (Frm.Pre.QC.out [5, 6, 106, 8, 7]), Frm.Test.stops (Frm.Pre.QA.fin 1 8),
      Frm.Test.adv (Frm.Pre.QA.fin 2 8) (Frm.Pre.QC.out [5, 7, 107, 8, 7]), Frm.Test.stops (Frm.Pre.QA.fin 1 8),
      Frm.Test.stops (Frm.Pre.QA.pre 1), Frm.Test.hon (Frm.SH.hash 1) (Frm.SB.y 7),
      Frm.Test.adv (Frm.Pre.QA.hash 1) (Frm.Pre.QC.y 7)]
-/
#guard_msgs in #check Frm.Test.pre_res
/-- info: 'Frm.Test.pre_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.pre_res

-- In the scheme with presignatures, honest parties, the adversary and the algorithm call the same H.
/--
info: Frm.Test.pre_hash (G : List (Frm.SB Nat Nat ⊕ Frm.Pre.QC Nat Nat Nat Nat (List Nat) Nat) → Rat) :
  ((Comp.Tests.script
              [Sum.inl (Frm.SH.approve (3, 8, none)), Sum.inl (Frm.SH.approve (4, 8, none)), Sum.inl (Frm.SH.hash 1),
                Sum.inr (Frm.Pre.QA.hash 1), Sum.inr (Frm.Pre.QA.hash 2), Sum.inl (Frm.SH.hash 2),
                Sum.inr (Frm.Pre.QA.pre 0), Sum.inr (Frm.Pre.QA.fin 0 8), Sum.inr (Frm.Pre.QA.hash 8)]).out
          (Frm.Pre.preRes Frm.Test.two' Frm.Test.pol [3, 4]).sys).E
      G =
    (Skel.Dist.unif [3, 4]).E fun a =>
      (Skel.Dist.unif [3, 4]).E fun b =>
        (Skel.Dist.unif [3, 4]).E fun c =>
          G
            [Sum.inl Frm.SB.unit, Sum.inl Frm.SB.unit, Sum.inl (Frm.SB.y a), Sum.inr (Frm.Pre.QC.y a),
              Sum.inr (Frm.Pre.QC.y b), Sum.inl (Frm.SB.y b), Sum.inr (Frm.Pre.QC.part 5),
              Sum.inr (Frm.Pre.QC.out [5, 5, 105, 8, c]), Sum.inr (Frm.Pre.QC.y c)]
-/
#guard_msgs in #check Frm.Test.pre_hash
/-- info: 'Frm.Test.pre_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.pre_hash

-- Traces and evaluation on a table of H, on a small program.
/--
info: Frm.Test.traces :
  (Frm.Std.trace (Frm.Test.prg true) 1 [] 8 (Frm.Std.two 3 13) 2 [] =
      Frm.HP.ask 8 fun y => Frm.HP.ret [3 + y, 13 + (3 + y) + 8 + 13]) ∧
    (Frm.Std.trace (Frm.Test.prg true) 1 [] 8 (Frm.Std.two 3 13) 1 [] = Frm.HP.ask 8 fun y => Frm.HP.ret [3 + y]) ∧
      Frm.Std.trace (Frm.Test.prg true) 1 [] 8 (Frm.Std.two 3 13) 5 [1] = Frm.HP.ret [1, 35, 37] ∧
        Frm.det [(8, 7)] ((Frm.Test.prg true).next 1 [] 8 []) = some (some fun v => v 0 + 7) ∧
          Frm.det [(9, 7)] ((Frm.Test.prg true).next 1 [] 8 []) = none ∧
            Frm.Std.All (fun x => x < 2) (Frm.HP.ask () fun b => Frm.HP.ret b.toNat) ∧
              ¬Frm.Std.All (fun x => x < 1) (Frm.HP.ask () fun b => Frm.HP.ret b.toNat)
-/
#guard_msgs in #check Frm.Test.traces
/-- info: 'Frm.Test.traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.traces

-- Each clause in the shape of a standard program refuses a program that the other clauses admit.
/--
info: Frm.Test.shapes :
  (Frm.Std.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 1) some 1 ∧
      Frm.Std.Shape (Frm.Test.one false (fun x => [0]) fun x => 0) (fun x => none) 1 ∧
        ¬Frm.Std.Shape (Frm.Test.one true (fun a => [0, a + 1, 9]) fun x => x + 1) some 1 ∧
          ¬Frm.Std.Shape (Frm.Test.one false (fun a => [0, a + 1]) fun x => x + 1) some 1 ∧
            ¬Frm.Std.Shape (Frm.Test.one true (fun x => [0, 1]) fun x => 1) (fun x => some 0) 1 ∧
              ¬Frm.Std.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 1) some 0 ∧
                ¬Frm.Std.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 2) some 1) ∧
    Frm.Pre.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 1) 1 ∧
      ¬Frm.Pre.Shape (Frm.Test.one true (fun a => [0, a + 1, 9]) fun x => x + 1) 1 ∧
        ¬Frm.Pre.Shape (Frm.Test.one false (fun a => [0, a + 1]) fun x => x + 1) 1 ∧
          ¬Frm.Pre.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 1) 0 ∧
            ¬Frm.Pre.Shape (Frm.Test.one true (fun a => [0, a + 1]) fun x => x + 2) 1
-/
#guard_msgs in #check Frm.Test.shapes
/-- info: 'Frm.Test.shapes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.shapes

-- The simulation conditions hold with the distance between opened and simulated values and fail at a smaller error, and mixing
-- over keys depends on the law of the key.
/--
info: Frm.Test.simulation :
  have D := fun k => Skel.Dist.unif [k, k + 1];
  (Frm.Std.OutSim (Frm.Test.plus fun x => 0) (Frm.Test.bit 0) D List.length (fun x => none) 1 [7] Frm.Test.minus 0 ∧
      ¬Frm.Std.OutSim (Frm.Test.plus fun x => 0) (Frm.Test.bit 1) D List.length (fun x => none) 1 [7] Frm.Test.minus 1 ∧
        Frm.Std.OutSim (Frm.Test.plus fun x => x + 1) (Frm.Test.bit 1) D List.length some 1 [7] Frm.Test.minus (1 / 2) ∧
          ¬Frm.Std.OutSim (Frm.Test.plus fun x => x + 1) (Frm.Test.bit 1) D List.length some 1 [7] Frm.Test.minus
              (1 / 3)) ∧
    (Frm.Pre.FinSim (Frm.Test.plus fun x => x + 1) (Frm.Test.bit' [0, 1]) (fun x p => p) 1 [7] Frm.Test.minus (1 / 2) ∧
        ¬Frm.Pre.FinSim (Frm.Test.plus fun x => x + 1) (Frm.Test.bit' [0, 1]) (fun x p => p) 1 [7] Frm.Test.minus
            (1 / 3)) ∧
      (Frm.Mix (Skel.Dist.unif [5, 6])
          ((have __src := Frm.Test.bit 0;
              { gen := Skel.Dist.unif [5, 6], pub := __src.pub, eval := __src.eval }).res
            Frm.Test.pol true [7])
          fun k => ((Frm.Test.bit 0).at k).res Frm.Test.pol true [7]) ∧
        ¬Frm.Mix (Skel.Dist.unif [5, 6]) ((Frm.Test.bit 0).res Frm.Test.pol true [7]) fun k =>
            ((Frm.Test.bit 0).at k).res Frm.Test.pol true [7]
-/
#guard_msgs in #check Frm.Test.simulation
/-- info: 'Frm.Test.simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.simulation

-- Take two keys and states in the support, with one public key, one public part and one law of Fin on an admitted input and a
-- table. If the program opens different lists on them without a new call of H, the condition for each presignature needs ε ≥
-- 1/2, for every simulator.
/--
info: Frm.Pre.FinSimOn.floor {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {V : X → In → Prop} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (h : Frm.Pre.FinSimOn Γ F V mk d uY sim ε)
  {k k' x x' : X} {p : Pp} {g : Nat} {W : List Pt} {m : In} {τ : Skel.Table HX HY} {l l' : List O} (hk : F.gen.Supp k)
  (hk' : F.gen.Supp k') (hx : (F.pre (F.leaf g k)).Supp (p, x)) (hx' : (F.pre (F.leaf g k')).Supp (p, x')) (v : V k m)
  (v' : V k' m) (pk : F.pub k = F.pub k')
  (fin : (Skel.Prog.run (Skel.lazy uY) (F.fin k p x m) τ).Eqv (Skel.Prog.run (Skel.lazy uY) (F.fin k' p x' m) τ))
  (t : Frm.Pre.ev τ (Frm.Std.trace Γ g [F.pub k, mk W p] m (Frm.Std.two k x) d []) = some l)
  (t' : Frm.Pre.ev τ (Frm.Std.trace Γ g [F.pub k', mk W p] m (Frm.Std.two k' x') d []) = some l') (ne : l ≠ l') :
  1 / 2 ≤ ε
-/
#guard_msgs in #check Frm.Pre.FinSimOn.floor
/-- info: 'Frm.Pre.FinSimOn.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.FinSimOn.floor

-- A standard program opens a uniform bit that its record hides, or 0 if the input equals the key, and Fin returns 0. It meets
-- the condition on average with error 0 and the condition for each presignature with error 0 on the input that equals the key,
-- but on all inputs only with error at least 1/2.
/--
info: Frm.Pre.mask_floor :
  Frm.Pre.Shape Frm.Pre.maskPrg 1 ∧
    ((Frm.Pre.Split Frm.Pre.maskTwo (fun x => Skel.Dist.pure 0) fun x x_1 => Skel.Dist.unif [0, 1]) ∧
        Frm.Pre.FinAvg Frm.Pre.maskPrg Frm.Pre.maskTwo (fun x => Skel.Dist.pure 0) (fun x x_1 => Skel.Dist.unif [0, 1])
          (fun x p => p) 1 [7]
          (fun x x_1 m x_2 => Skel.Prog.coin (Skel.Dist.unif [0, 1]) fun w => Skel.Prog.ret [if m = 5 then 0 else w])
          0) ∧
      Frm.Pre.FinSimOn Frm.Pre.maskPrg Frm.Pre.maskTwo (fun k m => m = k) (fun x p => p) 1 [7]
          (fun x x_1 x_2 x_3 => Skel.Prog.ret [0]) 0 ∧
        ∀ (sim : Nat → List Nat → Nat → Nat → Skel.Prog Nat Nat (List Nat)) (ε : Rat),
          Frm.Pre.FinSim Frm.Pre.maskPrg Frm.Pre.maskTwo (fun x p => p) 1 [7] sim ε → 1 / 2 ≤ ε
-/
#guard_msgs in #check Frm.Pre.mask_floor
/-- info: 'Frm.Pre.mask_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.mask_floor

-- With the keys 5 and 6 under one public key and a fixed state, a program that opens 0 if the input equals the key and the
-- state otherwise meets the averaged condition with no error below 1/2.
/--
info: Frm.Pre.avg_floor (sim : Nat → List Nat → Nat → Nat → Skel.Prog Nat Nat (List Nat)) (ε : Rat)
  (h :
    Frm.Pre.FinAvg Frm.Pre.maskPrg
      (have __src := Frm.Pre.maskTwo;
      { gen := Skel.Dist.unif [5, 6], pub := __src.pub, pre := fun x => Skel.Dist.pure (0, 1), fin := __src.fin,
        leaf := __src.leaf })
      (fun x => Skel.Dist.pure 0) (fun x x_1 => Skel.Dist.pure 1) (fun x p => p) 1 [7] sim ε) :
  1 / 2 ≤ ε
-/
#guard_msgs in #check Frm.Pre.avg_floor
/-- info: 'Frm.Pre.avg_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.avg_floor

-- Every Pre draws its public part and then its state from the law given the public part.
/--
info: Frm.Pre.split_given {Pb Pp In X Out HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) :
  Frm.Pre.Split F (fun k => Skel.Dist.map (fun x => x.fst) (F.pre k)) fun k p =>
    Skel.Dist.map (fun x => x.snd) (Frm.Std.given (F.pre k) (fun x => x.fst) p)
-/
#guard_msgs in #check Frm.Pre.split_given
/-- info: 'Frm.Pre.split_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.split_given

-- The condition for each presignature with error ε ≥ 0 gives the condition on average over the state with error ε.
/--
info: Frm.Pre.FinSim.avg {Pt Pb Pp In X O Out HX HY : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {A : X → Skel.Dist Pp}
  {C : X → Pp → Skel.Dist X} {uY : List HY} {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (hε : 0 ≤ ε) (hp : Frm.Pre.Split F A C)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) : Frm.Pre.FinAvg Γ F A C mk d uY sim ε
-/
#guard_msgs in #check Frm.Pre.FinSim.avg
/-- info: 'Frm.Pre.FinSim.avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.FinSim.avg

-- BBS with a public exponent meets the condition on average over the mask ω with error 0, over a finite field with g₂ ≠ 0.
/--
info: Frm.Inv.bbsP_avg {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] (u : List K) (g₂ : G₂)
  (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u) (hg : g₂ ≠ 0) (uY : List HY) :
  Frm.Pre.FinAvg (Frm.Inv.bbsP pt B) (Frm.Inv.bbsPre u g₂ pt B) (fun x => Skel.Dist.unif u)
    (fun k e => Skel.Dist.map (fun ρ => (ρ, ρ * k.fst, e, 0)) (Skel.Dist.unif u)) Frm.Inv.Pub.slot 1 uY
    (Frm.Inv.bbsSim u g₂ pt B) 0
-/
#guard_msgs in #check Frm.Inv.bbsP_avg
/-- info: 'Frm.Inv.bbsP_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsP_avg

-- The verifier for BBS with a public exponent is the verifier of BBS, it refuses under the data of a slot, and for g₂ ≠ 0 its
-- equation holds for (x+θ)⁻¹·P_m whenever x + θ ≠ 0.
/--
info: Frm.Inv.bbsP_vf {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (E : Frm.Pairing K G G₂ Gt) (hg : g₂ ≠ 0) (m : In) :
  (∀ (y : G₂) (o : G × K),
      Frm.Inv.bbsPVf g₂ pt B E (Frm.Inv.Pub.key y) m o = Frm.Inv.bbsVf E g₂ pt B Pt (Frm.Inv.Pub.key y) m o) ∧
    (∀ (S : List Pt) (e : K) (o : G × K), Frm.Inv.bbsPVf g₂ pt B E (Frm.Inv.Pub.slot S e) m o = Skel.Prog.ret false) ∧
      ∀ (x e : K) (h : HY),
        x + e ≠ 0 → E.e (Frm.Mod.smul (x + e)⁻¹ (B m h)) (Frm.Mod.smul x g₂ + Frm.Mod.smul e g₂) = E.e (B m h) g₂
-/
#guard_msgs in #check Frm.Inv.bbsP_vf
/-- info: 'Frm.Inv.bbsP_vf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsP_vf

-- For BBS with a public exponent, the condition for each presignature needs error at least 1/2, for every simulator.
/--
info: Frm.Inv.bbsP_floor {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] (u : List K) (g₂ : G₂)
  (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u) (m : In) (y : HY) {uY : List HY}
  {sim : Nat → List (Frm.Inv.Pub Pt G₂ K) → In → G × K → Skel.Prog HX HY (List (Frm.Inv.W K G))} {ε : Rat}
  (h : Frm.Pre.FinSim (Frm.Inv.bbsP pt B) (Frm.Inv.bbsPre u g₂ pt B) Frm.Inv.Pub.slot 1 uY sim ε) : 1 / 2 ≤ ε
-/
#guard_msgs in #check Frm.Inv.bbsP_floor
/-- info: 'Frm.Inv.bbsP_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsP_floor

/-! ## Guards and restricted approvals (Section 3) -/

-- A program on reusable slots opens the key on true and a constant c on false, and a guard passes true only if H returns y₀.
-- Over F_open on a standard source holding only the key, with matching corrupt sets and maps reading only named records, it
-- realizes the guarded oracle with empty output with error Pr[y = y₀], y uniform on H's range.
/--
info: Frm.Std.Ex.guarded {Pt K HY α : Type} (c : K) (gen : Skel.Dist K) {uY : List HY} (hY : uY ≠ []) (y₀ : HY)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt K K) (hc : B.cor = P.cor) (hB : B.Reads) (D : K → Skel.Dist K)
  (mk : List Pt → Unit)
  (T :
    Skel.Prog
      (Frm.SH Pt Bool Unit ⊕
        Pt × Frm.Act (List Pt) Bool ⊕ (Frm.BN Pt (Frm.Lab (List Pt) Bool) K K ⊕ Frm.Std.SA Pt) ⊕ Unit)
      (Frm.SB Unit HY ⊕ Unit ⊕ (Frm.BD Pt (Frm.Lab (List Pt) Bool) K K ⊕ Unit ⊕ Bool) ⊕ HY) α) :
  Skel.Close ((Skel.Dist.unif uY).Pr fun y => decide (y = y₀))
    (T.out
      (Frm.scheme (Frm.Std.guardPrg (Frm.Std.Ex.test y₀) (Frm.Std.Ex.prg c)) P uY
          ((Frm.box B).on (Frm.Std.stdSrc gen (fun x => ()) D mk 0))).sys)
    ((Frm.Std.inside (Frm.Std.guardPrg (Frm.Std.Ex.test y₀) (Frm.Std.Ex.prg c)) P B mk (fun x => none) 0
          (Frm.Std.guardSim fun x x_1 x_2 x_3 => Skel.Prog.ret [c])
          (Comp.Simu.id (Frm.BN Pt (Frm.Lab (List Pt) Bool) K K ⊕ Frm.Std.SA Pt)
            (Frm.BD Pt (Frm.Lab (List Pt) Bool) K K ⊕ Unit ⊕ Bool))
          T).out
      ((Frm.Std.guardAlg (Frm.Std.Ex.test y₀) (Frm.Std.Ex.alg gen)).res P false uY).sys)
-/
#guard_msgs in #check Frm.Std.Ex.guarded
/-- info: 'Frm.Std.Ex.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.Ex.guarded

-- For a small example with Boolean inputs, whose guard on input true passes iff one random-oracle answer, uniform over the list
-- uY, equals y₀, and where only false is valid, an adversary making the single call true passes the guard on an invalid input
-- with probability exactly Pr_{y←uY}[y = y₀], for any key distribution of total probability 1.
/--
info: Frm.Std.Ex.test_tight {HY K : Type} (gen : Skel.Dist K) (hg : gen.mass = 1) (uY : List HY) (y₀ : HY) :
  (Frm.Std.unsound (Frm.Std.guardAlg (Frm.Std.Ex.test y₀) (Frm.Std.Ex.alg gen)) uY (Frm.Std.Passes fun x m => m = false)
      fun x => Comp.call (Sum.inr true)) =
    (Skel.Dist.unif uY).Pr fun y => decide (y = y₀)
-/
#guard_msgs in #check Frm.Std.Ex.test_tight
/-- info: 'Frm.Std.Ex.test_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.Ex.test_tight

-- In the soundness game (key k ← Gen, adversary given pk, an unconditional evaluation oracle and lazy H), an adversary making
-- the single call Eval(m) wins with probability exactly E_k Pr[bad(k,m,o)], with o from Eval^H(k,m) on a fresh table. An
-- adversary making no evaluation calls, only calls of H, wins with probability 0.
/--
info: Frm.Std.unsound_pin {Pb In X Out HX HY α : Type} (F : Frm.Alg X Pb In Out HX HY) (uY : List HY)
  (bad : X → In → Out → Prop) :
  (∀ (m : In),
      (Frm.Std.unsound F uY bad fun x => Comp.call (Sum.inr m)) =
        F.gen.E fun k => (Skel.Prog.run (Skel.lazy uY) (F.eval k m) []).Pr fun r => decide (bad k m r.fst)) ∧
    ∀ (B : Pb → Skel.Prog (HX ⊕ In) (HY ⊕ Out) α),
      (∀ (p : Pb), Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) (B p) 0) → Frm.Std.unsound F uY bad B ≤ 0
-/
#guard_msgs in #check Frm.Std.unsound_pin
/-- info: 'Frm.Std.unsound_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.unsound_pin

-- For F_alg with key k ← Gen, the probability that an honest party approves an input outside V(k) equals Pr_k[party a honest
-- and input ∉ V(k)] for the single approval a. It is 0 for every environment and adversary that makes no approvals, whatever
-- other calls it makes.
/--
info: Frm.Std.offside_pin {Pt Pb In X Out HX HY α : Type} (F : Frm.Alg X Pb In Out HX HY) (P : Frm.Pol Pt) (once : Bool)
  (uY : List HY) (V : X → In → Prop) :
  (∀ (a : Frm.Appr Pt In),
      Frm.Std.offside F P once uY V (Comp.call (Sum.inl (Frm.SH.approve a))) =
        F.gen.Pr fun k => decide (P.cor a.fst = false ∧ ¬V k a.snd.fst)) ∧
    ∀ (T : Skel.Prog (Frm.Ev.TQ Pt In HX) (Frm.Ev.TA Pt Pb In Out HY) α),
      Skel.Prog.Budget
          (fun q =>
            match q with
            | Sum.inl (Frm.SH.approve a) => 1
            | x => 0)
          T 0 →
        Frm.Std.offside F P once uY V T ≤ 0
-/
#guard_msgs in #check Frm.Std.offside_pin
/-- info: 'Frm.Std.offside_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.offside_pin

-- In the scheme with presignatures as an oracle, suppose one approval accepts m (one-time slots) and the adversary approves m,
-- draws presignature j and calls Fin(j,m). Then the probability that a Fin answer o is bad(k,m,o) equals 𝔼 over k←Gen and
-- (pp,st)←Pre(k,j) of Pr[bad(k,m,Fin^H(k,pp,st,m))] with fresh H. It is 0 without Fin calls.
/--
info: Frm.Pre.strays_pin {Pt Pb Pp In X Out HX HY α : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (P : Frm.Pol Pt)
  (uY : List HY) (bad : X → In → Out → Prop) :
  (∀ (a : Frm.Appr Pt In) (j : Nat) (m : In),
      P.Signed true [a] m →
        Frm.Pre.strays F P uY bad
            (Skel.Prog.ask (Sum.inl (Frm.SH.approve a)) fun x =>
              Skel.Prog.ask (Sum.inr (Frm.Pre.QA.pre j)) fun x => Comp.call (Sum.inr (Frm.Pre.QA.fin j m))) =
          F.gen.E fun k =>
            (F.pre (F.leaf j k)).E fun z =>
              (Skel.Prog.run (Skel.lazy uY) (F.fin k z.fst z.snd m) []).Pr fun r => decide (bad k m r.fst)) ∧
    ∀ (T : Skel.Prog (Frm.Pre.TQ Pt In HX) (Frm.Pre.TA Pt Pb Pp In Out HY) α),
      Skel.Prog.Budget Frm.Pre.tF T 0 → Frm.Pre.strays F P uY bad T ≤ 0
-/
#guard_msgs in #check Frm.Pre.strays_pin
/-- info: 'Frm.Pre.strays_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.strays_pin

-- In the scheme with presignatures as an oracle, the probability that an honest-interface approval names an uncorrupted party
-- and an input m with ¬V(k,m) equals Pr over k←Gen[party uncorrupted ∧ ¬V(k,m)] for a single approval. It is 0 for every
-- adversary that makes no honest-interface approval.
/--
info: Frm.Pre.offside_pin {Pt Pb Pp In X Out HX HY α : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (P : Frm.Pol Pt)
  (uY : List HY) (V : X → In → Prop) :
  (∀ (a : Frm.Appr Pt In),
      Frm.Pre.offside F P uY V (Comp.call (Sum.inl (Frm.SH.approve a))) =
        F.gen.Pr fun k => decide (P.cor a.fst = false ∧ ¬V k a.snd.fst)) ∧
    ∀ (T : Skel.Prog (Frm.Pre.TQ Pt In HX) (Frm.Pre.TA Pt Pb Pp In Out HY) α),
      Skel.Prog.Budget
          (fun q =>
            match q with
            | Sum.inl (Frm.SH.approve a) => 1
            | x => 0)
          T 0 →
        Frm.Pre.offside F P uY V T ≤ 0
-/
#guard_msgs in #check Frm.Pre.offside_pin
/-- info: 'Frm.Pre.offside_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.offside_pin

-- At the group and field sizes of P-256 and secp256k1, ECDSA with the signer of the standards meets the premises of forge_guard
-- and forge_approved on program and algorithm for every V, with ε = 2^-252, and its standard source does not stop.
/--
info: Frm.Inv.ecdsa_guardable {Pt In HX HY K F G : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G] {u : List K}
  (pt : In → HX) {uY : List HY} {p q : Nat} [Lean.Grind.IsCharP K p] (hc : (p, q) ∈ [Frm.Inv.p256, Frm.Inv.secp256k1])
  (E : Frm.Inv.Curve F G q) (hu : Frm.Inv.All u) (hl : u.length = p) {g : G} (hg : g ≠ 0) (hs : HY → K) (hY : uY ≠ []) :
  have D := Frm.Inv.ecdsaLate u g (E.conv K) pt hs;
  have L := Frm.Inv.ecdsaStd u g (E.conv K) pt hs;
  Frm.Std.Guardable D.std (L.alg.stored D.kval fun x => x.fst) (fun x => Skel.Dist.map (fun x => x.snd) (D.slot x.fst))
    Frm.Inv.mkSlot some D.d uY L.sim (1 / 2 ^ 252)
-/
#guard_msgs in #check Frm.Inv.ecdsa_guardable
/-- info: 'Frm.Inv.ecdsa_guardable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_guardable

-- With the key 0, which key generation does not give, the signer of the standards stops if the hash value is 0.
/--
info: Frm.Inv.ecdsa_zero_stops {Pt In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (pt : In → HX)
  {uY : List HY} (g : G) (conv : G → K) (hs : HY → K) (m : In) {y : HY} (h0 : hs y = 0) :
  ¬Frm.Std.Total
      (((Frm.Inv.ecdsaStd u g conv pt hs).alg.stored (Frm.Inv.ecdsaLate u g conv pt hs).kval fun x => x.fst).at
        (0, 0, 0, 0))
      uY
-/
#guard_msgs in #check Frm.Inv.ecdsa_zero_stops
/-- info: 'Frm.Inv.ecdsa_zero_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_zero_stops

-- Boneh–Boyen with the signer that draws θ again meets the same premises, with ε = 1/|K|.
/--
info: Frm.Inv.bbStd_guardable {Pt In HX HY K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (pt : In → HX) {uY : List HY} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) (hY : uY ≠ []) :
  have D := Frm.Inv.bbStdCls u g₂ pt g sc;
  have L := Frm.Inv.bbStd u g₂ pt g sc;
  Frm.Std.Guardable D.std (L.alg.stored D.kval fun v => (v.fst, v.snd.fst))
    (fun x => Skel.Dist.map (fun x => x.snd) (D.slot (x.fst, x.snd.fst))) Frm.Inv.mkSlot some D.d uY L.sim (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Inv.bbStd_guardable
/-- info: 'Frm.Inv.bbStd_guardable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbStd_guardable

-- ECDSA with a public R meets the premises of Pre.forge_guard and Pre.forge_approved on program and scheme for every V, with
-- ε = 0.
/--
info: Frm.Inv.ecdsaTwo_guardable {Pt In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (pt : In → HX)
  {uY : List HY} (g : G) (conv : G → K) (hs : HY → K) (hY : uY ≠ []) :
  Frm.Pre.Total (Frm.Inv.ecdsaTwo u g conv pt hs) uY ∧
    Frm.Pre.Shape (Frm.Inv.ecdsaP conv pt hs) 1 ∧
      ∀ (V : K × K → In → Prop),
        Frm.Pre.FinSimOn (Frm.Inv.ecdsaP conv pt hs) (Frm.Inv.ecdsaTwo u g conv pt hs) V Frm.Inv.Pub.slot 1 uY
          Frm.Inv.simS 0
-/
#guard_msgs in #check Frm.Inv.ecdsaTwo_guardable
/-- info: 'Frm.Inv.ecdsaTwo_guardable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsaTwo_guardable

-- The signer of UOV and MAYO never stops exactly if every generated key has vinegar values of full rank.
/--
info: Frm.Oil.total_iff {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ []) (m : In) :
  Frm.Std.Total (S.alg Pt In) uY ↔ ∀ (k : Key), S.gen.Supp k → ∃ v, S.Full k (S.vin v)
-/
#guard_msgs in #check Frm.Oil.total_iff
/-- info: 'Frm.Oil.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.total_iff

-- If every generated key has vinegar values of full rank, UOV and MAYO meet the premises of forge_guard and forge_approved on
-- program and algorithm for every V, with ε = 0, and the standard source does not stop.
/--
info: Frm.Oil.guardable {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ []) [Nonempty In] {col : Key → V → J → U}
  (hc : S.Inv col) (hg : S.gen.mass = 1) (f : ∀ (k : Key), S.gen.Supp k → ∃ v, S.Full k (S.vin v)) :
  Frm.Std.Guardable ((S.mayo col).prog K) (S.alg Pt In) ((S.mayo col).slot K) Sum.inr some 2 uY (Frm.Key.Mayo.sim K) 0
-/
#guard_msgs in #check Frm.Oil.guardable
/-- info: 'Frm.Oil.guardable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.guardable

-- For UOV of every size, keys that are uniform among those with vinegar values of full rank are drawn with probability 1 and
-- meet those premises.
/--
info: Frm.Oil.uov_guardable {K Sa Pt In : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Frm.Mod K Sa] [Nonempty In]
  {v m : Nat} {salt : Skel.Dist Sa} (hs : salt.mass = 1) {uY : List (Fin m → K)} (hY : uY ≠ [])
  (any : Skel.Dist (Frm.Oil.UKey K (v + 1) m m)) :
  have S := Frm.Oil.uov (Frm.Ov.cond fun k => ∃ x, (Frm.Oil.uov any salt).Full k ((Frm.Oil.uov any salt).vin x)) salt;
  S.gen.mass = 1 ∧
    ∃ col,
      S.Inv col ∧
        Frm.Std.Guardable ((S.mayo col).prog K) (S.alg Pt In) ((S.mayo col).slot K) Sum.inr some 2 uY
          (Frm.Key.Mayo.sim K) 0
-/
#guard_msgs in #check Frm.Oil.uov_guardable
/-- info: 'Frm.Oil.uov_guardable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_guardable

-- Without a guard, Exec cannot realize F_alg. Take a program on reusable slots naming only the key, opening the key itself on
-- input true and a constant otherwise, and a scheme with unit output. If one simulator gives error δ for each fixed key of a
-- list ks of distinct keys, and some allowed set has an honest member, then δ ≥ 1 − 1/|ks|.
/--
info: Frm.Std.Ex.unguarded_fails {Pt HY : Type} {δ : Rat} {K : Type} (c : K) {ks : List K} (hn : ks.Nodup) (h0 : ks ≠ [])
  {uY : List HY} {P : Frm.Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W) (hc : P.cor i = false) (x0 : K)
  (D : K → Skel.Dist K) (mk : List Pt → Unit)
  {σ :
    Comp.Simu (Frm.EA Pt Bool (List Pt) ⊕ Frm.Std.SA Pt ⊕ Unit) (Frm.EC Pt Unit Bool K ⊕ (Unit ⊕ Bool) ⊕ HY)
      (Frm.FA Pt Bool Unit) (Frm.FC Pt Unit Bool Unit HY)}
  (r :
    ∀ (k : K),
      k ∈ ks →
        Comp.Realizes δ (Frm.ideal (Frm.Std.Ex.prg c) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) (fun x => ()) D mk 0))
          σ ((Frm.Std.Ex.alg (Skel.Dist.pure k)).res P false uY)) :
  1 - 1 / ↑ks.length ≤ δ
-/
#guard_msgs in #check Frm.Std.Ex.unguarded_fails
/-- info: 'Frm.Std.Ex.unguarded_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.Ex.unguarded_fails

-- A guard stops program and algorithm on inputs that fail it, and a cut program stops at the depth.
/--
info: Frm.Test.guards :
  have t := fun p m => Frm.HP.ret (decide (p < m));
  ((Frm.Std.guardPrg t (Frm.Test.prg true)).next 1 [7] 8 [] = (Frm.Test.prg true).next 1 [7] 8 [] ∧
      (Frm.Std.guardPrg t (Frm.Test.prg true)).next 1 [9] 8 [] = Frm.HP.ret none ∧
        (Frm.Std.guardPrg t (Frm.Test.prg true)).next 1 [9] 8 [0] = (Frm.Test.prg true).next 1 [9] 8 [0]) ∧
    ((Frm.Std.guardAlg t Frm.Test.alg).eval 5 8 = Skel.Prog.map some (Frm.Test.alg.eval 5 8) ∧
        (Frm.Std.guardAlg t Frm.Test.alg).eval 5 3 = Skel.Prog.ret none) ∧
      ((Frm.Pre.guardTwo t Frm.Test.two').fin 5 1 2 8 = Skel.Prog.map some (Frm.Test.two'.fin 5 1 2 8) ∧
          (Frm.Pre.guardTwo t Frm.Test.two').fin 5 1 2 3 = Skel.Prog.ret none) ∧
        (((Frm.Test.prg true).cut 1).next 1 [] 8 [] = (Frm.Test.prg true).next 1 [] 8 [] ∧
            ((Frm.Test.prg true).cut 1).next 1 [] 8 [0] = Frm.HP.ret none ∧
              ((Frm.Test.prg true).cut 1).next 1 [] 8 [0, 0] = Frm.HP.ret none) ∧
          (Frm.Test.prg true).Stops 3 ∧ ¬(Frm.Test.prg true).Stops 2
-/
#guard_msgs in #check Frm.Test.guards
/-- info: 'Frm.Test.guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.guards

-- The premises that an algorithm or a game does not stop hold for small schemes and fail for schemes that stop.
/--
info: Frm.Test.totals :
  have f := fun k m => if k = m then Skel.Prog.fail else Skel.Prog.ret 0;
  (Frm.Std.Total
        (have __src := Frm.Test.bit 0;
        { gen := __src.gen, pub := __src.pub, eval := fun k x => f k 6 })
        [7] ∧
      ¬Frm.Std.Total
          (have __src := Frm.Test.bit 0;
          { gen := __src.gen, pub := __src.pub, eval := f })
          [7]) ∧
    (Frm.Pre.Total
          (have __src := Frm.Test.bit' [];
          { gen := __src.gen, pub := __src.pub, pre := __src.pre, fin := fun k p x x_1 => f (k + p + x) 0,
            leaf := __src.leaf })
          [7] ∧
        ¬Frm.Pre.Total
            (have __src := Frm.Test.bit' [];
            { gen := __src.gen, pub := __src.pub, pre := __src.pre, fin := fun x x_1 => f, leaf := __src.leaf })
            [7]) ∧
      have R := fun k => (Frm.Test.alg.at k).res Frm.Test.pol true [7];
      Frm.Test.sec.Runs Frm.Test.pol true Frm.Test.alg.gen R
          (Skel.Prog.ask (Sum.inr (Sum.inl (Frm.CN.chal 1))) fun x => Skel.Prog.ret true) true ∧
        ¬Frm.Test.sec.Runs Frm.Test.pol true Frm.Test.alg.gen R
            (Skel.Prog.ask (Sum.inr (Sum.inr (Frm.FA.eval 1))) fun x => Skel.Prog.ret true) true
-/
#guard_msgs in #check Frm.Test.totals
/-- info: 'Frm.Test.totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.totals

/-! ## Unforgeability (Section 3) -/

-- Let each step of the program call H at most L times and the simulator at most c times. For any simulator σ of the MPC layer,
-- the EUF-CMA reduction running T with σ and the simulators of Theorems 5 and 8 makes at most qH calls of H and qS signing
-- calls, where qH bounds T's calls of H plus L+c per party activation, and qS bounds its activations.
/--
info: Frm.Ev.engine_budget {Pt Pb In Sl X O Out HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L c : Nat}
  (hL : Γ.Calls L) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (mk : List Pt → Pb) (idx : Sl → Option Nat) (n : Nat)
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (hc : ∀ (a : Sl) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c) (o0 : Out)
  (σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool))
  {T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.sCost 1 (L + c)) T qH) (h2 : Skel.Prog.Budget (Frm.sCost 0 1) T qS)
  (p : Pb) :
  have Z :=
    Frm.Ev.toCma
      (((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
            (Frm.Std.simStd Γ P mk idx n sim)).absorb
        T)
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ev.engine_budget
/-- info: 'Frm.Ev.engine_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_budget

-- Suppose each step of the program makes at most L calls of H and the output simulator at most c, and the adversary's calls of
-- H plus L + c per party activation total at most q_H, and its activations at most q_F. Then on every path the reduction to the
-- game with presignatures makes at most q_H calls of H and q_F calls of Fin.
/--
info: Frm.Pre.engine_budget {Pt Pb Pp In X O Out Sg HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {L c : Nat}
  (hL : Γ.Calls L) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (mk : List Pt → Pp → Pb) (n : Nat)
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (hc : ∀ (a : Nat) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c)
  (σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp))
  {T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg)}
  {qH qF : Nat} (h1 : Skel.Prog.Budget (Frm.sCost 1 (L + c)) T qH) (h2 : Skel.Prog.Budget (Frm.sCost 0 1) T qF)
  (p : Pb) :
  have Z :=
    Frm.Pre.toPre
      (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
            (Frm.Pre.simPre Γ P mk n sim)).absorb
        T)
      p;
  Skel.Prog.Budget Frm.Pre.gH Z qH ∧ Skel.Prog.Budget Frm.Pre.gF Z qF
-/
#guard_msgs in #check Frm.Pre.engine_budget
/-- info: 'Frm.Pre.engine_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_budget

-- In EUF-CMA, take an adversary that calls H once at x, then makes one signing call on m, and outputs g(p, H(x), b). Its
-- advantage equals the expectation over the key k of winning, under one lazily sampled H, this program: hash x, sign m with k,
-- output false if g's message is m, and otherwise verify under the public key of k.
/--
info: Frm.Pin.cma_one {K Pb In Out HX HY : Type} (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (uY : List HY) (x : HX) (m : In) (g : Pb → HY ⊕ Out → HY ⊕ Out → In × Out) :
  (Frm.cma F vf uY fun p =>
      Skel.Prog.ask (Sum.inl x) fun a => Skel.Prog.ask (Sum.inr m) fun b => Skel.Prog.ret (g p a b)) =
    F.gen.E fun k =>
      Frm.Pin.wins uY
        (Skel.Prog.ask x fun y =>
          (F.eval k m).bind fun o =>
            have r := g (F.pub k) (Sum.inl y) (Sum.inr o);
            if r.fst = m then Skel.Prog.ret false else vf (F.pub k) r.fst r.snd)
-/
#guard_msgs in #check Frm.Pin.cma_one
/-- info: 'Frm.Pin.cma_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.cma_one

-- In EUF-CMA, for any scheme and verifier, an adversary whose first call is a signing call on m and which finally outputs
-- message m has advantage exactly 0. What it does in between, including further calls and coins, does not matter.
/--
info: Frm.Pin.cma_asked {K Pb In Out HX HY : Type} (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (uY : List HY) (m : In) (B : Pb → HY ⊕ Out → Skel.Prog (HX ⊕ In) (HY ⊕ Out) Out) :
  (Frm.cma F vf uY fun p => Skel.Prog.ask (Sum.inr m) fun a => Skel.Prog.map (fun x => (m, x)) (B p a)) = 0
-/
#guard_msgs in #check Frm.Pin.cma_asked
/-- info: 'Frm.Pin.cma_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.cma_asked

-- Suppose that for every generated key k signing m gives s(k), with no coins or calls of H, and the verifier accepts s(k) on m′
-- ≠ m without calling H. Then the adversary that asks for a signature on m and outputs (m′, s(k)) wins EUF-CMA with probability
-- equal to the total probability of key generation.
/--
info: Frm.Pin.cma_won {K Pb In Out HX HY : Type} (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (uY : List HY) {m m' : In} (h : m' ≠ m) (s : K → Out)
  (he : ∀ (k : K), F.gen.Supp k → F.eval k m = Skel.Prog.ret (s k))
  (hv : ∀ (k : K), F.gen.Supp k → vf (F.pub k) m' (s k) = Skel.Prog.ret true) :
  (Frm.cma F vf uY fun x =>
      Skel.Prog.ask (Sum.inr m) fun a =>
        match a with
        | Sum.inr o => Skel.Prog.ret (m', o)
        | x => Skel.Prog.fail) =
    F.gen.mass
-/
#guard_msgs in #check Frm.Pin.cma_won
/-- info: 'Frm.Pin.cma_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.cma_won

-- In the game with presignatures, for any scheme, an adversary calling Fin(j,m₀), Pre j, Pre j, Fin(j,m), Fin(j,m₂) receives
-- the answers none, pp, none, the signature on m, none, and only m is recorded as signed. It wins with the expectation over the
-- key of losing if its output is m and otherwise the verifier's decision.
/--
info: Frm.Pin.preEuf_one {X Pb Pp In Out Sg HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool) (uY : List HY) (j : Nat) (m₀ m m₂ : In)
  (g : Pb → List (Frm.Pre.GA Pp Out HY) → In × Sg) :
  (Frm.Pre.preEuf F vf uY fun p =>
      Skel.Prog.ask (Sum.inr (Sum.inr (j, m₀))) fun a =>
        Skel.Prog.ask (Sum.inr (Sum.inl j)) fun b =>
          Skel.Prog.ask (Sum.inr (Sum.inl j)) fun c =>
            Skel.Prog.ask (Sum.inr (Sum.inr (j, m))) fun d =>
              Skel.Prog.ask (Sum.inr (Sum.inr (j, m₂))) fun e => Skel.Prog.ret (g p [a, b, c, d, e])) =
    F.gen.E fun k =>
      Frm.Pin.wins uY
        (Skel.Prog.coin (F.pre (F.leaf j k)) fun z =>
          (F.fin k z.fst z.snd m).bind fun o =>
            have r :=
              g (F.pub k)
                [Sum.inr (Sum.inr none), Sum.inr (Sum.inl (some z.fst)), Sum.inr (Sum.inl none),
                  Sum.inr (Sum.inr (some o)), Sum.inr (Sum.inr none)];
            if r.fst = m then Skel.Prog.ret false else vf (F.pub k) r.fst r.snd)
-/
#guard_msgs in #check Frm.Pin.preEuf_one
/-- info: 'Frm.Pin.preEuf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.preEuf_one

-- In the game with presignatures, for any scheme and verifier, an adversary whose first two calls are Pre j and then Fin on
-- (j,m), and which finally outputs m, wins with probability 0, whatever it does afterwards.
/--
info: Frm.Pin.preEuf_asked {X Pb Pp In Out Sg HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool) (uY : List HY) (j : Nat) (m : In)
  (B : Pb → Frm.Pre.GA Pp Out HY → Frm.Pre.GA Pp Out HY → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Pp Out HY) Sg) :
  (Frm.Pre.preEuf F vf uY fun p =>
      Skel.Prog.ask (Sum.inr (Sum.inl j)) fun a =>
        Skel.Prog.ask (Sum.inr (Sum.inr (j, m))) fun b => Skel.Prog.map (fun x => (m, x)) (B p a b)) =
    0
-/
#guard_msgs in #check Frm.Pin.preEuf_asked
/-- info: 'Frm.Pin.preEuf_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.preEuf_asked

-- For any resource, verification algorithm, corrupt set and allowed sets, and acceptance rule, take an approval x that alone
-- makes m accepted. An adversary whose first call is x and which outputs m forges with probability 0.
/--
info: Frm.Pin.forge_signed {Pt Pb In Out HX HY A : Type} (P : Frm.Pol Pt) (once : Bool)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) {C : Type} (R : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C)
  (x : Frm.Appr Pt In) (m : In) (hs : P.Signed once [x] m)
  (T : Frm.SB Pb HY ⊕ C → Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB Pb HY ⊕ C) (Pt × Out)) :
  Frm.forge P once vf R
      (Skel.Prog.ask (Sum.inl (Frm.SH.approve x)) fun a => Skel.Prog.map (fun r => (r.fst, m, r.snd)) (T a)) =
    0
-/
#guard_msgs in #check Frm.Pin.forge_signed
/-- info: 'Frm.Pin.forge_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.forge_signed

-- In the forgery game against F, fix a scripted adversary: it gives party j the key, makes one approval x, calls Eval(m) with m
-- accepted under x, and outputs party i with g of the answer. Its winning probability is the expectation over k←Gen of: loss if
-- i≠j or g's message is accepted, else verification under F.pub k with the same H.
/--
info: Frm.Pin.forge_one {K Pt Pb In Out HX HY : Type} (P : Frm.Pol Pt) (once : Bool)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) (F : Frm.Alg K Pb In Out HX HY) (uY : List HY) (i j : Pt)
  (x : Frm.Appr Pt In) (m : In) (hs : P.Signed once [x] m) (g : Frm.FC Pt Pb In Out HY → In × Out) :
  Frm.forge P once vf (F.res P once uY)
      (Skel.Prog.ask (Sum.inr (Frm.FA.give j)) fun x_1 =>
        Skel.Prog.ask (Sum.inl (Frm.SH.approve x)) fun x =>
          Skel.Prog.ask (Sum.inr (Frm.FA.eval m)) fun a =>
            Skel.Prog.ret
              (i,
                match a with
                | Sum.inr c => g c
                | x => g Frm.FC.unit)) =
    F.gen.E fun k =>
      Frm.Pin.wins uY
        ((F.eval k m).bind fun o =>
          have r := g (Frm.FC.out o);
          if i ≠ j ∨ P.Signed once [x] r.fst then Skel.Prog.ret false else vf (F.pub k) r.fst r.snd)
-/
#guard_msgs in #check Frm.Pin.forge_one
/-- info: 'Frm.Pin.forge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.forge_one

-- Take parties 0, 1, 2, with party 0 corrupt and {0,1,2} the only allowed set. Party 0's approval alone accepts nothing, even
-- with quorums of two distinct parties including an honest one. Party 1's approval alone accepts on reusable slots and on
-- one-time slots with quorums (via {0,1}), but not on one-time slots without quorums; there approvals of 1 and 2 suffice.
/--
info: Frm.Pin.signed_cases :
  (∀ (once : Bool),
      ¬Frm.Pin.three.Signed once [(0, (), none)] () ∧
        ¬(Frm.Late.quorumPol Frm.Pin.three Frm.Pin.twos).Signed once [(0, (), none)] ()) ∧
    Frm.Pin.three.Signed false [(1, (), none)] () ∧
      (Frm.Late.quorumPol Frm.Pin.three Frm.Pin.twos).Signed true [(1, (), none)] () ∧
        ¬Frm.Pin.three.Signed true [(1, (), none)] () ∧ Frm.Pin.three.Signed true [(1, (), none), (2, (), none)] ()
-/
#guard_msgs in #check Frm.Pin.signed_cases
/-- info: 'Frm.Pin.signed_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.signed_cases

-- In the game with presignatures, for every scheme, verifier and range of H, three adversaries win with probability 0. The
-- first draws presignature j, has Fin sign m on j and outputs a signature on m. The other two stop when Fin refuses: one calls
-- Fin a second time on j, the other calls Fin on j before Pre drew it.
/--
info: Frm.Pre.preEuf_spent {X Pb Pp In Out Sg HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool) (uY : List HY) {α : Type} (j : Nat) (m m' : In)
  (T : Pb → Pp → Out → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Pp Out HY) Sg)
  (U : Pb → Pp → Out → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Pp Out HY) α)
  (k : Pb → α → Out → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Pp Out HY) (In × Sg))
  (k' : Pb → Out → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Pp Out HY) (In × Sg)) :
  (Frm.Pre.preEuf F vf uY fun p =>
        Frm.Pre.preThen j fun z => Frm.Pre.finThen j m fun o => Skel.Prog.map (fun x => (m, x)) (T p z o)) =
      0 ∧
    (Frm.Pre.preEuf F vf uY fun p =>
          Frm.Pre.preThen j fun z =>
            Frm.Pre.finThen j m fun o => (U p z o).bind fun a => Frm.Pre.finThen j m' (k p a)) =
        0 ∧
      (Frm.Pre.preEuf F vf uY fun p => Frm.Pre.finThen j m (k' p)) = 0
-/
#guard_msgs in #check Frm.Pre.preEuf_spent
/-- info: 'Frm.Pre.preEuf_spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.preEuf_spent

-- gH charges one unit per call of H, and gF charges one unit per call of Fin, refused calls included. A program that makes the
-- same call of H, or the same call of Fin on (j, m), k times stays within budget n exactly when k ≤ n.
/--
info: Frm.Pre.costs_count {Pp In Out HX HY : Type} [Nonempty HY] (x : HX) (j : Nat) (m : In) (k n : Nat) :
  (Skel.Prog.Budget Frm.Pre.gH (Skel.Prog.times (Sum.inl x) k) n ↔ k ≤ n) ∧
    (Skel.Prog.Budget Frm.Pre.gF (Skel.Prog.times (Sum.inr (Sum.inr (j, m))) k) n ↔ k ≤ n)
-/
#guard_msgs in #check Frm.Pre.costs_count
/-- info: 'Frm.Pre.costs_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.costs_count

-- For Schnorr signatures over a finite field K with generator g ≠ 0, a key distribution that never yields 0 and a random-oracle
-- challenge uniform on K, an adversary given only the public key xg and making no oracle queries outputs a valid
-- message–signature pair with probability at most 1/|K|.
/--
info: Frm.Con.schnorr_blind {In HX K Y : Type} [Lean.Grind.Field K] [Arith.FinT K] [Frm.Mod K Y] (gen : Skel.Dist K)
  (h0 : ¬gen.Supp 0) {g : Y} (hg : g ≠ 0) (enc : Y → Y → In → HX) (B : Y → Skel.Prog HX K (In × Y × K))
  (hB : ∀ (y : Y), Skel.Prog.Budget (fun x => 1) (B y) 0) :
  Frm.Sig.ko (Frm.Sig.schnorr gen (Arith.univ K) id g enc) (Arith.univ K) B ≤ 1 / ↑(Arith.card K)
-/
#guard_msgs in #check Frm.Con.schnorr_blind
/-- info: 'Frm.Con.schnorr_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.schnorr_blind

-- Simulatability from the output is needed: take G over B on the standard source, with the program opening the key k on
-- reusable slots. If B allows opening v ↦ v 0, some honest i lies in an allowed W in B.Q, and every (pub(k), m, sg(k, m))
-- with k in the support of gen verifies without coins or calls of H, an explicit adversary forges on m ≠ m₀ with probability
-- equal to gen's total mass.
/--
info: Frm.Std.leak_forged {Pt Pb In X Out HX HY : Type} (G : Frm.Prg Pt Pb In (List Pt) X X HX HY) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X X) (hc : B.cor = P.cor) (gen : Skel.Dist X) (pub : X → Pb) (sg : X → In → Out)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (hv : ∀ (k : X) (m : In), gen.Supp k → vf (pub k) m (sg k m) = Skel.Prog.ret true) (D : X → Skel.Dist X)
  (mk : List Pt → Pb) (n : Nat) (uY : List HY) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W) (ho : P.ok W)
  (hQ : B.Q W) (ha : B.adm [0] fun v => v 0) {m₀ m : In} (hm : m ≠ m₀) :
  Frm.forge P false vf (Frm.scheme (Frm.Std.leak G) P uY ((Frm.box B).on (Frm.Std.stdSrc gen pub D mk n)))
      (Frm.Std.stealKey sg B.x0 i W m₀ m) =
    gen.mass
-/
#guard_msgs in #check Frm.Std.leak_forged
/-- info: 'Frm.Std.leak_forged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.leak_forged

-- A forgery counts only if the party named has the key, the verifier accepts with the same H and the input is not accepted.
/--
info: Frm.Test.forge_values :
  have T := fun i m =>
    Skel.Prog.ask (Sum.inr (Frm.FA.give 3)) fun x =>
      Skel.Prog.ask (Sum.inl (Frm.SH.approve (3, 8, none))) fun x =>
        Skel.Prog.ask (Sum.inl (Frm.SH.approve (3, 10, none))) fun x =>
          Skel.Prog.ask (Sum.inr (Frm.FA.eval 8)) fun a =>
            match a with
            | Sum.inr (Frm.FC.out o) => Skel.Prog.ret (i, m, o)
            | x => Skel.Prog.fail;
  have R := Frm.Test.alg.res Frm.Test.pol false [3, 4];
  Frm.forge Frm.Test.pol false Frm.Test.vf R (T 3 9) = 1 ∧
    Frm.forge Frm.Test.pol false Frm.Test.vf R (T 3 8) = 0 ∧
      Frm.forge Frm.Test.pol false Frm.Test.vf R (T 3 10) = 0 ∧
        Frm.forge Frm.Test.pol true Frm.Test.vf R (T 3 8) = 1 ∧
          Frm.forge Frm.Test.pol false Frm.Test.vf R (T 4 9) = 0 ∧
            Frm.forge Frm.Test.pol false Frm.Test.vf R (T 3 7) = 0
-/
#guard_msgs in #check Frm.Test.forge_values
/-- info: 'Frm.Test.forge_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.forge_values

-- Values of the EUF-CMA game for small adversaries.
/--
info: Frm.Test.cma_values :
  have B := fun m p =>
    Skel.Prog.ask (Sum.inr 8) fun a =>
      Skel.Prog.ask (Sum.inr 10) fun x =>
        Skel.Prog.ask (Sum.inl 9) fun x =>
          match a with
          | Sum.inr o => Skel.Prog.ret (m, p - 1, o.snd)
          | x => Skel.Prog.fail;
  Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] (B 9) = 1 ∧
    Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] (B 8) = 0 ∧
      Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] (B 10) = 0 ∧
        Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] (B 7) = 0 ∧
          (Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] fun x =>
                Skel.Prog.ask (Sum.inl 2) fun a =>
                  match a with
                  | Sum.inl y => Skel.Prog.ret (2, 5, 2, y)
                  | x => Skel.Prog.fail) =
              1 ∧
            (Frm.cma Frm.Test.alg Frm.Test.vf [3, 4] fun x => Skel.Prog.ret (2, 5, 2, 3)) = 1 / 2
-/
#guard_msgs in #check Frm.Test.cma_values
/-- info: 'Frm.Test.cma_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.cma_values

-- The answers of the game with presignatures, and the messages on which the adversary cannot win.
/--
info: Frm.Test.preEuf_values :
  have B := fun m p =>
    Skel.Prog.map (fun x => (m, p, x))
      (Comp.Tests.script
        [Sum.inr (Sum.inr (1, 2)), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2),
          Sum.inr (Sum.inr (1, 8)), Sum.inr (Sum.inr (1, 3)), Sum.inr (Sum.inr (2, 9)), Sum.inr (Sum.inr (1, 4)),
          Sum.inl 8]);
  have vf := fun p x o =>
    Skel.Prog.ask 8 fun y =>
      Skel.Prog.ask 9 fun z =>
        Skel.Prog.ret
          (p == 6 &&
            o ==
              (6,
                [Sum.inr (Sum.inr none), Sum.inr (Sum.inl (some 6)), Sum.inr (Sum.inl none), Sum.inr (Sum.inl (some 7)),
                  Sum.inr (Sum.inr (some [5, 6, 106, 8, y])), Sum.inr (Sum.inr none),
                  Sum.inr (Sum.inr (some [5, 7, 107, 9, z])), Sum.inr (Sum.inr none), Sum.inl y]));
  List.map (fun m => Frm.Pre.preEuf Frm.Test.two' vf [3, 4] (B m)) [1, 2, 3, 4, 8, 9] = [1, 1, 1, 1, 0, 0]
-/
#guard_msgs in #check Frm.Test.preEuf_values
/-- info: 'Frm.Test.preEuf_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.preEuf_values

-- The costs in the budgets count calls of H on either interface and calls of the algorithm.
/--
info: Frm.Test.costs :
  have l :=
    [Sum.inl (Frm.SH.hash 0), Sum.inr (Frm.FA.hash 0), Sum.inr (Frm.FA.eval 0), Sum.inl (Frm.SH.key 0),
      Sum.inr Frm.FA.pub];
  have l' :=
    [Sum.inl (Frm.SH.hash 0), Sum.inr (Frm.Pre.QA.hash 0), Sum.inr (Frm.Pre.QA.fin 0 0), Sum.inr (Frm.Pre.QA.pre 0),
      Sum.inl (Frm.SH.key 0)];
  have g := [Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr (0, 0))];
  List.map Frm.Ev.tHash l = [1, 1, 0, 0, 0] ∧
    List.map Frm.Ev.tEval l = [0, 0, 1, 0, 0] ∧
      List.map Frm.Pre.tH l' = [1, 1, 0, 0, 0] ∧
        List.map Frm.Pre.tF l' = [0, 0, 1, 0, 0] ∧ List.map Frm.Pre.gH g = [1, 0, 0] ∧ List.map Frm.Pre.gF g = [0, 0, 1]
-/
#guard_msgs in #check Frm.Test.costs
/-- info: 'Frm.Test.costs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Test.costs

-- The adversary in the weak game gets the key and the signatures and wins only outside the list, and the premise on approvals
-- covers all paths.
/--
info: Frm.Test.weak_values :
  have vf := fun p m o =>
    Skel.Prog.ask 0 fun y => Skel.Prog.ret (decide (m < 9) && p == 6 && o == (6, y, [(1, 15), (2, 25)]));
  have win := fun m =>
    Frm.Ev.weak (Skel.Dist.pure 5) (fun x => x + 1) (fun k m => (k, m, [])) vf [3, 4] [1, 2] fun p s =>
      Skel.Prog.ask 0 fun y => Skel.Prog.ret (m, p, y, List.map (fun x => (x.fst, x.snd.fst + 10 * x.snd.snd.fst)) s);
  (win 3 = 1 ∧ win 1 = 0 ∧ win 2 = 0 ∧ win 9 = 0) ∧
    (Frm.Ev.outside [1] vf 6 1 (0, 0, []) = Skel.Prog.ret false ∧
        Frm.Ev.outside [1] vf 6 2 (0, 0, []) = vf 6 2 (0, 0, [])) ∧
      have T := fun m =>
        Skel.Prog.ask (Sum.inl (Frm.SH.approve (0, 1, none))) fun a =>
          Skel.Prog.coin Comp.Tests.part fun b =>
            if (a && b) = true then
              Skel.Prog.ask (Sum.inl (Frm.SH.approve (0, m, none))) fun x =>
                Skel.Prog.ask (Sum.inr ()) fun x => Skel.Prog.ret ()
            else Skel.Prog.ret ();
      Frm.Ev.Only [1, 2] (T 2) ∧ ¬Frm.Ev.Only [1, 2] (T 3) ∧ ¬Frm.Ev.Only [2] (T 2)
-/
#guard_msgs in #check Frm.Test.weak_values
/-- info: 'Frm.Test.weak_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.weak_values

-- The costs in the budgets of the instances count calls of H on either interface, activations of parties, openings and
-- signatures.
/--
info: Frm.Test.costs_more :
  have l :=
    [Sum.inl (Frm.SH.hash 0), Sum.inl (Frm.SH.key 0), Sum.inr (Sum.inl (0, Frm.Act.next 0 0)),
      Sum.inr (Sum.inr (Sum.inl ())), Sum.inr (Sum.inr (Sum.inr 0))];
  have o :=
    [Sum.inl (Frm.SH.hash 0), Sum.inl (Frm.SH.key 0), Sum.inr (Frm.Con.OA.hash 0), Sum.inr (Frm.Con.OA.sign 0 0),
      Sum.inr Frm.Con.OA.pub];
  have q :=
    [Sum.inl (Frm.SH.hash 0), Sum.inl (Frm.SH.key 0), Sum.inr (Sum.inl (Frm.EA.opn 0 0)),
      Sum.inr (Sum.inl (Frm.EA.bind 0 0)), Sum.inr (Sum.inr (Sum.inr 0))];
  List.map Frm.Sig.tH l = [1, 0, 1, 0, 1] ∧
    List.map Frm.Sig.tA l = [0, 0, 1, 0, 0] ∧
      List.map (Frm.sCost 2 3) l = [2, 0, 3, 0, 2] ∧
        List.map Frm.Con.oH o = [1, 0, 1, 0, 0] ∧
          List.map Frm.Con.oS o = [0, 0, 0, 1, 0] ∧
            List.map Frm.Sig.cH q = [1, 0, 0, 0, 1] ∧ List.map Frm.Sig.cS q = [0, 0, 1, 0, 0]
-/
#guard_msgs in #check Frm.Test.costs_more
/-- info: 'Frm.Test.costs_more' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Test.costs_more

/-! ## Secrecy games (Section 3) -/

-- Take the single-party scheme whose key is uniform in a finite nonempty X and whose public key and outputs are constant. In
-- the key game, every adversary with hash, evaluation and challenge oracles outputs 1 with equal probability whether the
-- challenge is the key or a fresh uniform element of X, so its advantage is 0.
/--
info: Frm.Sec.blind_hides {In HX HY X : Type} [Arith.FinT X] [Nonempty X] (uY : List HY)
  (B : Unit → Skel.Prog (HX ⊕ In ⊕ Unit) (HY ⊕ Unit ⊕ X) Bool) :
  (Frm.Sec.keyGame X In HX HY).single (Frm.Sec.blind X In HX HY) uY B true =
    (Frm.Sec.keyGame X In HX HY).single (Frm.Sec.blind X In HX HY) uY B false
-/
#guard_msgs in #check Frm.Sec.blind_hides
/-- info: 'Frm.Sec.blind_hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.blind_hides

-- Degree-1 Shamir sharing over 𝔽₇ among parties 0, 1, 2 at points 1, 2, 3 puts every party in committee 0, hides the secret
-- from corrupt party 0, and lets honest parties 1 and 2 recover it for the single allowed set {0, 1, 2}.
/--
info: Frm.Sec.shamir7_fits :
  (∀ (i : Fin 3), Frm.Sec.shamir7.com i = 0) ∧
    (Frm.Sec.shamir7.Hides fun x => decide (x = 0)) ∧
      Frm.Sec.shamir7.Quorum (fun x => decide (x = 0)) fun x => x = [0, 1, 2]
-/
#guard_msgs in #check Frm.Sec.shamir7_fits
/-- info: 'Frm.Sec.shamir7_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.shamir7_fits

-- For the scheme whose key is a table of independent U-distributed values over a finite input set, with evaluation returning
-- the table entry, every adversary in the pseudorandomness game with challenge drawn from U has equal value for both bits. This
-- holds when U has total probability 1 and an enumeration without repeats lists all inputs.
/--
info: Frm.Sec.table_hides {In HX HY X : Type} {U : Skel.Dist X} {x0 : X} {u : List In} {uY : List HY} [Arith.FinT X]
  (hU : U.mass = 1) (hn : u.Nodup) (hm : ∀ (m : In), m ∈ u) (B : Unit → Skel.Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool) :
  (Frm.Sec.prf (Frm.Sec.table U x0 u HX HY) U).single (Frm.Sec.table U x0 u HX HY) uY B true =
    (Frm.Sec.prf (Frm.Sec.table U x0 u HX HY) U).single (Frm.Sec.table U x0 u HX HY) uY B false
-/
#guard_msgs in #check Frm.Sec.table_hides
/-- info: 'Frm.Sec.table_hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.table_hides

-- In the single-party secrecy game, take any scheme whose evaluation is deterministic and calls no hash. An adversary asks the
-- challenge q and an evaluation of m, in either order, and outputs 1. Its value is the probability, over the key and the
-- challenge answer y, that bad(q, y, m) fails.
/--
info: Frm.Sec.single_pin {In HX HY Pb K Out Q Y : Type} (G : Frm.Sec K In Q Y HX HY) (F : Frm.Alg K Pb In Out HX HY)
  (uY : List HY) {f : K → In → Out} (hF : ∀ (k : K) (m : In), F.eval k m = Skel.Prog.ret (f k m)) (q : Q) (m : In)
  (b : Bool) :
  have v := F.gen.E fun k => (Skel.Prog.run (Skel.lazy uY) (G.chal k b q) []).Pr fun r => decide ¬G.bad q r.fst m;
  G.single F uY
        (fun x =>
          Skel.Prog.ask (Sum.inr (Sum.inr q)) fun x => Skel.Prog.ask (Sum.inr (Sum.inl m)) fun x => Skel.Prog.ret true)
        b =
      v ∧
    G.single F uY
        (fun x =>
          Skel.Prog.ask (Sum.inr (Sum.inl m)) fun x => Skel.Prog.ask (Sum.inr (Sum.inr q)) fun x => Skel.Prog.ret true)
        b =
      v
-/
#guard_msgs in #check Frm.Sec.single_pin
/-- info: 'Frm.Sec.single_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.single_pin

-- In the secrecy game against the scheme as an oracle with the key fixed, take a guesser that asks the challenge q and gives
-- one honest approval a, in either order, and outputs 1. Its value is the probability, over the key and the challenge answer y,
-- that no input m with bad(q, y, m) is accepted under the approval list [a].
/--
info: Frm.Sec.real_pin {In HX HY Pt Pb K Out Q Y : Type} (G : Frm.Sec K In Q Y HX HY) (F : Frm.Alg K Pb In Out HX HY)
  (uY : List HY) (P : Frm.Pol Pt) (once : Bool) (q : Q) (a : Frm.Appr Pt In) (b : Bool) :
  have v :=
    F.gen.E fun k =>
      (Skel.Prog.run (Skel.lazy uY) (G.chal k b q) []).Pr fun r => decide ¬∃ m, G.bad q r.fst m ∧ P.Signed once [a] m;
  have R := fun k => (F.at k).res P once uY;
  G.real P once F.gen R
        (Skel.Prog.ask (Sum.inr (Sum.inl (Frm.CN.chal q))) fun x =>
          Skel.Prog.ask (Sum.inl (Frm.SH.approve a)) fun x => Skel.Prog.ret true)
        b =
      v ∧
    G.real P once F.gen R
        (Skel.Prog.ask (Sum.inl (Frm.SH.approve a)) fun x =>
          Skel.Prog.ask (Sum.inr (Sum.inl (Frm.CN.chal q))) fun x => Skel.Prog.ret true)
        b =
      v
-/
#guard_msgs in #check Frm.Sec.real_pin
/-- info: 'Frm.Sec.real_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.real_pin

-- By definition, the IND-CCA and IND-CPA games encrypt q.fst (b false) or q.snd (b true) under the public key on a challenge q.
-- CCA flags a later query exactly when it equals the challenge ciphertext, and CPA flags every query. The PRF game answers a
-- challenge q with F(k,q) when b is true, otherwise with a draw from a given distribution U, and flags queries equal to q.
/--
info: Frm.Sec.games_pin {In HX HY Pb K Out M : Type} (F : Frm.Alg K Pb In Out HX HY) (pub : K → Pb)
  (enc : Pb → M → Skel.Prog HX HY In) (U : Skel.Dist Out) :
  (∀ (q : M × M) (y m : In), (Frm.Sec.cca pub enc).bad q y m ↔ m = y) ∧
    (∀ (q : M × M) (y m : In), (Frm.Sec.cpa pub enc).bad q y m) ∧
      (∀ (q : In) (y : Out) (m : In), (Frm.Sec.prf F U).bad q y m ↔ m = q) ∧
        (∀ (k : K) (q : M × M),
            (Frm.Sec.cca pub enc).chal k false q = enc (pub k) q.fst ∧
              (Frm.Sec.cca pub enc).chal k true q = enc (pub k) q.snd) ∧
          (Frm.Sec.cpa pub enc).chal = (Frm.Sec.cca pub enc).chal ∧
            ∀ (k : K) (q : In),
              (Frm.Sec.prf F U).chal k false q = Skel.Prog.coin U Skel.Prog.ret ∧
                (Frm.Sec.prf F U).chal k true q = F.eval k q
-/
#guard_msgs in #check Frm.Sec.games_pin
/-- info: 'Frm.Sec.games_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.games_pin

-- Take the scheme whose key is uniform in a finite X and which publishes and outputs nothing. For each key k, a system equal to
-- F_alg at k, except that its adversary interface stops on any wrong guess of k, realizes F_alg at k with error 0. Yet an
-- adversary wins the key game with probability 1 against the real key and 1/|X| against a uniform value. This fails because the
-- system may stop.
/--
info: Frm.Sec.stop_wins {Pt In HX HY X : Type} [Arith.FinT X] [Nonempty X] (P : Frm.Pol Pt) (uY : List HY) :
  (∀ (k : X),
      Comp.Realizes 0 (Frm.Sec.fragile P uY k) { τ := Unit, t0 := (), step := fun x x_1 => Skel.Prog.ret ((), ()) }
        (((Frm.Sec.blind X In HX HY).at k).res P false uY)) ∧
    have T :=
      Skel.Prog.ask (Sum.inr (Sum.inl (Frm.CN.chal ()))) fun c =>
        match c with
        | Sum.inr (Sum.inl (Sum.inl y)) => Skel.Prog.ask (Sum.inr (Sum.inr y)) fun x => Skel.Prog.ret true
        | x => Skel.Prog.ret false;
    (Frm.Sec.keyGame X In HX HY).real P false (Unif.unifT X) (Frm.Sec.fragile P uY) T true = 1 ∧
      (Frm.Sec.keyGame X In HX HY).real P false (Unif.unifT X) (Frm.Sec.fragile P uY) T false = 1 / ↑(Arith.card X)
-/
#guard_msgs in #check Frm.Sec.stop_wins
/-- info: 'Frm.Sec.stop_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.stop_wins

-- Take two parties, one corrupt, and a standard source with key uniform in X and no other records. Against the parties'
-- protocol over the resource for openings, run a program with a reusable slot whose single map opens the key. An explicit
-- adversary in the key game outputs 1 with probability 1 against the real key and 1/|X| against a uniform value.
/--
info: Frm.Sec.leak_wins {HX HY X : Type} [Arith.FinT X] [Nonempty X] (Γ : Frm.Prg Bool Unit Unit (List Bool) X X HX HY)
  (uY : List HY) (x0 : X) :
  (Frm.Sec.keyGame X Unit HX HY).real Frm.Sec.pair false (Unif.unifT X) (Frm.Sec.leaking Γ uY x0) Frm.Sec.spy true = 1 ∧
    (Frm.Sec.keyGame X Unit HX HY).real Frm.Sec.pair false (Unif.unifT X) (Frm.Sec.leaking Γ uY x0) Frm.Sec.spy false =
      1 / ↑(Arith.card X)
-/
#guard_msgs in #check Frm.Sec.leak_wins
/-- info: 'Frm.Sec.leak_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.leak_wins

-- The first request fixes the challenge, which is void once a bad input is accepted.
/--
info: Frm.Test.challenger :
  Frm.Test.Says ((Frm.Test.sec.challenger Frm.Test.pol true 5 true).on (Frm.Test.alg.res Frm.Test.pol true [7]))
    [Frm.Test.adv (Sum.inl Frm.CN.void) (Sum.inl (Sum.inr false)),
      Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl (Frm.CN.chal 1)) (Sum.inl (Sum.inl [5, 1, 1, 7])),
      Frm.Test.adv (Sum.inl (Frm.CN.chal 2)) (Sum.inl (Sum.inl [5, 1, 1, 7])),
      Frm.Test.adv (Sum.inl Frm.CN.void) (Sum.inl (Sum.inr false)),
      Frm.Test.hon (Frm.SH.approve (3, 9, none)) Frm.SB.unit, Frm.Test.hon (Frm.SH.approve (4, 9, none)) Frm.SB.unit,
      Frm.Test.hon (Frm.SH.hash 1) (Frm.SB.y 7), Frm.Test.adv (Sum.inl Frm.CN.void) (Sum.inl (Sum.inr false)),
      Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
      Frm.Test.adv (Sum.inl Frm.CN.void) (Sum.inl (Sum.inr true)),
      Frm.Test.adv (Sum.inr (Frm.FA.eval 8)) (Sum.inr (Frm.FC.out (5, 8, 7))),
      Frm.Test.adv (Sum.inl (Frm.CN.chal 3)) (Sum.inl (Sum.inl [5, 1, 1, 7]))]
-/
#guard_msgs in #check Frm.Test.challenger
/-- info: 'Frm.Test.challenger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.challenger

-- Values of the games that hide a bit: a guess counts unless a bad input is accepted or evaluated.
/--
info: Frm.Test.sec_values :
  have T := fun m =>
    Skel.Prog.ask (Sum.inr (Sum.inl (Frm.CN.chal 1))) fun a =>
      Skel.Prog.ask (Sum.inl (Frm.SH.approve (3, m, none))) fun x =>
        Skel.Prog.ret
          (match a with
          | Sum.inr (Sum.inl (Sum.inl y)) => y == [5, 1, 1, 7]
          | x => false);
  have B := fun m p =>
    Skel.Prog.map
      (fun l =>
        p == 6 &&
          l ==
            [Sum.inr (Sum.inl (5, m, 7)), Sum.inr (Sum.inr [5, 1, 1, 7]), Sum.inr (Sum.inr [5, 1, 1, 7]),
              Sum.inr (Sum.inl (5, 3, 7)), Sum.inl 7])
      (Comp.Tests.script
        [Sum.inr (Sum.inl m), Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 2), Sum.inr (Sum.inl 3), Sum.inl 1]);
  have real := fun once =>
    Frm.Test.sec.real Frm.Test.pol once Frm.Test.alg.gen fun k => (Frm.Test.alg.at k).res Frm.Test.pol once [7];
  real false (T 9) true = 1 ∧
    real false (T 9) false = 0 ∧
      real false (T 8) true = 0 ∧
        real true (T 8) true = 1 ∧
          Frm.Test.sec.single Frm.Test.alg [7] (B 9) true = 1 ∧
            Frm.Test.sec.single Frm.Test.alg [7] (B 9) false = 0 ∧ Frm.Test.sec.single Frm.Test.alg [7] (B 8) true = 0
-/
#guard_msgs in #check Frm.Test.sec_values
/-- info: 'Frm.Test.sec_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.sec_values

-- The challenge is formed with the H that honest callers and the adversary see.
/--
info: Frm.Test.challenger_hash
  (G : List (Frm.SB Nat Nat ⊕ (List Nat ⊕ Bool) ⊕ Frm.FC Nat Nat Nat (Nat × Nat × Nat) Nat) → Rat) :
  ((Comp.Tests.script
              [Sum.inr (Sum.inl (Frm.CN.chal 1)), Sum.inl (Frm.SH.hash 1), Sum.inr (Sum.inr (Frm.FA.hash 1))]).out
          ((Frm.Test.sec.challenger Frm.Test.pol true 5 false).on (Frm.Test.alg.res Frm.Test.pol true [3, 4])).sys).E
      G =
    (Skel.Dist.unif [3, 4]).E fun a =>
      G [Sum.inr (Sum.inl (Sum.inl [5, 0, 1, a])), Sum.inl (Frm.SB.y a), Sum.inr (Sum.inr (Frm.FC.y a))]
-/
#guard_msgs in #check Frm.Test.challenger_hash
/-- info: 'Frm.Test.challenger_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.challenger_hash

-- In the game for the VRF the challenge is void if its input is evaluated, and not otherwise.
/--
info: Frm.Test.vrf_bad {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY) (e : G → HX)
  (uY : List HY) (q m : In) (y : HY) : (V.game e uY).bad q y m ↔ m = q
-/
#guard_msgs in #check Frm.Test.vrf_bad
/-- info: 'Frm.Test.vrf_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.vrf_bad

/-! ## Evaluation (Section 4) -/

-- For a bilinear pairing E, every key x, input m and random-oracle table, with H hashing into G₁, the BLS signature σ = x·H(m)
-- passes the check E(σ, g₂) = E(H(m), x·g₂) with probability 1.
/--
info: Frm.Ev.bls_correct {In K G₁ G₂ Gt HX : Type} [Lean.Grind.CommRing K] [Frm.Mod K G₁] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G₁ G₂ Gt) (gen : Skel.Dist K) (g₂ : G₂) (enc : G₂ → In → HX) {uY : List G₁} (hY : uY ≠ []) (x : K)
  (m : In) (τ : Skel.Table HX G₁) : (Frm.Ev.bls gen g₂ enc).alg.pass (Frm.Ev.blsVf₂ E g₂ enc) uY x m τ = 1
-/
#guard_msgs in #check Frm.Ev.bls_correct
/-- info: 'Frm.Ev.bls_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.bls_correct

-- For every key x, randomness r, message μ and proof π, decrypting the ElGamal ciphertext (r·g, μ + r·x·g, π) runs the validity
-- test. It returns μ if the test passes and nothing otherwise. The statement does not claim that the test passes on honest
-- ciphertexts.
/--
info: Frm.Ev.elgamal_decrypts {Pr K G HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (gen : Skel.Dist K) (g : G)
  (valid : G → G × G × Pr → Frm.HP HX HY Bool) (x r : K) (μ : G) (π : Pr) :
  have c := Frm.Ev.encrypt g (Frm.Mod.smul x g) μ r;
  (Frm.Ev.elgamal gen g valid).alg.eval x (c.fst, c.snd, π) =
    Skel.Prog.map (fun b => if b = true then some μ else none) (valid (Frm.Mod.smul x g) (c.fst, c.snd, π)).prog
-/
#guard_msgs in #check Frm.Ev.elgamal_decrypts
/-- info: 'Frm.Ev.elgamal_decrypts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.elgamal_decrypts

-- Let (d, N, e) be an RSA key with N > 0 and e·d = 1 + l·t, where l is a universal exponent for the units mod N. After any
-- FDH-RSA signature σ = H(m)^d mod N, if H(m) is coprime to N, the verifier accepts σ with probability 1 and leaves the
-- random-oracle table unchanged.
/--
info: Frm.Ev.rsa_correct {In HX : Type} {gen : Skel.Dist (Int × Int × Int)} (enc : Nat × Nat → In → HX) {k : Int × Int × Int}
  (hk : Frm.Ev.RsaKey k) (uY : List Nat) (m : In) (τ : Skel.Table HX Nat) {σ : Nat} {τ' : Skel.Table HX Nat}
  (h : (Skel.Prog.run (Skel.lazy uY) ((Frm.Ev.fdh gen enc).eval k m) τ).Supp (σ, τ')) :
  ∃ y,
    Skel.look τ' (enc ((Frm.Ev.fdh gen enc).pub k) m) = some y ∧
      (y.gcd k.snd.fst.toNat = 1 →
        ∀ (G : Bool × Skel.Table HX Nat → Rat),
          (Skel.Prog.run (Skel.lazy uY) (Frm.Ev.rsaVf enc ((Frm.Ev.fdh gen enc).pub k) m σ) τ').E G = G (true, τ'))
-/
#guard_msgs in #check Frm.Ev.rsa_correct
/-- info: 'Frm.Ev.rsa_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_correct

-- Suppose p, q ≥ 3 satisfy xᵖ⁻¹ ≡ 1 (mod p) for every x not divisible by p, and likewise for q, so both are primes. Suppose
-- also that p and q are coprime and e·d mod lcm(p−1, q−1) = 1. Then (d, N = pq, e) meets the premise on RSA keys: N > 0 and e·d
-- = 1 + l·t for some l with aˡ ≡ 1 (mod N) for every a coprime to N.
/--
info: Frm.Ev.rsaKey_primes {p q d e : Nat} [hp : Arith.PrimeMod p] [hq : Arith.PrimeMod q] (c : p.Coprime q)
  (ed : e * d % (p - 1).lcm (q - 1) = 1) : Frm.Ev.RsaKey (↑d, ↑(p * q), ↑e)
-/
#guard_msgs in #check Frm.Ev.rsaKey_primes
/-- info: 'Frm.Ev.rsaKey_primes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsaKey_primes

-- Let (x, n, l, μ) be a Paillier key with n > 1, l a universal exponent for the units mod n, lμ ≡ 1 mod n, x ≡ 1 mod n and l ∣
-- x. For m < n and r coprime to n, the scheme as an oracle (coprimality test, then decryption) returns m on (1+n)^m r^n mod n²,
-- without calling H.
/--
info: Frm.Ev.pai_correct {HX HY : Type} {gen : Skel.Dist (Int × Int × Int × Int)} {k : Int × Int × Int × Int}
  (hk : Frm.Ev.PaiKey k) {m r : Nat} (hm : m < k.snd.fst.toNat) (hr : r.gcd k.snd.fst.toNat = 1) :
  (Frm.Ev.paillier gen).alg.eval k (Frm.Ev.paiEnc k.snd.fst.toNat m r) = Skel.Prog.ret (some m)
-/
#guard_msgs in #check Frm.Ev.pai_correct
/-- info: 'Frm.Ev.pai_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_correct

-- Take three parties, party 2 corrupt, allowed set {0,1,2}, and RSA-FDH over the MPC layer with ideal tags and a dealer using
-- 2-of-3 replicated ℤ-sharing with masks uniform in [0,B)³, B>0. With RSA keys, the benign one-round run reveals through the
-- relay a value passing σ<N, σᵉ≡H(m) mod N with probability at least 1−η, where η is the probability, over the key and a
-- uniform H-value, that the H-value is not coprime to N.
/--
info: Frm.Ev.rsa_dealer_runs {In Nm HX : Type} {gen : Skel.Dist (Int × Int × Int)}
  (hk : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k) (hg : gen.mass = 1) {B : Nat} (hB : 0 < B)
  (enc : Nat × Nat → In → HX) {uY : List Nat} (hY : uY ≠ []) (nm : Nm) (m : In) (mk : List (Fin 3) → Nat × Nat) :
  have Bx := Frm.Ev.linBox Int Frm.Ev.pol3.cor Frm.Ev.pol3.ok (0, 0, 0);
  have V := List.filter (fun i => !Frm.Ev.pol3.cor i) [0, 1, 2];
  1 ≤
    Frm.Ev.pr
        (Frm.scheme ((Frm.Ev.rsa gen enc).prg false 0) Frm.Ev.pol3 uY
          (Frm.Lss.engine Frm.Ev.rep3 Bx
            (Frm.Dl.dealer Frm.Ev.rep3 Frm.Ev.pol3.cor (Frm.Lss.coins Int (Frm.Ev.cube B) 2) gen
              (Frm.Ev.fdh gen enc).pub (fun x => Skel.Dist.pure (0, 0, 0)) mk 0)))
        ((((Frm.Live.lssRelay Frm.Ev.rep3 Frm.Ev.pol3.cor (Frm.Lab (Nm × List (Fin 3)) In) (Int × Int × Int)
                      Frm.Ev.Units (Frm.Std.SA (Fin 3)) (Nat × Nat ⊕ Bool)).left
                  HX Nat).right
              (Fin 3 × Frm.Act (Nm × List (Fin 3)) In) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setup V [0, 1, 2] none) false V none (nm, [0, 1, 2]) m 1
            (Frm.Ev.first fun pk σ => Frm.Ev.rsaVf enc pk m ↑(σ pk.fst).val))) +
      Frm.Ev.nonUnit gen uY
-/
#guard_msgs in #check Frm.Ev.rsa_dealer_runs
/-- info: 'Frm.Ev.rsa_dealer_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_dealer_runs

-- If a layer R with relay ρ is complete with error δ for ℤ-linear maps on a standard source, then RSA-FDH on R passes
-- verification (σ<N, σᵉ≡H(m) mod N) with probability at least 1−δ−η, where η is the probability, over the key and a uniform
-- H-value, that the H-value is not coprime to N. This holds in the benign one-round run on an allowed set W with an honest
-- member, with RSA keys.
/--
info: Frm.Ev.rsa_complete {Pt In Nm HX A' C' : Type} {δ : Rat} (P : Frm.Pol Pt) {Q : List Pt → Prop} {W : List Pt}
  (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i, i ∈ W ∧ P.cor i = false) {gen : Skel.Dist (Int × Int × Int)}
  (hk : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k) (hg : gen.mass = 1) (enc : Nat × Nat → In → HX)
  {uY : List Nat} (hY : uY ≠ []) (nm : Nm) (m : In) (D : Int × Int × Int → Skel.Dist (Int × Int × Int))
  (mk : List Pt → Nat × Nat)
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units) (Frm.BB (Nat × Nat) Frm.Ev.Units) A'
      C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units ⊕ Nat × Nat ⊕ Bool) A' C'}
  (c :
    Frm.Live.Complete δ (Frm.Ev.linBox Int P.cor Q (0, 0, 0)) (Frm.Std.stdSrc gen (Frm.Ev.fdh gen enc).pub D mk 0) R
      ρ) :
  have V := List.filter (fun i => !P.cor i) W;
  1 ≤
    Frm.Ev.pr (Frm.scheme ((Frm.Ev.rsa gen enc).prg false 0) P uY R)
          (((ρ.left HX Nat).right (Pt × Frm.Act (Nm × List Pt) In) Unit).absorb
            (Frm.Live.honestRun (Frm.Live.setup V W none) false V none (nm, W) m 1
              (Frm.Ev.first fun pk σ => Frm.Ev.rsaVf enc pk m ↑(σ pk.fst).val))) +
        δ +
      Frm.Ev.nonUnit gen uY
-/
#guard_msgs in #check Frm.Ev.rsa_complete
/-- info: 'Frm.Ev.rsa_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_complete

-- If every key has a modulus N = pq with primes p, q ≥ P > 0, a value uniform in [0, M), M > 0, fails to be coprime to N with
-- probability at most 2/P + 2/M.
/--
info: Frm.Ev.nonUnit_le {gen : Skel.Dist (Int × Int × Int)} {P M : Nat} (hP : 0 < P) (hM : 0 < M)
  (h :
    ∀ (k : Int × Int × Int),
      gen.Supp k → ∃ p q, Arith.PrimeMod p ∧ Arith.PrimeMod q ∧ P ≤ p ∧ P ≤ q ∧ k.snd.fst.toNat = p * q) :
  Frm.Ev.nonUnit gen (List.range M) ≤ 2 / ↑P + 2 / ↑M
-/
#guard_msgs in #check Frm.Ev.nonUnit_le
/-- info: 'Frm.Ev.nonUnit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.nonUnit_le

-- If every key has a modulus N = pq with primes p, q ≥ 2¹⁰²³ and M ≥ 2²⁰⁴⁰, a value uniform in [0, M) fails to be coprime to N
-- with probability at most 2⁻¹⁰²¹, and at least 1/M, so such a range does not consist of units.
/--
info: Frm.Ev.nonUnit_2048 {gen : Skel.Dist (Int × Int × Int)} (hg : gen.mass = 1) {M : Nat} (hM : 2 ^ 2040 ≤ M)
  (h :
    ∀ (k : Int × Int × Int),
      gen.Supp k → ∃ p q, Arith.PrimeMod p ∧ Arith.PrimeMod q ∧ 2 ^ 1023 ≤ p ∧ 2 ^ 1023 ≤ q ∧ k.snd.fst.toNat = p * q) :
  Frm.Ev.nonUnit gen (List.range M) ≤ 1 / 2 ^ 1021 ∧ 1 / ↑M ≤ Frm.Ev.nonUnit gen (List.range M)
-/
#guard_msgs in #check Frm.Ev.nonUnit_2048
/-- info: 'Frm.Ev.nonUnit_2048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.nonUnit_2048

-- If a layer R with relay ρ is complete with error δ for linear maps on a standard source, then BLS on R passes
-- e(σ,g₂)=e(H(pk,m),pk) with probability at least 1−δ. This holds in the benign one-round run on an allowed set W with an
-- honest member, for any bilinear nondegenerate pairing.
/--
info: Frm.Ev.bls_complete {Pt In Nm HX A' C' : Type} {δ : Rat} (P : Frm.Pol Pt) {Q : List Pt → Prop} {W : List Pt}
  (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i, i ∈ W ∧ P.cor i = false) {K G₁ G₂ Gt : Type}
  [Lean.Grind.CommRing K] [Frm.Mod K G₁] [Frm.Mod K G₂] [Frm.Mod K Gt] (E : Frm.Pairing K G₁ G₂ Gt) {gen : Skel.Dist K}
  (hg : gen.mass = 1) (g₂ : G₂) (enc : G₂ → In → HX) {uY : List G₁} (hY : uY ≠ []) (nm : Nm) (m : In)
  (D : K → Skel.Dist K) (mk : List Pt → G₂)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab (Nm × List Pt) In) K G₁) (Frm.BB G₂ G₁) A' C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ G₂ ⊕ Bool) A' C'}
  (c : Frm.Live.Complete δ (Frm.Ev.linBox K P.cor Q 0) (Frm.Std.stdSrc gen (Frm.Ev.bls gen g₂ enc).pub D mk 0) R ρ) :
  have V := List.filter (fun i => !P.cor i) W;
  1 ≤
    Frm.Ev.pr (Frm.scheme ((Frm.Ev.bls gen g₂ enc).prg false 0) P uY R)
        (((ρ.left HX G₁).right (Pt × Frm.Act (Nm × List Pt) In) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setup V W none) false V none (nm, W) m 1
            (Frm.Ev.first fun pk σ => Frm.Ev.blsVf₂ E g₂ enc pk m (some σ)))) +
      δ
-/
#guard_msgs in #check Frm.Ev.bls_complete
/-- info: 'Frm.Ev.bls_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.bls_complete

-- Suppose the resource for verified sums with ℤ-linear requests, over a standard source with fixed Paillier key and no further
-- records, realizes R with error δ. Threshold Paillier decryption over R with a scripted benign network releases 1+mn ∈
-- (ℤ/n²)^× in round one with probability ≥ 1−δ. This needs W to be an allowed quorum without repeats, with an honest member.
-- W's honest members approve and begin on an encryption of m<n, gcd(r,n)=1.
/--
info: Frm.Ev.pai_complete {Pt Nm HX HY A' C' : Type} {δ : Rat} (P : Frm.Pol Pt) {Q : List Pt → Prop} {W : List Pt}
  (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i, i ∈ W ∧ P.cor i = false) {k : Int × Int × Int × Int}
  (hk : Frm.Ev.PaiKey k) {uY : List HY} (nm : Nm) {m r : Nat} (hm : m < k.snd.fst.toNat)
  (hr : r.gcd k.snd.fst.toNat = 1) (D : Int × Int × Int × Int → Skel.Dist (Int × Int × Int × Int)) (mk : List Pt → Nat)
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Frm.Ev.Units) (Frm.BB Nat Frm.Ev.Units) A'
      C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Frm.Ev.Units ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Frm.Ev.Units ⊕ Nat ⊕ Bool) A' C'}
  (c :
    Frm.Live.Complete δ (Frm.Ev.linBox Int P.cor Q (0, 0, 0, 0))
      (Frm.Std.stdSrc (Skel.Dist.pure k) (fun x => x.snd.fst.toNat) D mk 0) R ρ) :
  have V := List.filter (fun i => !P.cor i) W;
  1 ≤
    Frm.Ev.pr (Frm.scheme ((Frm.Ev.paillier (Skel.Dist.pure k)).prg false 0) P uY R)
        (((ρ.left HX HY).right (Pt × Frm.Act (Nm × List Pt) Nat) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setup V W none) false V none (nm, W) (Frm.Ev.paiEnc k.snd.fst.toNat m r) 1
            (Frm.Ev.first fun n v => Skel.Prog.ret (decide (v = Frm.Ev.unitAt (n * n) (1 + m * n)))))) +
      δ
-/
#guard_msgs in #check Frm.Ev.pai_complete
/-- info: 'Frm.Ev.pai_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_complete

-- In the RSA-FDH evaluation program, every map requested after any hash answer h is v ↦ h^d in (ℤ/N)^×, where d is the first
-- coordinate of record 0. This map is ℤ-linear and reads only record 0, so it passes the admissibility test of the resource
-- with ℤ-linear requests.
/--
info: Frm.Ev.rsa_lin {Pt In Nm HX : Type} (gen : Skel.Dist (Int × Int × Int)) (enc : Nat × Nat → In → HX) (once : Bool)
  (a : Nm × List Pt) (p : List (Nat × Nat)) (m : In) (vs : List Frm.Ev.Units) :
  Frm.Std.All (fun o => ∀ (φ : (Nat → Int × Int × Int) → Frm.Ev.Units), o = some φ → Frm.Lin Int [0] φ)
    (((Frm.Ev.rsa gen enc).prg once 0).next a p m vs)
-/
#guard_msgs in #check Frm.Ev.rsa_lin
/-- info: 'Frm.Ev.rsa_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_lin

-- In the threshold Paillier decryption program, every requested map is v ↦ m^x in (ℤ/n²)^×, where x is the first coordinate of
-- record 0 and m is a ciphertext coprime to n. This map is ℤ-linear and reads only record 0, so it passes the admissibility
-- test of the resource with ℤ-linear requests.
/--
info: Frm.Ev.pai_lin {Pt Nm HX HY : Type} (gen : Skel.Dist (Int × Int × Int × Int)) (once : Bool) (a : Nm × List Pt)
  (p : List Nat) (m : Nat) (vs : List Frm.Ev.Units) :
  Frm.Std.All (fun o => ∀ (φ : (Nat → Int × Int × Int × Int) → Frm.Ev.Units), o = some φ → Frm.Lin Int [0] φ)
    (((Frm.Ev.paillier gen).prg once 0).next a p m vs)
-/
#guard_msgs in #check Frm.Ev.pai_lin
/-- info: 'Frm.Ev.pai_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_lin

-- For every key distribution over K, generator g₂ and encoding of inputs into the hash oracle, the BLS evaluation opens the map
-- x ↦ x·h after its single query, where h is the oracle's answer in G. This map is K-linear in the key for every answer h.
/--
info: Frm.Ev.bls_linear {In HX K G G₂ : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] [Frm.Mod K G₂] (gen : Skel.Dist K)
  (g₂ : G₂) (enc : G₂ → In → HX) : (Frm.Ev.bls gen g₂ enc).Linear K
-/
#guard_msgs in #check Frm.Ev.bls_linear
/-- info: 'Frm.Ev.bls_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.bls_linear

-- For every validity test on ciphertexts (c₁, c₂, π), given as any program that queries the oracle, ElGamal decryption opens
-- the map x ↦ x·c₁ when the test accepts and opens nothing when it rejects. Every map it opens is K-linear in the key.
/--
info: Frm.Ev.elgamal_linear {HX HY K G Pr : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (gen : Skel.Dist K) (g : G)
  (valid : G → G × G × Pr → Frm.HP HX HY Bool) : (Frm.Ev.elgamal gen g valid).Linear K
-/
#guard_msgs in #check Frm.Ev.elgamal_linear
/-- info: 'Frm.Ev.elgamal_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.elgamal_linear

-- The tuple (x, n, λ, μ) = (16, 15, 4, 4) satisfies the Paillier key condition: n > 1, a⁴ ≡ 1 (mod 15) for every a coprime to
-- 15, λμ = 16 ≡ 1 (mod 15), x ≡ 1 (mod 15), and λ divides x.
/--
info: Frm.Ev.pai_example : Frm.Ev.PaiKey (16, 15, 4, 4)
-/
#guard_msgs in #check Frm.Ev.pai_example
/-- info: 'Frm.Ev.pai_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_example

-- For a bilinear pairing E with E(a,b)=0 only if a=0 or b=0, a generator g₂ ≠ 0 and public key x·g₂, the BLS verifier on a
-- signature σ makes the same oracle query and, for every answer h, accepts exactly when σ = x·h. This is a correctness and
-- uniqueness fact, not unforgeability.
/--
info: Frm.Ev.bls_unique {In HX K G₁ G₂ Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G₁] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G₁ G₂ Gt) {g₂ : G₂} (hg : g₂ ≠ 0) (enc : G₂ → In → HX) (x : K) (m : In) (σ : G₁) :
  Frm.Ev.blsVf₂ E g₂ enc (Frm.Mod.smul x g₂) m (some σ) =
    Skel.Prog.ask (enc (Frm.Mod.smul x g₂) m) fun h => Skel.Prog.ret (decide (σ = Frm.Mod.smul x h))
-/
#guard_msgs in #check Frm.Ev.bls_unique
/-- info: 'Frm.Ev.bls_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.bls_unique

-- If every unit a modulo N satisfies a^l ≡ 1, e·d = 1 + l·t with e > 0, and h is coprime to N, then σ is a reduced residue with
-- σ^e ≡ h (mod N) exactly when σ = h^d mod N. Hash values sharing a factor with N are not covered.
/--
info: Frm.Ev.rsa_unique {d N e l t h σ : Nat} (p : 0 < N) (k : Frm.Ev.Kills N l) (ed : e * d = 1 + l * t) (he : 0 < e)
  (g : h.gcd N = 1) : σ < N ∧ σ ^ e % N = h % N ↔ σ = h ^ d % N
-/
#guard_msgs in #check Frm.Ev.rsa_unique
/-- info: 'Frm.Ev.rsa_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_unique

-- For an evaluation scheme whose output is empty and whose opening is the secret key itself, a public-key map that is injective
-- on the support of Gen lets the back map recompute the opening from public data. This back map inverts the public key by
-- classical choice, so the condition holds trivially and has force only when back must be efficient.
/--
info: Frm.Ev.Fev.leak_back {Pb In X HX HY : Type} (gen : Skel.Dist X) {pub : X → Pb}
  (h : ∀ (k k' : X), gen.Supp k → gen.Supp k' → pub k = pub k' → k = k') (x0 : X) : (Frm.Ev.Fev.leak gen pub x0).Back
-/
#guard_msgs in #check Frm.Ev.Fev.leak_back
/-- info: 'Frm.Ev.Fev.leak_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Fev.leak_back

-- For Paillier with modulus n > 1, let l < n satisfy aˡ ≡ 1 mod n for every a coprime to n, and let r be coprime to n. Put l′ =
-- L(Enc(1;r)ˡ mod n²) and let l′μ ≡ 1 mod n. Then decryption with l′ and μ returns m from Enc(m;s) for every m < n and every s
-- coprime to n.
/--
info: Frm.Ev.pai_leak_decrypts {n l r μ m s : Nat} (h : 1 < n) (kl : Frm.Ev.Kills n l) (hl : l < n) (hr : r.gcd n = 1)
  (hm : m < n) (hs : s.gcd n = 1) :
  have l' := (Frm.Ev.paiEnc n 1 r ^ l % (n * n) - 1) / n;
  l' * μ % n = 1 → Frm.Ev.paiDec n l' μ (Frm.Ev.paiEnc n m s) = m
-/
#guard_msgs in #check Frm.Ev.pai_leak_decrypts
/-- info: 'Frm.Ev.pai_leak_decrypts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_leak_decrypts

-- BLS verifiers refuse a missing signature, ElGamal decrypts valid ciphertexts only and Paillier decrypts units only.
/--
info: Frm.Test.evaluation_values {K G₁ G₂ Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G₁] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G₁ G₂ Gt) (g : G₂) :
  Frm.Ev.blsVf₂ E g (fun x m => m) g 0 none = Skel.Prog.ret false ∧
    (Frm.Ev.blsVf 2 (fun x m => m) (fun x1 x2 => x1 * 10 + x2) 5 0 none = Skel.Prog.ret false ∧
        Frm.Ev.blsVf 2 (fun p m => p + ↑m) (fun x1 x2 => x1 - 10 * x2) 5 1 (some 3) =
          Skel.Prog.ask 6 fun h => Skel.Prog.ret (decide (h = 33))) ∧
      (have L := (Frm.Ev.elgamal (Skel.Dist.pure 3) 2 fun p c => Frm.HP.ret (c.snd.snd == p)).alg;
        L.pub 3 = 6 ∧ L.eval 3 (5, 20, 6) = Skel.Prog.ret (some 5) ∧ L.eval 3 (5, 20, 7) = Skel.Prog.ret none) ∧
        (have F := Frm.Ev.paillier Skel.Dist.zero;
          F.pub (16, 15, 4, 4) = 15 ∧
            F.ev (16, 15, 4, 4) (Frm.Ev.paiEnc 15 7 2) = 7 ∧
              F.test 15 2 = Frm.HP.ret (some 2) ∧ F.test 15 3 = Frm.HP.ret none) ∧
          (Frm.Ev.fdh Skel.Dist.zero fun x m => m).pub (3, 15, 7) = (15, 7)
-/
#guard_msgs in #check Frm.Test.evaluation_values
/-- info: 'Frm.Test.evaluation_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.evaluation_values

-- Clauses in the form of RSA and Paillier keys refuse records that the other clauses admit.
/--
info: Frm.Test.key_forms :
  (Frm.Ev.RsaKey (3, 15, 3) ∧ ¬Frm.Ev.RsaKey (2, 15, 3) ∧ ¬Frm.Ev.RsaKey (1, 0, 1)) ∧
    Frm.Ev.PaiKey (16, 15, 4, 4) ∧
      ¬Frm.Ev.PaiKey (16, 15, 2, 8) ∧
        ¬Frm.Ev.PaiKey (16, 15, 4, 5) ∧
          ¬Frm.Ev.PaiKey (8, 15, 4, 4) ∧ ¬Frm.Ev.PaiKey (31, 15, 4, 4) ∧ ¬Frm.Ev.PaiKey (1, 0, 1, 1)
-/
#guard_msgs in #check Frm.Test.key_forms
/-- info: 'Frm.Test.key_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.key_forms

-- An ElGamal ciphertext with the arguments of the prover, and its decryption.
/--
info: Frm.Test.egEnc_values :
  (Skel.Prog.run Comp.Tests.add (Frm.Sec.egEnc [3] 2 (fun p r μ => Skel.Prog.ret [p, r, μ]) 10 7) 0).atoms =
      [(((6, 37, [10, 3, 7]), 0), 1)] ∧
    (Frm.Ev.elgamal (Skel.Dist.pure 5) 2 fun x x_1 => Frm.HP.ret true).alg.eval 5 (6, 37, ()) = Skel.Prog.ret (some 7)
-/
#guard_msgs in #check Frm.Test.egEnc_values
/-- info: 'Frm.Test.egEnc_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.egEnc_values

/-! ## Fiat–Shamir signatures (Section 4) -/

-- For a nonempty nonce range, the single-party Fiat–Shamir signer's output (φk, k + c·x) passes the verifier with probability
-- 1, for every key x, input m and random-oracle table.
/--
info: Frm.Sig.sign_correct {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (x : X) (m : In)
  (τ : Skel.Table HX HY) : S.alg.pass S.vf uY x m τ = 1
-/
#guard_msgs in #check Frm.Sig.sign_correct
/-- info: 'Frm.Sig.sign_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.sign_correct

-- Let ε take only the values ±1, and let the nonempty uniform nonce list be symmetric under negation, with ε(−φk) = −ε(φk) on
-- nonces. Then BIP 340-style signing with a sign-normalised commitment, followed by verification, accepts with probability 1
-- for every key, message and starting random-oracle table.
/--
info: Frm.Sig.bip_correct {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (ε : Y → K) (h : Frm.Sig.Signs S ε) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ [])
  (x : X) (m : In) (τ : Skel.Table HX HY) : (Frm.Sig.bipAlg S ε).pass (Frm.Sig.bipVf S ε) uY x m τ = 1
-/
#guard_msgs in #check Frm.Sig.bip_correct
/-- info: 'Frm.Sig.bip_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.bip_correct

-- Run the ECVRF prover and then its verifier against one lazily sampled random oracle, uniform on a nonempty list and started
-- from any table, with a nonempty nonce list. For every secret x and input m, the verifier accepts the output (Γ, c, s) with
-- probability exactly 1.
/--
info: Frm.Sig.vrf_correct {K G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY)
  {uY : List HY} (hY : uY ≠ []) (hK : V.uK ≠ []) (x : K) (m : In) (τ : Skel.Table HX HY) :
  ((Skel.Prog.run (Skel.lazy uY) ((V.alg.eval x m).bind (V.vf (V.alg.pub x) m)) τ).Pr fun x => x.fst) = 1
-/
#guard_msgs in #check Frm.Sig.vrf_correct
/-- info: 'Frm.Sig.vrf_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.vrf_correct

-- For a Fiat–Shamir scheme with linear φ and nonempty nonce and answer lists, signing (c, k + c·x) and verifying under the key
-- φx accept with probability exactly 1, for every secret x, every input m and every starting table of H.
/--
info: Frm.Sig.short_correct {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (x : X) (m : In)
  (τ : Skel.Table HX HY) : S.short.pass S.vfShort uY x m τ = 1
-/
#guard_msgs in #check Frm.Sig.short_correct
/-- info: 'Frm.Sig.short_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.short_correct

-- In the BIP 340 program, for any sign map ε, and in the ECVRF program, every map opened on slot a is K-linear and reads only
-- the key record 0 and record a+1. This holds for all public data, inputs, earlier values and answers of H.
/--
info: Frm.Sig.bip_vrf_linear {K X Y G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] [Frm.Mod K G]
  (S : Frm.Sig.Sigma K X Y In HX HY) (ε : Y → K) (V : Frm.Sig.Vrf K G In HX HY) :
  Frm.Key.Maps (Frm.Sig.bip S ε) (Frm.Lin K) ∧ Frm.Key.Maps V.prg (Frm.Lin K)
-/
#guard_msgs in #check Frm.Sig.bip_vrf_linear
/-- info: 'Frm.Sig.bip_vrf_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.bip_vrf_linear

-- View EdDSA as a Schnorr instance with scalars in Fin L, nonce list Fin L, and a base g in a ℤ-module with L·g = 0. On public
-- key y, input m and signature (R, z), its generic verifier is the program that queries H at enc(y, R, m) for h and accepts iff
-- z·g = R + chal(h)·y.
/--
info: Frm.Sig.eddsa_vf {In HX HY Pt G : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (g : G) (hg : Frm.Mod.smul (↑L) g = 0)
  (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (y R : G) (m : In) (z : Fin L) :
  (Frm.Sig.eddsa g hg gen enc chal).vf (Frm.Sig.Pub.key y) m (R, z) =
    Skel.Prog.ask (enc y R m) fun h => Skel.Prog.ret (decide (Frm.Mod.smul (↑↑z) g = R + Frm.Mod.smul (chal h) y))
-/
#guard_msgs in #check Frm.Sig.eddsa_vf
/-- info: 'Frm.Sig.eddsa_vf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.eddsa_vf

-- Assume H reads R only through its abscissa and at most one point with ε = 1 has a given abscissa. Then the BIP 340 verifier
-- on (r, s) under a full-point key is, as a program, the verifier on (R, s) for the point R with ε(R) = 1 and abscissa r; if no
-- such point exists, it queries H and rejects.
/--
info: Frm.Sig.bip_abscissa {K X Y N In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (ε : Y → K) (ab : Y → N) (enc : Y → N → In → HX)
  (he : ∀ (y R : Y) (m : In), S.enc y R m = enc y (ab R) m)
  (hab : ∀ (R R' : Y), ε R = 1 → ε R' = 1 → ab R = ab R' → R = R') (y : Y) (m : In) (r : N) (s : X) :
  (∀ (R : Y), ε R = 1 → ab R = r → Frm.Sig.xVf S ε ab enc y m (r, s) = Frm.Sig.bipVf S ε (Frm.Sig.Pub.key y) m (R, s)) ∧
    ((¬∃ R, ε R = 1 ∧ ab R = r) →
      Frm.Sig.xVf S ε ab enc y m (r, s) = Skel.Prog.ask (enc y r m) fun x => Skel.Prog.ret false)
-/
#guard_msgs in #check Frm.Sig.bip_abscissa
/-- info: 'Frm.Sig.bip_abscissa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.bip_abscissa

-- Take Schnorr over a finite field K with −1 ≠ 1, a generator g ≠ 0, scalars uniform on K∖{0}, and any ord with ord R + ord(−R)
-- = q for R ≠ 0 and q odd. Set ε(R) = 1 if R ≠ 0 and ord R is even, else −1. Then negation preserves the uniform law, ε = ±1,
-- ε(−kg) = −ε(kg), and ε(0) ≠ 1.
/--
info: Frm.Sig.bip_signs {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (gen : Skel.Dist K) {u : List K}
  (hu : Frm.Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0) (enc : G → G → In → HX) {ord : G → Nat} {q : Nat}
  (hq : q % 2 = 1) (ho : ∀ (R : G), R ≠ 0 → ord R + ord (Frm.Mod.smul (-1) R) = q) (h2 : -1 ≠ 1) :
  Frm.Sig.Signs (Frm.Sig.schnorr gen (Frm.Inv.nz u) chal g enc) (Frm.Sig.parity K ord) ∧ Frm.Sig.parity K ord 0 ≠ 1
-/
#guard_msgs in #check Frm.Sig.bip_signs
/-- info: 'Frm.Sig.bip_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.bip_signs

-- In the key-only game for a Fiat–Shamir signature over a linear map φ, with a nonempty list of oracle answers, an adversary
-- holding inv with φ(inv(φx)) = φx calls H once for a fixed m. It outputs (m, 0, chal(H(y,0,m))·inv(y)) and wins with
-- probability equal to the total mass of the key distribution.
/--
info: Frm.Pin.ko_inverse {K X In HX HY Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {uY : List HY} (hY : uY ≠ []) {inv : Y → X}
  (hi : ∀ (x : X), S.φ (inv (S.φ x)) = S.φ x) (m : In) : Frm.Sig.ko S uY (Frm.Pin.byInverse S inv m) = S.gen.mass
-/
#guard_msgs in #check Frm.Pin.ko_inverse
/-- info: 'Frm.Pin.ko_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.ko_inverse

-- In the key-only game for a Fiat–Shamir signature over a linear map φ, let p ≥ 0. Suppose that for every key x in the support
-- of Gen and all r, z, a uniform oracle answer c gives φz = r + chal(c)·φx with probability at most p. Then any adversary,
-- possibly randomized, that never calls H forges with probability at most p.
/--
info: Frm.Pin.ko_blind {K X In HX HY Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {uY : List HY} {p : Rat} (hp : 0 ≤ p)
  (h :
    ∀ (x : X),
      S.gen.Supp x →
        ∀ (r : Y) (z : X), ((Skel.Dist.unif uY).Pr fun c => decide (S.φ z = r + Frm.Mod.smul (S.chal c) (S.φ x))) ≤ p)
  (B : Y → Skel.Prog HX HY (In × Y × X)) (hB : ∀ (y : Y), Skel.Prog.Budget (fun x => 1) (B y) 0) : Frm.Sig.ko S uY B ≤ p
-/
#guard_msgs in #check Frm.Pin.ko_blind
/-- info: 'Frm.Pin.ko_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.ko_blind

-- In a module over a commutative ring, two responses k + c·x and k + c′·x on the same nonce k determine the key: if d(c − c′) =
-- 1, then d·((k + c·x) − (k + c′·x)) = x.
/--
info: Frm.Sig.reuse_key {K X : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (x k : X) {c c' d : K} (h : d * (c - c') = 1) :
  Frm.Mod.smul d (k + Frm.Mod.smul c x + Frm.Mod.smul (-1) (k + Frm.Mod.smul c' x)) = x
-/
#guard_msgs in #check Frm.Sig.reuse_key
/-- info: 'Frm.Sig.reuse_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.reuse_key

-- Take the Fiat–Shamir program with a public commitment and no echo, over a field, the resource for openings that allows every
-- linear map, and allowed sets each containing an honest member. An explicit adversary makes two honest parties begin one slot
-- on different inputs and forges under either acceptance rule with probability at least that two independent uniform challenges
-- differ.
/--
info: Frm.Sig.echo_needed {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (once : Bool) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor)
  (hB : ∀ (G : List Nat) (φ : (Nat → X) → Y × X), Frm.Lin K G φ → B.adm G φ) {i j : Pt} {W : List Pt} (hij : i ≠ j)
  (hi : P.cor i = false) (hj : P.cor j = false) (hW : P.ok W) (hQ : B.Q W) (hiW : i ∈ W) (hjW : j ∈ W)
  (hP : ∀ (V : List Pt), P.ok V → ∃ l, l ∈ V ∧ P.cor l = false) {m₀ m₁ m₂ : In} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂)
  (h12 : m₁ ≠ m₂) (he : ∀ (y r r' : Y) (m m' : In), S.enc y r m = S.enc y r' m' → m = m') (hg : S.gen.mass = 1)
  (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (n : Nat) :
  ((Skel.Dist.unif uY).E fun h => (Skel.Dist.unif uY).Pr fun h' => decide (S.chal h ≠ S.chal h')) ≤
    Frm.forge P once S.vf
      (Frm.scheme (Frm.Sig.earlyBare S) P uY
        ((Frm.box B).on (Frm.Pre.preSrc S.shown (fun W r => Frm.Sig.Pub.slot W (some r)) (n + 1))))
      (Frm.Sig.splitSlot S W i j m₀ m₁ m₂)
-/
#guard_msgs in #check Frm.Sig.echo_needed
/-- info: 'Frm.Sig.echo_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.echo_needed

-- If the Fiat–Shamir program that opens the nonce commitment first uses reusable slots, an explicit adversary against the
-- parties over F_open, with the standard source, forges on an unapproved input under either acceptance rule with probability at
-- least Pr[chal(h) ≠ chal(h′)] for independent uniform h, h′. It needs an allowed set with exactly one honest member and hash
-- encodings determining the input.
/--
info: Frm.Sig.many_broken_net {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (once : Bool) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor)
  (hB : ∀ (G : List Nat) (φ : (Nat → X) → Y × X), Frm.Lin K G φ → B.adm G φ) {i : Pt} {W : List Pt}
  (hi : P.cor i = false) (hW : P.ok W) (hQ : B.Q W) (hiW : i ∈ W) (h1 : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i)
  (hP : ∀ (V : List Pt), P.ok V → ∃ l, l ∈ V ∧ P.cor l = false) {m₀ m₁ m₂ : In} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂)
  (h12 : m₁ ≠ m₂) (he : ∀ (y r r' : Y) (m m' : In), S.enc y r m = S.enc y r' m' → m = m') (hg : S.gen.mass = 1)
  (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (n : Nat) :
  ((Skel.Dist.unif uY).E fun h => (Skel.Dist.unif uY).Pr fun h' => decide (S.chal h ≠ S.chal h')) ≤
    Frm.forge P once S.vf
      (Frm.scheme (Frm.Sig.lateMany S) P uY
        ((Frm.box B).on (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot (n + 1))))
      (Frm.Sig.twiceNet S W i m₀ m₁ m₂)
-/
#guard_msgs in #check Frm.Sig.many_broken_net
/-- info: 'Frm.Sig.many_broken_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.many_broken_net

/-! ## Inversion (Section 4) -/

-- In a K-module G over a field K with g ≠ 0, for any map conv : G → K, key x, hash value h and nonce k ≠ 0, the pair r =
-- conv(kg), s = k⁻¹(h + rx) passes the ECDSA test under y = xg exactly when x, r and s are nonzero. The test requires y, r, s
-- and R = (h/s)g + (r/s)y nonzero, and conv R = r.
/--
info: Frm.Inv.ecdsa_correct {K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] (g : G) (conv : G → K) (hg : g ≠ 0) (x h : K)
  {k : K} (hk : k ≠ 0) :
  Frm.Inv.EcdsaOk g conv (Frm.Mod.smul x g) h (conv (Frm.Mod.smul k g), Frm.Inv.sig g conv x k h) ↔
    x ≠ 0 ∧ conv (Frm.Mod.smul k g) ≠ 0 ∧ Frm.Inv.sig g conv x k h ≠ 0
-/
#guard_msgs in #check Frm.Inv.ecdsa_correct
/-- info: 'Frm.Inv.ecdsa_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_correct

-- Take ECDSA whose signer draws the nonce uniformly among nonzero k with r ≠ 0 and s ≠ 0, hashing with a lazily sampled random
-- oracle from any starting table. Assume g ≠ 0, key x ≠ 0, nonzero nonces, at most t nonzero nonces per value of conv, and 2t
-- below the number of nonzero nonces. Then the verifier accepts with probability 1.
/--
info: Frm.Inv.ecdsaStd_accepts {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) {uY : List HY} (hg : g ≠ 0) {t : Nat} (ht : Frm.Inv.Fibres u g conv t)
  (h2 : 2 * Frm.Inv.slotErr u t < 1) (hY : uY ≠ []) (hu : Frm.Inv.nz u ≠ []) {x : K} (hx : x ≠ 0) (m : In)
  (τ : Skel.Table HX HY) : (Frm.Inv.ecdsaStd u g conv pt hs).alg.pass (Frm.Inv.ecdsaVf g conv pt hs) uY x m τ = 1
-/
#guard_msgs in #check Frm.Inv.ecdsaStd_accepts
/-- info: 'Frm.Inv.ecdsaStd_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsaStd_accepts

-- For weak Boneh–Boyen signatures σ = (x + sc(m,h))⁻¹g, with 0⁻¹ = 0, under a bilinear nondegenerate pairing E and a lazily
-- sampled random oracle, assume g ≠ 0 and g₂ ≠ 0. A verifier accepting when E(σ, y + sc g₂) = E(g, g₂), or when σ = 0 and y +
-- sc g₂ = 0, accepts with probability 1 for every x, m and starting table.
/--
info: Frm.Inv.bb_correct {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) (hg : g₂ ≠ 0)
  (h1 : g ≠ 0) {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (τ : Skel.Table HX HY) :
  (Frm.Inv.bb u g₂ pt g sc).alg.pass (Frm.Inv.bbVf E g₂ pt g sc Pt) uY x m τ = 1
-/
#guard_msgs in #check Frm.Inv.bb_correct
/-- info: 'Frm.Inv.bb_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_correct

-- For a fixed key x, g₂ ≠ 0 and B(m,h) ≠ 0 for every answer h of H, the BBS signature ((x+e)⁻¹B(m,h), e), with e uniform in K,
-- passes the check E(σ, xg₂ + eg₂) = E(B(m,h), g₂) with probability exactly 1 − 1/|K| from any table of H. It fails only when e
-- = −x.
/--
info: Frm.Inv.bbs_correct {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u) (hg : g₂ ≠ 0)
  {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (hB : ∀ (h : HY), B m h ≠ 0) (τ : Skel.Table HX HY) :
  (Frm.Inv.bbsTwo u g₂ pt B).alg.pass (Frm.Inv.bbsVf E g₂ pt B Pt) uY x m τ = 1 - (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Inv.bbs_correct
/-- info: 'Frm.Inv.bbs_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbs_correct

-- For a fixed Boneh–Boyen key (x, y) with y ≠ 0 and g₂ ≠ 0, let c = sc(m, H(m)). The signer draws t uniformly among those with
-- x + ty + c ≠ 0 and outputs ((x + ty + c)⁻¹g, t). This signature always passes the check E(σ, xg₂ + cg₂ + tyg₂) = E(g, g₂),
-- from any table of H.
/--
info: Frm.Inv.bbStd_correct {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) {uY : List HY} (hY : uY ≠ []) (x y : K) (hy : y ≠ 0) (m : In) (τ : Skel.Table HX HY) :
  (Frm.Inv.bbStd u g₂ pt g sc).alg.pass (Frm.Inv.bbFullVf E g₂ pt g sc Pt) uY (x, y) m τ = 1
-/
#guard_msgs in #check Frm.Inv.bbStd_correct
/-- info: 'Frm.Inv.bbStd_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbStd_correct

-- For a fixed key x and g₂ ≠ 0, the BBS+ signature ((x+e)⁻¹(B(m,h) + sP₀), e, s), with e and s uniform in K and h = H(m),
-- passes the check E(σ, xg₂ + eg₂) = E(B(m,h) + sP₀, g₂) with probability at least 1 − 1/|K|, from any table of H.
/--
info: Frm.Inv.bbsPlus_correct {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (P₀ : G) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (τ : Skel.Table HX HY) :
  1 - (↑u.length)⁻¹ ≤ (Frm.Inv.bbsPlus u g₂ pt B P₀).alg.pass (Frm.Inv.bbsPlusVf E g₂ pt B P₀ Pt) uY x m τ
-/
#guard_msgs in #check Frm.Inv.bbsPlus_correct
/-- info: 'Frm.Inv.bbsPlus_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsPlus_correct

-- For a base point g ≠ 0 and any conversion map, the ECDSA test accepts (r, s) on hash value h under the key xg exactly when x
-- ≠ 0, r ≠ 0, s ≠ 0 and some nonce k ≠ 0 gives r = conv(kg) and s = k⁻¹(h + rx).
/--
info: Frm.Inv.ecdsa_ok_iff {K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {g : G} (conv : G → K) (hg : g ≠ 0) (x h r s : K) :
  Frm.Inv.EcdsaOk g conv (Frm.Mod.smul x g) h (r, s) ↔
    x ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ ∃ k, k ≠ 0 ∧ r = conv (Frm.Mod.smul k g) ∧ s = k⁻¹ * (h + r * x)
-/
#guard_msgs in #check Frm.Inv.ecdsa_ok_iff
/-- info: 'Frm.Inv.ecdsa_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_ok_iff

-- For g ≠ 0, key x ≠ 0, a supplied presignature R = kg with k ≠ 0 and a lazily sampled hash y from any starting table, ECDSA
-- verification under xg accepts the signer with state (k⁻¹, k⁻¹x) with probability Pr_y[r ≠ 0 ∧ hs(y.1) + rx ≠ 0], and the
-- re-randomized signer with random δ with probability E_y Pr_δ[k+δ ≠ 0 ∧ r ≠ 0 ∧ hs(y.1) + rx ≠ 0].
/--
info: Frm.Inv.pre_correct {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} {g : G} (conv : G → K)
  (pt : In → HX) (hs : HY → K) (hg : g ≠ 0) (uY : List HY) {x : K} (hx : x ≠ 0) (k : K) (m : In)
  (τ : Skel.Table HX HY) :
  (k ≠ 0 →
      Frm.Inv.finAccepts (Frm.Inv.ecdsaTwo u g conv pt hs) (Frm.Inv.ecdsaVf g conv pt hs) (fun R s => (conv R, s)) uY
          (x, 0) (Frm.Mod.smul k g, k⁻¹, k⁻¹ * x) m τ =
        (Skel.lazy uY τ (pt m)).Pr fun y =>
          decide (conv (Frm.Mod.smul k g) ≠ 0 ∧ hs y.fst + conv (Frm.Mod.smul k g) * x ≠ 0)) ∧
    Frm.Inv.finAccepts (Frm.Inv.ecdsaRe u g conv pt hs) (Frm.Inv.ecdsaVf g conv pt hs)
        (fun R o => (conv (R + Frm.Mod.smul o.fst g), o.snd)) uY x (Frm.Mod.smul k g, k) m τ =
      (Skel.lazy uY τ (pt m)).E fun y =>
        (Skel.Dist.unif u).Pr fun δ =>
          decide (k + δ ≠ 0 ∧ conv (Frm.Mod.smul (k + δ) g) ≠ 0 ∧ hs y.fst + conv (Frm.Mod.smul (k + δ) g) * x ≠ 0)
-/
#guard_msgs in #check Frm.Inv.pre_correct
/-- info: 'Frm.Inv.pre_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.pre_correct

-- For g ≠ 0, x ≠ 0 and hash value h, the depth-two ECDSA program on (k, k⁻¹, k⁻¹x), with k ≠ 0, opens R then s, and (conv R, s)
-- verifies under xg exactly when conv R ≠ 0 and s ≠ 0. The masked program opens δ then (a, b), and (conv(kg + δg), ba⁻¹)
-- verifies exactly when ρ ≠ 0, k+δ ≠ 0, r ≠ 0 and h + rx ≠ 0.
/--
info: Frm.Inv.opened_correct {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} {g : G} (conv : G → K)
  (pt : In → HX) (hs : HY → K) (hg : g ≠ 0) {x : K} (hx : x ≠ 0) (k δ ρ : K) (m : In) (h : HY) :
  (k ≠ 0 →
      ∃ R s,
        (Frm.Inv.ecdsaLate u g conv pt hs).go x ((), k, k⁻¹, k⁻¹ * x, 0) m h 2 [] = [(0, 0, R), (s, 0, 0)] ∧
          (Frm.Inv.EcdsaOk g conv (Frm.Mod.smul x g) (hs h) (conv R, s) ↔ conv R ≠ 0 ∧ s ≠ 0)) ∧
    ∃ a b,
      (Frm.Inv.ecdsaSeed u g conv pt hs).go x (Frm.Mod.smul k g, δ, ρ, ρ * k, ρ * x) m h 2 [] = [(δ, 0, 0), (a, b, 0)] ∧
        (Frm.Inv.EcdsaOk g conv (Frm.Mod.smul x g) (hs h) (conv (Frm.Mod.smul k g + Frm.Mod.smul δ g), b * a⁻¹) ↔
          ρ ≠ 0 ∧ k + δ ≠ 0 ∧ conv (Frm.Mod.smul (k + δ) g) ≠ 0 ∧ hs h + conv (Frm.Mod.smul (k + δ) g) * x ≠ 0)
-/
#guard_msgs in #check Frm.Inv.opened_correct
/-- info: 'Frm.Inv.opened_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.opened_correct

-- For nonzero g and g₂, take an allowed set without repeats in Q with an honest member, a slot below n and an MPC layer for
-- linear maps that is complete with error δ. The network that delivers yields a Boneh–Boyen signature σ with e(σ, y+c·g₂) =
-- e(g,g₂), or with σ = 0 and y+c·g₂ = 0, with probability ≥ 1 − 1/|K| − δ. The bound holds for both systems: the program that
-- stops at its depth over the standard source (that of std_cma), and the program over the source that draws all slots at the
-- outset (that of bb_secure).
/--
info: Frm.Inv.bb_signs {In HX HY K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX) {g : G}
  (h1 : g ≠ 0) (sc : In → HY → K) :
  (Frm.Inv.bbCls u g₂ pt g sc).Signs (fun x => x.fst) (Frm.Inv.bbVf E g₂ pt g sc) Frm.Inv.bbOut (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Inv.bb_signs
/-- info: 'Frm.Inv.bb_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_signs

-- BBS over a p-element field, nondegenerate pairing, g₂ ≠ 0: if the honest members of an allowed set (at least one) get key and
-- slot, approve, start and have every opening delivered, over an MPC layer that is complete with error δ, the signature
-- verifies with probability ≥ (1−1/p)² − δ (depth 2, three rounds) or 1−1/p − δ (depth 1, two rounds). The bound holds for both
-- systems: the program that stops at its depth over the standard source (that of std_cma), and the program over the source that
-- draws all slots at the outset (that of bbs_secure and bbsAgain_secure).
/--
info: Frm.Inv.bbs_signs {In HX HY K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX)
  (B : In → HY → G) :
  (Frm.Inv.bbsTwoCls u g₂ pt B).Signs (fun x => x.fst) (Frm.Inv.bbsVf E g₂ pt B) Frm.Inv.bbsOut
      ((1 - (↑u.length)⁻¹) * (1 - (↑u.length)⁻¹)) ∧
    (Frm.Inv.bbsOneCls u g₂ pt B).Signs (fun x => x.fst) (Frm.Inv.bbsVf E g₂ pt B) Frm.Inv.bbsOut (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Inv.bbs_signs
/-- info: 'Frm.Inv.bbs_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbs_signs

-- Threshold BBS+ over a field of size p, with a bilinear nondegenerate pairing and g₂ ≠ 0: in the honest run where an allowed
-- set with an honest member receives key and slot, approves, starts and has every opening delivered, over an MPC layer that is
-- complete with error δ, the signature verifies with probability at least (1−1/p)² − δ with three rounds, or 1−1/p − δ with
-- two. The bound holds for both systems: the program that stops at its depth over the standard source (that of std_cma), and
-- the program over the source that draws all slots at the outset (that of bbsPlus_secure).
/--
info: Frm.Inv.bbsPlus_signs {In HX HY K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX) (B : In → HY → G)
  (P₀ : G) :
  (Frm.Inv.bbsCls u g₂ pt fun m h s => B m h + Frm.Mod.smul s P₀).Signs (fun x => x.fst)
      (Frm.Inv.bbsPlusVf E g₂ pt B P₀) Frm.Inv.bbsPlusOut ((1 - (↑u.length)⁻¹) * (1 - (↑u.length)⁻¹)) ∧
    (Frm.Inv.bbsOne u g₂ pt B P₀).Signs (fun x => x.fst) (Frm.Inv.bbsPlusVf E g₂ pt B P₀) Frm.Inv.bbsPlusOut
      (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Inv.bbsPlus_signs
/-- info: 'Frm.Inv.bbsPlus_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsPlus_signs

-- Threshold full Boneh–Boyen, keys x, y uniform nonzero in a p-element field, nondegenerate bilinear pairing, g₂ ≠ 0: when the
-- honest members of an allowed set without repeats receive key and slot, approve, start and have the opening delivered, over an
-- MPC layer complete with error δ, the signature verifies with probability at least (1−1/p)² − δ. The bound holds for both
-- systems: the program that stops at its depth over the standard source (that of std_cma), and the program over the source that
-- draws all slots at the outset (that of bbStd_secure and bbStar_secure).
/--
info: Frm.Inv.bbStd_signs {In HX HY K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX) (g : G)
  (sc : In → HY → K) :
  (Frm.Inv.bbStdCls u g₂ pt g sc).Signs (fun v => (v.fst, v.snd.fst)) (Frm.Inv.bbFullVf E g₂ pt g sc) Frm.Inv.bbFullOut
    ((1 - (↑u.length)⁻¹) * (1 - (↑u.length)⁻¹))
-/
#guard_msgs in #check Frm.Inv.bbStd_signs
/-- info: 'Frm.Inv.bbStd_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbStd_signs

-- The bounds of bb_signs, bbs_signs and bbsPlus_signs hold for each distribution of keys of total probability 1, that is, for
-- the five systems of keys_secure.
/--
info: Frm.Inv.keys_signs {In HX HY K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX)
  {gen : Skel.Dist K} (hm : gen.mass = 1) {g : G} (h1 : g ≠ 0) (P₀ : G) (sc : In → HY → K) (B : In → HY → G) :
  have c := 1 - (↑u.length)⁻¹;
  ((Frm.Inv.bbCls u g₂ pt g sc).keys gen).Signs (fun x => x.fst) (Frm.Inv.bbVf E g₂ pt g sc) Frm.Inv.bbOut c ∧
    ((Frm.Inv.bbsTwoCls u g₂ pt B).keys gen).Signs (fun x => x.fst) (Frm.Inv.bbsVf E g₂ pt B) Frm.Inv.bbsOut (c * c) ∧
      ((Frm.Inv.bbsCls u g₂ pt fun m h s => B m h + Frm.Mod.smul s P₀).keys gen).Signs (fun x => x.fst)
          (Frm.Inv.bbsPlusVf E g₂ pt B P₀) Frm.Inv.bbsPlusOut (c * c) ∧
        ((Frm.Inv.bbsOneCls u g₂ pt B).keys gen).Signs (fun x => x.fst) (Frm.Inv.bbsVf E g₂ pt B) Frm.Inv.bbsOut c ∧
          ((Frm.Inv.bbsOne u g₂ pt B P₀).keys gen).Signs (fun x => x.fst) (Frm.Inv.bbsPlusVf E g₂ pt B P₀)
            Frm.Inv.bbsPlusOut c
-/
#guard_msgs in #check Frm.Inv.keys_signs
/-- info: 'Frm.Inv.keys_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.keys_signs

-- ECDSA with a generator g ≠ 0, if at most t nonces share a value of r. With R opened after the message, the network that
-- delivers yields a signature that passes the verifier with probability at least 1 − 2t/(p−1) − δ over a layer that is complete
-- with error δ, on both sources. With a public R and a seed, on the source of ecdsa_rerand_engine, the probability is at least
-- (1−1/p)²(1 − 2t/(p−1)) − δ.
/--
info: Frm.Inv.ecdsa_signs {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (hu : Frm.Inv.All u) {g : G}
  (hg : g ≠ 0) (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat} (ht : Frm.Inv.Fibres u g conv t) :
  (Frm.Inv.ecdsaLate u g conv pt hs).Signs (fun x => x.fst) (fun x => Frm.Inv.ecdsaVf g conv pt hs)
      (Frm.Inv.lateOut conv) (1 - 2 * Frm.Inv.slotErr u t) ∧
    (Frm.Inv.ecdsaSeed u g conv pt hs).SignsSrc (fun x => Frm.Inv.ecdsaVf g conv pt hs) (Frm.Inv.seedOut g conv)
      ((1 - (↑u.length)⁻¹) * ((1 - (↑u.length)⁻¹) * (1 - 2 * Frm.Inv.slotErr u t)))
-/
#guard_msgs in #check Frm.Inv.ecdsa_signs
/-- info: 'Frm.Inv.ecdsa_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_signs

-- At the sizes of P-256 and secp256k1, a session with R opened after the message yields a valid signature with probability at
-- least 1 − 2^(−252) − δ, for the system of ecdsa_256 and for that of ecdsa_std_cma.
/--
info: Frm.Inv.ecdsa_signs_256 {K F G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (hu : Frm.Inv.All u)
  {g : G} (pt : In → HX) (hs : HY → K) [Lean.Grind.Field F] {p q : Nat} [Lean.Grind.IsCharP K p]
  (hc : (p, q) ∈ [Frm.Inv.p256, Frm.Inv.secp256k1]) (E : Frm.Inv.Curve F G q) (hl : u.length = p) (hg : g ≠ 0) :
  (Frm.Inv.ecdsaLate u g (E.conv K) pt hs).Signs (fun x => x.fst) (fun x => Frm.Inv.ecdsaVf g (E.conv K) pt hs)
    (Frm.Inv.lateOut (E.conv K)) (1 - 1 / 2 ^ 252)
-/
#guard_msgs in #check Frm.Inv.ecdsa_signs_256
/-- info: 'Frm.Inv.ecdsa_signs_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_signs_256

-- ECDSA with a public R and one opening, the system of ecdsa_pre_engine: for g ≠ 0, at most t nonces for each r, an allowed set
-- without repeats in Q with an honest member and a layer for linear maps that is complete with error δ over the source of
-- presignatures, the network that delivers yields (r, s) that passes the verifier with probability at least 1 − 2t/(p−1) − δ.
/--
info: Frm.Inv.ecdsa_pre_signs {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (hu : Frm.Inv.All u)
  {g : G} (hg : g ≠ 0) (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat} (ht : Frm.Inv.Fibres u g conv t)
  {A C : Type} (P : Frm.Pol Pt) {Q : List Pt → Prop} {S : List Pt} (ok : P.ok S) (q : Q S) (nd : S.Nodup)
  (hon : ∃ i, i ∈ S ∧ P.cor i = false) {uY : List HY} (hY : uY ≠ []) {n j : Nat} (lt : j < n) (m : In) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (K × K) K) (Frm.BB (Frm.Inv.Pub Pt G G) K) A C}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Pre.SC (Frm.Inv.Pub Pt G G) G) A C}
  (cp :
    Frm.Live.Complete δ (Frm.Ev.linBox K P.cor Q (0, 0))
      (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n) R ρ) :
  have U := List.filter (fun i => !P.cor i) S;
  1 - 2 * Frm.Inv.slotErr u t ≤
    Frm.Ev.pr (Frm.scheme (Frm.Inv.ecdsaP conv pt hs) P uY R)
        (((ρ.left HX HY).right (Pt × Frm.Act Nat In) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setupPre U S j) true U none j m 1 (Frm.Inv.checkPre g conv pt hs m))) +
      δ
-/
#guard_msgs in #check Frm.Inv.ecdsa_pre_signs
/-- info: 'Frm.Inv.ecdsa_pre_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_pre_signs

-- For a program of depth d on the source of presignatures and a layer that is complete with error δ over this source: the key
-- and presignature g < n go to the honest members of a set whose requests may open, these approve m, and the network delivers.
-- Each event that is computed from the public data, the delivered values and H has at least its probability for one machine
-- that draws key and presignature and runs the program, minus δ.
/--
info: Frm.Live.pre_complete {Pt Pb Pp In X O Out HX HY A' C' γ : Type} {δ : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O} {uY : List HY} {m : In} {W V : List Pt}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {n g : Nat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A' C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.Ad.VD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)
      A' C'}
  (c : Frm.Live.Complete δ B (Frm.Pre.preSrc F mk n) R ρ) {d : Nat} (hs : Frm.Pre.Shape Γ d) (hg : g < n)
  (H : ∀ (k : X) (z : Pp × X), Frm.Live.Opens Γ P B g m (Frm.Live.recs (F.pub k, k) (mk W z.fst, z.snd)) W V)
  {o : Option (List Pt)} (ho : o = none ∨ o = some W)
  (K : Frm.Pre.SC Pb Pp × Frm.Pre.SC Pb Pp → List (List (Option O)) → Skel.Prog HX HY γ) :
  Skel.Close δ
    (F.gen.bind fun k =>
      (F.pre (F.leaf g k)).bind fun z =>
        Skel.Dist.map (fun x => x.fst)
          (Skel.Prog.run (Skel.lazy uY)
            ((Frm.Std.trace Γ g [F.pub k, mk W z.fst] m (Frm.Std.two k z.snd) d []).prog.bind fun l =>
              K (Frm.Pre.SC.pub (F.pub k), Frm.Pre.SC.part (some z.fst)) (Frm.Live.delivered Γ V d l))
            []))
    ((((ρ.left HX HY).right (Pt × Frm.Act Nat In) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setupPre V W g) Γ.once V o g m d K)).out
      (Frm.scheme Γ P uY R).sys)
-/
#guard_msgs in #check Frm.Live.pre_complete
/-- info: 'Frm.Live.pre_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.pre_complete

-- For a class of positive depth whose slots have total probability 1, take its program, which calls H at every step, and a
-- layer that is complete with error δ over the source that draws all slots at the outset. The key and slot g < n go to the
-- honest members of a set whose requests may open, these approve m, and the network delivers for d + 1 rounds. Each event that
-- is computed from the public data, H on m, the delivered values and further calls of H has at least its probability for one
-- machine that draws key and slot and runs the program, minus δ.
/--
info: Frm.Inv.Cls.complete {Pt Ky Pk Sp In X O HX HY A C γ : Type} {D : Frm.Inv.Cls Ky Pk Sp In X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {uY : List HY} {m : In} {W V : List Pt} {n g : Nat} (hd : 0 < D.d)
  (hs : ∀ (k : Ky), D.gen.Supp k → (D.slot k).mass = 1) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB (Frm.Inv.Pub Pt Pk Sp) O) A C}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Nat In) X O ⊕ Frm.Inv.SA Pt) (Frm.Ad.VD Pt (Frm.Lab Nat In) X O ⊕ Frm.Inv.SC Pk Sp)
      A C}
  (c : Frm.Live.Complete δ B (D.src n) R ρ) (lt : g < n)
  (H :
    ∀ (k : Ky) (e : Sp × X),
      Frm.Live.Opens D.prg P B g m
        (Frm.Live.recs (Frm.Inv.Pub.key (D.pk k), D.kval k) (Frm.Inv.Pub.slot W e.fst, e.snd)) W V)
  {o : Option (List Pt)} (ho : o = none ∨ o = some W) (K : Pk → Sp → HY → List (List (Option O)) → Skel.Prog HX HY γ) :
  Skel.Close δ
    (D.gen.bind fun k =>
      (D.slot k).bind fun e =>
        (Skel.lazy uY [] (D.pt m)).bind fun r =>
          Skel.Dist.map (fun x => x.fst)
            (Skel.Prog.run (Skel.lazy uY)
              (K (D.pk k) e.fst r.fst (Frm.Live.rows V (D.d + 1) (D.o0 :: D.go k e m r.fst D.d []))) r.snd))
    ((((ρ.left HX HY).right (Pt × Frm.Act Nat In) Unit).absorb
          (Frm.Live.honestRun (Frm.Inv.setupSrc V W g) true V o g m D.d (D.after m K))).out
      (Frm.scheme D.prg P uY R).sys)
-/
#guard_msgs in #check Frm.Inv.Cls.complete
/-- info: 'Frm.Inv.Cls.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.Cls.complete

-- The source of a class, which draws the key and all slots at the outset, answers every call with probability 1 if the key and
-- each slot are drawn with probability 1.
/--
info: Frm.Inv.src_total {Pt Ky Pk Sp In X O HX HY : Type} (D : Frm.Inv.Cls Ky Pk Sp In X O HX HY) (hg : D.gen.mass = 1)
  (hs : ∀ (k : Ky), D.gen.Supp k → (D.slot k).mass = 1) (n : Nat) : Frm.Answers (D.src n)
-/
#guard_msgs in #check Frm.Inv.src_total
/-- info: 'Frm.Inv.src_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.src_total

-- Over a finite field, for each class with records in K⁴, at most f corrupt parties and invertible points with invertible
-- differences, one layer is both secure and complete on the source of the class: Shamir openings among 2f + 1 parties on the
-- ordinary dealer realize F_open for linear maps, with 0 as the default record, with error 0, and are complete with error 0.
/--
info: Frm.Inv.cls_shamir {Pt Ky Pk Sp K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K}
  (hu : Frm.Inv.All u) (D : Frm.Inv.Cls Ky Pk Sp In (Frm.Inv.V K) (Frm.Inv.W K G) HX HY) (n : Nat) {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Frm.Dl.Few f pt inv bad cor) :
  have B := Frm.Ev.linBox K cor (Frm.Dl.Big (2 * f + 1)) Frm.Inv.z4;
  ∃ l,
    Frm.Arr.Lists l ∧
      have R := Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Dl.ordinary f pt inv cor l (Frm.Dl.clsBorn D n));
      (∃ σ, Comp.Realizes 0 R σ ((Frm.box B).on (D.src n))) ∧ ∃ ρ, Frm.Live.Complete 0 B (D.src n) R ρ
-/
#guard_msgs in #check Frm.Inv.cls_shamir
/-- info: 'Frm.Inv.cls_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.cls_shamir

-- The same on each source of presignatures with records in K² and opened values in K, as for ECDSA with a public R.
/--
info: Frm.Inv.pre_shamir {Pt K In HX HY : Type} [Lean.Grind.Field K] {u : List K} (hu : Frm.Inv.All u) {Pb Pp Out : Type}
  (T : Frm.Pre.Two (K × K) Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) {f : Nat} {pt inv : Pt → K}
  {bad : List Pt} {cor : Pt → Bool} (h : Frm.Dl.Few f pt inv bad cor) :
  have B := Frm.Ev.linBox K cor (Frm.Dl.Big (2 * f + 1)) (0, 0);
  ∃ l,
    Frm.Arr.Lists l ∧
      have R := Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Dl.ordinary f pt inv cor l (Frm.Dl.preBorn T mk n));
      (∃ σ, Comp.Realizes 0 R σ ((Frm.box B).on (Frm.Pre.preSrc T mk n))) ∧
        ∃ ρ, Frm.Live.Complete 0 B (Frm.Pre.preSrc T mk n) R ρ
-/
#guard_msgs in #check Frm.Inv.pre_shamir
/-- info: 'Frm.Inv.pre_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.pre_shamir

-- With n > 0 and an adversary that returns the true opened value of masked inversion in run 0 and names the set {i} for slot 0,
-- party i obtains a slot that holds θ and the inverse of x + θ with probability at least (1−1/p)².
/--
info: Frm.Inv.bbsInv_hand {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K} (g₂ : G₂)
  (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u) {n : Nat} (hn : 0 < n) (i : Pt) :
  (1 - (↑u.length)⁻¹) * (1 - (↑u.length)⁻¹) ≤
    ((Frm.Inv.probe i (Frm.Inv.fetch i 0 id) fun x x_1 v => decide ((x_1.fst + v.fst) * v.snd.snd.fst = 1)).out
          (Comp.Res.sys ((Frm.Inv.bbsInvRound u g₂ pt B).box n))).Pr
      id
-/
#guard_msgs in #check Frm.Inv.bbsInv_hand
/-- info: 'Frm.Inv.bbsInv_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsInv_hand

-- Take a small example of ECDSA on y² = x³ + 3x + 19 over F₁₀₃ with base (0,15), scalars in ℤ₁₀₁, uniform nonzero key and
-- nonces, and r the x-coordinate read mod 101. For every corrupt set and allowed sets, the ideal execution with n presignature
-- records realizes the signing oracle with error 4n/100, or 8n/100 if nonces are resampled until r ≠ 0 and s ≠ 0.
/--
info: Frm.Inv.small_curve {Pt In HX HY : Type} (P : Frm.Pol Pt) (n : Nat) (uY : List HY) (pt : In → HX)
  (hs : HY → Arith.Zp 101) :
  have D := Frm.Inv.ecdsaLate (Arith.univ (Arith.Zp 101)) Frm.Inv.base103 (Frm.Inv.points103.conv (Arith.Zp 101)) pt hs;
  have L := Frm.Inv.ecdsa (Arith.univ (Arith.Zp 101)) Frm.Inv.base103 (Frm.Inv.points103.conv (Arith.Zp 101)) pt hs;
  have L' := Frm.Inv.ecdsaStd (Arith.univ (Arith.Zp 101)) Frm.Inv.base103 (Frm.Inv.points103.conv (Arith.Zp 101)) pt hs;
  Comp.Realizes (↑n * (4 / 100)) (Frm.ideal D.prg P Frm.Inv.z4 uY (D.src n)) ((Frm.Inv.simA P n).comp (L.simB n))
      (L.alg.res P true uY) ∧
    Comp.Realizes (↑n * (2 * (4 / 100))) (Frm.ideal D.prg P Frm.Inv.z4 uY (D.src n))
      ((Frm.Inv.simA P n).comp (L'.simB n)) (L'.alg.res P true uY)
-/
#guard_msgs in #check Frm.Inv.small_curve
/-- info: 'Frm.Inv.small_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.small_curve

-- Let c.fst be the group order of P-256 or secp256k1. Then c.fst passes Fermat's test for every base not divisible by c.fst,
-- ℤ_{c.fst} has characteristic c.fst, and ℤ_{c.fst} has a complete duplicate-free listing of length c.fst with 1 ≠ 0. Some
-- curve structure also has points and coordinates in ℤ_{c.fst}, numbered below the curve's field prime c.snd; it is not the
-- actual curve.
/--
info: Frm.Inv.sizes_met (c : Nat × Nat) :
  c ∈ [Frm.Inv.p256, Frm.Inv.secp256k1] →
    ∃ x,
      Lean.Grind.IsCharP (Arith.Zp c.fst) c.fst ∧
        Nonempty (Frm.Inv.Curve (Arith.Zp c.fst) (Arith.Zp c.fst) c.snd) ∧
          Frm.Inv.All (Arith.univ (Arith.Zp c.fst)) ∧ (Arith.univ (Arith.Zp c.fst)).length = c.fst ∧ 1 ≠ 0
-/
#guard_msgs in #check Frm.Inv.sizes_met
/-- info: 'Frm.Inv.sizes_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.sizes_met

-- Assume a nondegenerate bilinear pairing, g₂ ≠ 0, g ≠ 0 and public keys xg₂ and yg₂. After querying H on m, the verifiers
-- accept exactly when: for BBS, (x+θ)A = B(m,h); for BBS+, (x+θ)A = B(m,h) + sP₀; for Boneh–Boyen, A = (x + sc(m,h))⁻¹g with
-- 0⁻¹ = 0; for full Boneh–Boyen, (x + θy + sc(m,h))A = g.
/--
info: Frm.Inv.verifiers_exact {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {g₂ : G₂} (pt : In → HX) (hg : g₂ ≠ 0) {g : G} (h1 : g ≠ 0) (B : In → HY → G) (P₀ : G)
  (sc : In → HY → K) (x y θ s : K) (m : In) (A : G) :
  (Frm.Inv.bbsVf E g₂ pt B Pt (Frm.Inv.Pub.key (Frm.Mod.smul x g₂)) m (A, θ) =
      Skel.Prog.ask (pt m) fun h => Skel.Prog.ret (decide (Frm.Mod.smul (x + θ) A = B m h))) ∧
    (Frm.Inv.bbsPlusVf E g₂ pt B P₀ Pt (Frm.Inv.Pub.key (Frm.Mod.smul x g₂)) m (A, θ, s) =
        Skel.Prog.ask (pt m) fun h => Skel.Prog.ret (decide (Frm.Mod.smul (x + θ) A = B m h + Frm.Mod.smul s P₀))) ∧
      (Frm.Inv.bbVf E g₂ pt g sc Pt (Frm.Inv.Pub.key (Frm.Mod.smul x g₂)) m A =
          Skel.Prog.ask (pt m) fun h => Skel.Prog.ret (decide (A = Frm.Mod.smul (x + sc m h)⁻¹ g))) ∧
        Frm.Inv.bbFullVf E g₂ pt g sc Pt (Frm.Inv.Pub.key (Frm.Mod.smul x g₂, Frm.Mod.smul y g₂)) m (A, θ) =
          Skel.Prog.ask (pt m) fun h => Skel.Prog.ret (decide (Frm.Mod.smul (x + θ * y + sc m h) A = g))
-/
#guard_msgs in #check Frm.Inv.verifiers_exact
/-- info: 'Frm.Inv.verifiers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.verifiers_exact

-- In the known-message forgery game, with signatures on a list fixed beforehand and a lazily sampled oracle, take an adversary
-- without oracle calls or coins that outputs a fixed message m and a forgery computed from the public key and signatures. If m
-- is listed, it wins with probability 0; otherwise with the verifier's expected acceptance probability from an empty oracle
-- table.
/--
info: Frm.Ev.weak_pins {Pb In HX HY K Out : Type} {ms : List In} (uY : List HY) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (gen : Skel.Dist K) (pub : K → Pb) (sg : K → In → Out) (m : In) (o : Pb → Skel.Table In Out → Out) :
  (m ∈ ms → (Frm.Ev.weak gen pub sg vf uY ms fun p s => Skel.Prog.ret (m, o p s)) = 0) ∧
    (¬m ∈ ms →
      (Frm.Ev.weak gen pub sg vf uY ms fun p s => Skel.Prog.ret (m, o p s)) =
        gen.E fun k =>
          (Skel.Prog.run (Skel.lazy uY) (vf (pub k) m (o (pub k) (List.map (fun m => (m, sg k m)) ms))) []).Pr fun x =>
            x.fst)
-/
#guard_msgs in #check Frm.Ev.weak_pins
/-- info: 'Frm.Ev.weak_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.weak_pins

-- The mean of the weak games over parameters z ← d is the weak game in which z is drawn with the key, after the list of
-- messages, and is part of the public key.
/--
info: Frm.Ev.weak_drawn {Pb In HX HY K Out Z : Type} (d : Skel.Dist Z) (uY : List HY) (gen : Skel.Dist K) (pub : Z → K → Pb)
  (sg : Z → K → In → Out) (vf : Z → Pb → In → Out → Skel.Prog HX HY Bool) (ms : List In)
  (B : Z → Pb → Skel.Table In Out → Skel.Prog HX HY (In × Out)) :
  (d.E fun z => Frm.Ev.weak gen (pub z) (sg z) (vf z) uY ms (B z)) =
    Frm.Ev.weak (d.bind fun z => Skel.Dist.map (fun x => (z, x)) gen) (fun k => (k.fst, pub k.fst k.snd))
      (fun k => sg k.fst k.snd) (fun p => vf p.fst p.snd) uY ms fun p => B p.fst p.snd
-/
#guard_msgs in #check Frm.Ev.weak_drawn
/-- info: 'Frm.Ev.weak_drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.weak_drawn

-- The mean of the EUF-CMA games over parameters z ← d is the game in which z is drawn with the key and is part of the public key.
/--
info: Frm.Ev.cma_drawn {Pb In HX HY K Out Z : Type} (d : Skel.Dist Z) (uY : List HY) (F : Z → Frm.Alg K Pb In Out HX HY)
  (vf : Z → Pb → In → Out → Skel.Prog HX HY Bool) (B : Z → Pb → Skel.Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)) :
  (d.E fun z => Frm.cma (F z) (vf z) uY (B z)) =
    Frm.cma
      { gen := d.bind fun z => Skel.Dist.map (fun x => (z, x)) (F z).gen, pub := fun k => (k.fst, (F k.fst).pub k.snd),
        eval := fun k => (F k.fst).eval k.snd }
      (fun p => vf p.fst p.snd) uY fun p => B p.fst p.snd
-/
#guard_msgs in #check Frm.Ev.cma_drawn
/-- info: 'Frm.Ev.cma_drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.cma_drawn

-- Let K be a field and a, b, c nonzero elements of K-modules G, G₂, Gt, where every element of G is a multiple ra and every
-- element of G₂ is rb. Then some pairing e: G×G₂→Gt is linear in each argument, has e(a′,b′) = 0 only if a′ = 0 or b′ = 0, and
-- satisfies e(a,b) = c.
/--
info: Frm.Inv.pairing_exists {K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt] {a : G}
  {b : G₂} {c : Gt} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (sa : ∀ (z : G), ∃ r, z = Frm.Mod.smul r a)
  (sb : ∀ (z : G₂), ∃ r, z = Frm.Mod.smul r b) : ∃ E, E.e a b = c
-/
#guard_msgs in #check Frm.Inv.pairing_exists
/-- info: 'Frm.Inv.pairing_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.pairing_exists

-- Without one-time slots, in the ideal execution of ECDSA with one nonce record and H uniform on a finite set, an explicit
-- adversary binds one slot to inputs m₀, m₁ with distinct hash points, which an honest party in an allowed set approves. It
-- finds x′ with x′g = pk with probability at least Pr over k ≠ 0 and independent h, h′ of [conv(kg) ≠ 0 ∧ hs(h) ≠ hs(h′)].
/--
info: Frm.Inv.ecdsa_many_broken {Pt In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (hu : Frm.Inv.All u)
  (P : Frm.Pol Pt) {i : Pt} {W' : List Pt} (hi : P.cor i = false) (hW : P.ok W') (hiW : i ∈ W') {m₀ m₁ : In}
  {uY : List HY} (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (h01 : pt m₀ ≠ pt m₁) :
  ((Skel.Dist.unif (Frm.Inv.nz u)).E fun k =>
      (Skel.Dist.unif uY).E fun h =>
        (Skel.Dist.unif uY).Pr fun h' => decide (conv (Frm.Mod.smul k g) ≠ 0 ∧ hs h ≠ hs h')) ≤
    ((Frm.Inv.ecdsaSolve conv pt hs i m₀ m₁).out
          (Frm.ideal (Frm.Inv.ecdsaLate u g conv pt hs).many P Frm.Inv.z4 uY
              ((Frm.Inv.ecdsaLate u g conv pt hs).src 1)).sys).Pr
      fun o => decide (Frm.Mod.smul o.snd g = o.fst)
-/
#guard_msgs in #check Frm.Inv.ecdsa_many_broken
/-- info: 'Frm.Inv.ecdsa_many_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_many_broken

-- Without one-time slots, take the ideal execution of a Boneh–Boyen-style program with one record (ω, ωx), all values uniform
-- on the whole finite field K, hash values uniform on a nonempty set, and challenge sc independent of H with sc(m₀) ≠ sc(m₁).
-- An explicit adversary binds one slot to m₀ and m₁, both approved by an honest party in an allowed set. It finds x′ with x′g₂
-- = pk with probability at least 1 − 1/|K|.
/--
info: Frm.Inv.bb_many_broken {Pt In HX HY K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (hu : Frm.Inv.All u) (P : Frm.Pol Pt) {i : Pt} {W' : List Pt} (hi : P.cor i = false) (hW : P.ok W') (hiW : i ∈ W')
  {m₀ m₁ : In} {uY : List HY} (hY : uY ≠ []) (g₂ : G₂) (g : G) (pt : In → HX) (sc : In → K) (h01 : sc m₀ ≠ sc m₁) :
  ((Skel.Dist.unif u).Pr fun ω => decide (ω ≠ 0)) ≤
    ((Frm.Inv.bbSolve sc i m₀ m₁).out
          (Frm.ideal (Frm.Inv.bbCls u g₂ pt g fun m x => sc m).many P Frm.Inv.z4 uY
              ((Frm.Inv.bbCls u g₂ pt g fun m x => sc m).src 1)).sys).Pr
      fun o => decide (Frm.Mod.smul o.snd g₂ = o.fst)
-/
#guard_msgs in #check Frm.Inv.bb_many_broken
/-- info: 'Frm.Inv.bb_many_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_many_broken

-- Without one-time slots, take the ideal execution of BBS with blinding fixed to 0, a constant hash input, one presignature
-- record and g₂ ≠ 0. An explicit adversary knowing a, b with B(m₂,h) = aB(m₀,h) + bB(m₁,h) for all h forges on an unapproved m₂
-- with probability at least Pr over uniform x, θ, ω of [ω ≠ 0 ∧ x+θ ≠ 0].
/--
info: Frm.Inv.bbs_many_broken {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} {g₂ : G₂} (hg : g₂ ≠ 0) (P : Frm.Pol Pt) {i : Pt} {S : List Pt}
  (hi : P.cor i = false) (hS : P.ok S) (hiS : i ∈ S) {m₀ m₁ m₂ : In} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂)
  {uY : List HY} (hY : uY ≠ []) (z : HX) (B : In → HY → G) {a b : K}
  (hB : ∀ (h : HY), B m₂ h = Frm.Mod.smul a (B m₀ h) + Frm.Mod.smul b (B m₁ h)) :
  ((Skel.Dist.unif u).E fun x =>
      (Skel.Dist.unif u).E fun θ => (Skel.Dist.unif u).Pr fun ω => decide (ω ≠ 0 ∧ x + θ ≠ 0)) ≤
    Frm.forge P false (Frm.Inv.bbsVf E g₂ (fun x => z) B Pt)
      (Frm.ideal (Frm.Inv.bbsTwoCls u g₂ (fun x => z) B).many P Frm.Inv.z4 uY
        ((Frm.Inv.bbsTwoCls u g₂ (fun x => z) B).src 1))
      (Frm.Inv.bbsMix a b i m₀ m₁ m₂)
-/
#guard_msgs in #check Frm.Inv.bbs_many_broken
/-- info: 'Frm.Inv.bbs_many_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbs_many_broken

-- Without one-time slots, take the ideal execution of Boneh–Boyen signatures with uniform nonzero keys x, y, one presignature
-- record, a constant hash input and g₂ ≠ 0. An explicit adversary binding the slot to m₀, m₁ with sc(m₀) ≠ sc(m₁) forges on a
-- distinct unapproved m₂ with probability at least Pr over uniform θ, ω of [ω ≠ 0 ∧ x+θy+sc(m₂) ≠ 0].
/--
info: Frm.Inv.bbFull_many_broken {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂]
  [Frm.Mod K Gt] (E : Frm.Pairing K G G₂ Gt) {u : List K} {g₂ : G₂} (hg : g₂ ≠ 0) (P : Frm.Pol Pt) {i : Pt}
  {S : List Pt} (hi : P.cor i = false) (hS : P.ok S) (hiS : i ∈ S) {m₀ m₁ m₂ : In} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂)
  (h12 : m₁ ≠ m₂) {uY : List HY} (hY : uY ≠ []) (z : HX) (g : G) (sc : In → K) (hs : sc m₀ ≠ sc m₁) :
  ((Skel.Dist.unif (Frm.Inv.nz u)).E fun x =>
      (Skel.Dist.unif (Frm.Inv.nz u)).E fun y =>
        (Skel.Dist.unif u).E fun θ => (Skel.Dist.unif u).Pr fun ω => decide (ω ≠ 0 ∧ x + θ * y + sc m₂ ≠ 0)) ≤
    Frm.forge P false (Frm.Inv.bbFullVf E g₂ (fun x => z) g (fun m x => sc m) Pt)
      (Frm.ideal (Frm.Inv.bbStdCls u g₂ (fun x => z) g fun m x => sc m).many P Frm.Inv.z4 uY
        ((Frm.Inv.bbStdCls u g₂ (fun x => z) g fun m x => sc m).src 1))
      (Frm.Inv.bbFullMix g sc i m₀ m₁ m₂)
-/
#guard_msgs in #check Frm.Inv.bbFull_many_broken
/-- info: 'Frm.Inv.bbFull_many_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbFull_many_broken

-- In Boneh–Boyen signing with mask ρ fixed to 1 and scalar sc(m) unhashed, an explicit adversary forges on any m₂ ≠ m₀ with
-- probability 1 in the ideal execution. This assumes the slot's allowed set S has one honest member, every allowed set has an
-- honest member, g, g₂ ≠ 0, and the key range is nonempty.
/--
info: Frm.Inv.bb_mask_needed {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} {g₂ : G₂} (hg : g₂ ≠ 0) (P : Frm.Pol Pt) {i : Pt} {S : List Pt}
  (hi : P.cor i = false) (hS : P.ok S) (hiS : i ∈ S) {m₀ m₂ : In} (h02 : m₀ ≠ m₂) {uY : List HY} (hY : uY ≠ []) (z : HX)
  (hu : u ≠ []) (one : ∀ (j : Pt), j ∈ S → P.cor j = false → j = i)
  (hP : ∀ (W : List Pt), P.ok W → ∃ j, j ∈ W ∧ P.cor j = false) {g : G} (h1 : g ≠ 0) (sc : In → K) :
  Frm.forge P true (Frm.Inv.bbVf E g₂ (fun x => z) g (fun m x => sc m) Pt)
      (Frm.ideal (Frm.Inv.bbBare u g₂ z g sc).prg P Frm.Inv.z4 uY ((Frm.Inv.bbBare u g₂ z g sc).src 1))
      (Frm.Inv.bbRead g sc i S m₀ m₂) =
    1
-/
#guard_msgs in #check Frm.Inv.bb_mask_needed
/-- info: 'Frm.Inv.bb_mask_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_mask_needed

-- The values that a scheme of the inversion class opens are the same for any two bounds on the number of steps that reach its
-- depth.
/--
info: Frm.Inv.go_enough {In X O HX HY Ky Pk Sp : Type} (C : Frm.Inv.Cls Ky Pk Sp In X O HX HY) (k : Ky) (e : Sp × X) (m : In)
  (h : HY) (i j : Nat) (vs : List O) : C.d ≤ i + vs.length → C.d ≤ j + vs.length → C.go k e m h i vs = C.go k e m h j vs
-/
#guard_msgs in #check Frm.Inv.go_enough
/-- info: 'Frm.Inv.go_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.go_enough

-- The values of the sizes in the bound for ECDSA, of which the first annuls the base point.
/--
info: Frm.Test.curve_sizes :
  Frm.Inv.p256 = (Arith.nP256, 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1) ∧
    Frm.Inv.secp256k1 = (Arith.nK256, 2 ^ 256 - 2 ^ 32 - 977) ∧
      Standards.Sp800186.P256.mul Arith.nP256 (some Standards.Sp800186.P256.G) = none ∧
        Standards.Sp800186.secp256k1.mul Arith.nK256 (some Standards.Sp800186.secp256k1.G) = none
-/
#guard_msgs in #check Frm.Test.curve_sizes
/-- info: 'Frm.Test.curve_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.curve_sizes

-- A run of the game with presignatures of the inversion class: each slot runs once, on an accepted input.
/--
info: Frm.Test.cls_single :
  Frm.Test.Says (Frm.Test.cls.single Frm.Test.pol 2 [7])
    [Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key none), Frm.Test.adv Frm.Inv.GA.pub (Frm.Inv.GC.pk 105),
      Frm.Test.adv (Frm.Inv.GA.give 3) Frm.Inv.GC.unit, Frm.Test.adv (Frm.Inv.GA.give 4) Frm.Inv.GC.unit,
      Frm.Test.hon (Frm.SH.key 3) (Frm.SB.key (some (Frm.Inv.Pub.key 105))),
      Frm.Test.hon (Frm.SH.key 5) (Frm.SB.key none), Frm.Test.adv (Frm.Inv.GA.presign 1) (Frm.Inv.GC.sp 6),
      Frm.Test.adv (Frm.Inv.GA.presign 2) (Frm.Inv.GC.sp 0), Frm.Test.stops (Frm.Inv.GA.run 1 8),
      Frm.Test.hon (Frm.SH.approve (3, 8, none)) Frm.SB.unit, Frm.Test.stops (Frm.Inv.GA.run 1 8),
      Frm.Test.hon (Frm.SH.approve (4, 8, none)) Frm.SB.unit,
      Frm.Test.adv Frm.Inv.GA.appr (Frm.Inv.GC.appr [(4, 8, none), (3, 8, none)]), Frm.Test.stops (Frm.Inv.GA.run 1 6),
      Frm.Test.stops (Frm.Inv.GA.run 2 8), Frm.Test.adv (Frm.Inv.GA.run 1 8) (Frm.Inv.GC.vals [130, 166]),
      Frm.Test.stops (Frm.Inv.GA.run 1 8), Frm.Test.adv (Frm.Inv.GA.run 0 8) (Frm.Inv.GC.vals [130, 166]),
      Frm.Test.stops (Frm.Inv.GA.run 1 8), Frm.Test.adv (Frm.Inv.GA.presign 1) (Frm.Inv.GC.sp 6),
      Frm.Test.hon (Frm.SH.hash 1) (Frm.SB.y 7), Frm.Test.adv (Frm.Inv.GA.hash 1) (Frm.Inv.GC.y 7)]
-/
#guard_msgs in #check Frm.Test.cls_single
/-- info: 'Frm.Test.cls_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.cls_single

-- Outputs of the Boneh–Boyen signers and of ECDSA presignatures over Z/7, and the refusal of the verifier on data that are not
-- a key.
/--
info: Frm.Test.inv_signers :
  have u := [0, 1, 2, 3];
  ((Frm.Inv.bbStar u 1 (fun x => ()) 1 fun x1 x2 => x1 + x2).ev (2, 3) 1 1).atoms = [((5, 2), 1 / 2), ((6, 3), 1 / 2)] ∧
    ((Frm.Inv.bbFull [2, 3] 1 (fun x => ()) 1 fun x1 x2 => x1 + x2).ev (1, 2) 1 1).atoms =
        [((0, 2), 1 / 2), ((4, 3), 1 / 2)] ∧
      (have F := Frm.Inv.ecdsaTwo [0, 3] 2 (fun x => x + 1) (fun x => ()) id;
        F.gen.atoms = [((3, 0), 1)] ∧ (F.pre (4, 0)).atoms = [((6, 5, 6), 1)]) ∧
        Frm.Inv.eqVf (fun x => ()) (fun x x_1 x_2 x_3 => True) (Frm.Inv.Pub.slot [] ()) () () = Skel.Prog.ret false
-/
#guard_msgs in #check Frm.Test.inv_signers
/-- info: 'Frm.Test.inv_signers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.inv_signers

-- In the game with presignatures of the inversion class, slots are drawn independently, a run reads its own slot and all
-- callers share H.
/--
info: Frm.Test.cls_hash (G : List (Frm.SB (Frm.Inv.Pub Nat Nat Nat) Nat ⊕ Frm.Inv.GC Nat Nat Nat Nat Nat Nat) → Rat) :
  ((Comp.Tests.script
              [Sum.inl (Frm.SH.approve (3, 8, none)), Sum.inl (Frm.SH.approve (4, 8, none)),
                Sum.inr (Frm.Inv.GA.presign 0), Sum.inr (Frm.Inv.GA.presign 1), Sum.inl (Frm.SH.hash 2),
                Sum.inr (Frm.Inv.GA.run 1 8), Sum.inr (Frm.Inv.GA.hash 9), Sum.inr (Frm.Inv.GA.hash 2),
                Sum.inr (Frm.Inv.GA.hash 5), Sum.inl (Frm.SH.hash 5)]).out
          ((have __src := Frm.Test.cls;
                { gen := __src.gen, pk := __src.pk, kval := __src.kval,
                  slot := fun x => Skel.Dist.map (fun s => (s, 10 * s)) (Skel.Dist.unif [1, 2]), s0 := __src.s0,
                  x0 := __src.x0, o0 := __src.o0, pt := __src.pt, nx := __src.nx, d := __src.d, stop := ⋯ }).single
              Frm.Test.pol 2 [3, 4]).sys).E
      G =
    (Skel.Dist.unif [1, 2]).E fun s =>
      (Skel.Dist.unif [1, 2]).E fun t =>
        (Skel.Dist.unif [3, 4]).E fun a =>
          (Skel.Dist.unif [3, 4]).E fun b =>
            (Skel.Dist.unif [3, 4]).E fun c =>
              G
                [Sum.inl Frm.SB.unit, Sum.inl Frm.SB.unit, Sum.inr (Frm.Inv.GC.sp s), Sum.inr (Frm.Inv.GC.sp t),
                  Sum.inl (Frm.SB.y a),
                  Sum.inr (Frm.Inv.GC.vals [10 + 10 * t + 105, 10 + 10 * t + 105 + 10 * t + t + 8 + b]),
                  Sum.inr (Frm.Inv.GC.y b), Sum.inr (Frm.Inv.GC.y a), Sum.inr (Frm.Inv.GC.y c), Sum.inl (Frm.SB.y c)]
-/
#guard_msgs in #check Frm.Test.cls_hash
/-- info: 'Frm.Test.cls_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.cls_hash

/-! ## Noisy evaluation (Section 4) -/

-- This is correctness for the lattice template of noisy evaluation. Suppose noise coefficients lie in [lo, lo+B−1] ⊆ [−R, R]
-- and decoding corrects every error Σ zᵢβᵢ with |zᵢ| ≤ b+R. If c₂ − app(c₁, s) equals enc(μ) plus an error with coefficients at
-- most b, then for any noise in the support, c₂ plus the opened value decodes to μ.
/--
info: Frm.Ev.Lat.decodes {S O Ct M Pr Pb HX HY : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K O]
  (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) [Frm.Mod K S] {R : Nat} (h1 : -↑R ≤ L.lo) (h2 : L.lo + ↑L.B ≤ ↑R + 1)
  (h : Frm.Ev.Lat.Decodes K L (L.b + R)) {k : S × O} {c : Ct × O × Pr} {x : S × O} (g : (Frm.Ev.Lat.gev K L).good k c)
  (hx : (Frm.Ev.Lat.gev K L).noise.Supp x) :
  L.dec (c.snd.fst + (Frm.Ev.Lat.gev K L).opn c k x) = (Frm.Ev.Lat.gev K L).val c k
-/
#guard_msgs in #check Frm.Ev.Lat.decodes
/-- info: 'Frm.Ev.Lat.decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Lat.decodes

-- Assume linear decryption, B>0, [lo,lo+B)⊆[−r,r], decoding of (b+r)-small errors, a ciphertext with b-small error whose guard
-- returns true without hashing, and an MPC layer that δ-completes the verifying resource. Then honest members of a
-- duplicate-free allowed set in 𝒬 with an honest member run an echo and one opening, which decodes correctly with probability
-- at least 1−δ.
/--
info: Frm.Ev.Lat.complete {Pt Pb O HX HY A' C' : Type} {δ : Rat} (P : Frm.Pol Pt) {Q : List Pt → Prop} {W : List Pt}
  (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i, i ∈ W ∧ P.cor i = false) {S Ct M Pr : Type} (K : Type)
  [Lean.Grind.CommRing K] [Frm.Mod K O] [Frm.Mod K S] (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) (hL : Frm.Ev.Lat.Linear K L)
  (hB : 0 < L.B) {r : Nat} (h1 : -↑r ≤ L.lo) (h2 : L.lo + ↑L.B ≤ ↑r + 1) (h : Frm.Ev.Lat.Decodes K L (L.b + r))
  {who : Pb → Option (List Pt)} {mk : List Pt → Pb} (hw : who (mk W) = some W) (uY : List HY) {n g : Nat} (lt : g < n)
  {k : S × O} {c : Ct × O × Pr} {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat (Ct × O × Pr)) (S × O) O) (Frm.BB Pb O) A' C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Nat (Ct × O × Pr)) (S × O) O ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab Nat (Ct × O × Pr)) (S × O) O ⊕ Pb ⊕ Bool) A' C'} :
  have N := Frm.Ev.Lat.gev K L;
  have V := List.filter (fun i => !P.cor i) W;
  N.guard (N.pub k) c = Frm.HP.ret true →
    N.good k c →
      Frm.Live.Complete δ (Frm.Ev.linBox K P.cor Q 0) ((N.at k).src mk n) R ρ →
        1 ≤
          Frm.Ev.pr (Frm.scheme (N.prg who 0) P uY R)
              (((ρ.left HX HY).right (Pt × Frm.Act Nat (Ct × O × Pr)) Unit).absorb
                (Frm.Live.honestRun (Frm.Live.setup V W (some g)) true V none g c 1
                  (Frm.Ev.Lat.gives K L c.snd.fst (N.val c k)))) +
            δ
-/
#guard_msgs in #check Frm.Ev.Lat.complete
/-- info: 'Frm.Ev.Lat.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Lat.complete

-- For the matrix LWE instance over ℤ_q with k rows and key records of l + w places, the opened map
-- s ↦ (Σ_{j<l} A_{ij} s_j)_{i<k} is ℤ_q-linear in the secret s. This holds for every ciphertext matrix A, key distribution,
-- public key, guard, noise bound, scale Δ and rounding.
/--
info: Frm.Ev.rows_linear {Pb HX HY Pr : Type} {q t Δ l w k B b : Nat} [NeZero q] [NeZero t] {lo : Int}
  {gen : Skel.Dist (Fin (l + w) → Fin q)} {pub : (Fin (l + w) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool} :
  Frm.Ev.Lat.Linear (Fin q) (Frm.Ev.rows q t Δ l w k B b lo gen pub guard)
-/
#guard_msgs in #check Frm.Ev.rows_linear
/-- info: 'Frm.Ev.rows_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rows_linear

-- For the ring instance over any commutative ring K, the opened map s ↦ Σ_{j<l} a_j s_j is K-linear in the key record s
-- of l + w places. This holds for every ciphertext a, element x generating the noise basis, key distribution, public key,
-- encoding, decoding, guard and noise bound.
/--
info: Frm.Ev.ring_linear {Pb HX HY K M Pr : Type} [Lean.Grind.CommRing K] {x : K} {N l w B b : Nat} {lo : Int}
  {gen : Skel.Dist (Fin (l + w) → K)} {pub : (Fin (l + w) → K) → Pb} {enc : M → K} {dec : K → M}
  {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool} :
  Frm.Ev.Lat.Linear K (Frm.Ev.ring x N l w B b lo gen pub enc dec guard)
-/
#guard_msgs in #check Frm.Ev.ring_linear
/-- info: 'Frm.Ev.ring_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.ring_linear

-- Take lattice decryption with q = 2^127 − 1, t = 2^15, Δ = 2^112 − 1, 2^10 rows, flooding uniform on [−2^109, 2^109) and error
-- bound b = 2^30. If the guard is sound, the ideal execution over a standard source with 2^20 noise records realizes F_alg with
-- error 2^(−50) via the standard simulator. For a good ciphertext, rounding c₂ plus any opened share gives its plaintext.
/--
info: Frm.Ev.rows_numbers {Pt Pb Pr HX HY : Type} {l w : Nat} {gen : Skel.Dist (Fin (l + w) → Fin (2 ^ 127 - 1))}
  {pub : (Fin (l + w) → Fin (2 ^ 127 - 1)) → Pb}
  {guard :
    Pb → (Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr → Frm.HP HX HY Bool}
  (who : Pb → Option (List Pt)) (P : Frm.Pol Pt) (mk : List Pt → Pb) {uY : List HY} (hY : uY ≠ [])
  (o0 : Fin (2 ^ 10) → Fin (2 ^ 127 - 1))
  (x0 : (Fin (l + w) → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1))) :
  have N :=
    Frm.Ev.Lat.gev (Fin (2 ^ 127 - 1))
      (Frm.Ev.rows (2 ^ 127 - 1) (2 ^ 15) (2 ^ 112 - 1) l w (2 ^ 10) (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
  (N.Sound →
      Comp.Realizes (1 / 2 ^ 50) (Frm.ideal (N.prg who o0) P x0 uY (N.src mk (2 ^ 20)))
        (Frm.Std.simStd (N.prg who o0) P mk some (2 ^ 20) N.sim) (N.alg.res P true uY)) ∧
    ∀ (s : (Fin (l + w) → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)))
      (c : (Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr)
      (x : (Fin (l + w) → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1))),
      N.good s c →
        N.noise.Supp x → (fun i => Frm.Ev.round (2 ^ 15) (2 ^ 112 - 1) (c.snd.fst i + N.opn c s x i)) = N.val c s
-/
#guard_msgs in #check Frm.Ev.rows_numbers
/-- info: 'Frm.Ev.rows_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rows_numbers

-- If t·Δ ≤ q, the encodings Δμ and Δν of two plaintexts modulo t add up, modulo q, to the encoding of μ + ν plus an integer of
-- size at most q − t·Δ.
/--
info: Frm.Ev.scale_add {q t Δ : Nat} [NeZero q] (hq : t * Δ ≤ q) (μ ν : Fin t) :
  ∃ z, z.natAbs ≤ q - t * Δ ∧ Frm.Ev.scale q Δ μ + Frm.Ev.scale q Δ ν = Frm.Ev.scale q Δ (μ + ν) + ↑z
-/
#guard_msgs in #check Frm.Ev.scale_add
/-- info: 'Frm.Ev.scale_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.scale_add

-- At the parameters of rows_numbers (q = 2^127 − 1, t = 2^15, Δ = 2^112 − 1, 2^10 rows), the sum of at most 2^10 ciphertexts,
-- each with errors up to 2^19 under the key, has errors up to 2^30 and decrypts to the sum of the plaintexts modulo t.
/--
info: Frm.Ev.rows_sum {Pb Pr HX HY ι : Type} {l w : Nat} {gen : Skel.Dist (Fin (l + w) → Fin (2 ^ 127 - 1))}
  {pub : (Fin (l + w) → Fin (2 ^ 127 - 1)) → Pb}
  {guard :
    Pb → (Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr → Frm.HP HX HY Bool}
  {T : List ι} (hT : T.length ≤ 2 ^ 10) (A : ι → Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1))
  (y : ι → Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) (μ : ι → Fin (2 ^ 10) → Fin (2 ^ 15)) {s : Fin (l + w) → Fin (2 ^ 127 - 1)}
  {o : Fin (2 ^ 10) → Fin (2 ^ 127 - 1)} (p : Pr)
  (h :
    ∀ (i : ι) (r : Fin (2 ^ 10)),
      ∃ z, z.natAbs ≤ 2 ^ 19 ∧ y i r - Frm.Ev.inner (A i r) s = Frm.Ev.scale (2 ^ 127 - 1) (2 ^ 112 - 1) (μ i r) + ↑z) :
  have N :=
    Frm.Ev.Lat.gev (Fin (2 ^ 127 - 1))
      (Frm.Ev.rows (2 ^ 127 - 1) (2 ^ 15) (2 ^ 112 - 1) l w (2 ^ 10) (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
  have c := (fun r j => Frm.Lss.ksum T fun x => A x r j, fun r => Frm.Lss.ksum T fun x => y x r, p);
  N.good (s, o) c ∧ N.val c (s, o) = fun r => Frm.Lss.ksum T fun x => μ x r
-/
#guard_msgs in #check Frm.Ev.rows_sum
/-- info: 'Frm.Ev.rows_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rows_sum

-- Take the parameters of rows_numbers, any key distribution, public key and guard, and a valid one-time configuration without
-- conditional release among fewer than q parties. There are a setting whose keys, coins and pads have mass 1 and whose MAC error
-- is q^(−λ), and a list of all records. On the ordinary dealer with 2^20 noise records, a sound guard gives a realization of F_alg
-- with the configuration's error plus 2^(−50), and any guard adds the probability of passing it with a large error.
/--
info: Frm.Arr.rows_dealt {Pr Pb HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (who : Pb → Option (List (Fin a.N)))
  (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ []) {q k : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1)
  (hk : k = 2 ^ 10) (hN : a.N < q) {l e : Nat} {gen : Skel.Dist (Fin (l + e) → Fin q)}
  {pub : (Fin (l + e) → Fin q) → Pb} {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool} :
  ∃ E u,
    E.Total ∧
      Frm.Arr.Lists u ∧
        (∀ (lam : Nat), E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
          let N :=
            Frm.Ev.Lat.gev (Fin q)
              (Frm.Ev.rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
          let p :=
            Frm.Dl.onDealer w E (N.src mk (2 ^ 20)) (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk (2 ^ 20))
              (N.prg who fun x => 0) uY u (fun e_1 => ⋯.elim) fun e_1 => ⋯.elim;
          (N.Sound →
              Comp.Realizes (Frm.Arr.err a E 0 + 1 / 2 ^ 50) p.R
                (p.σ.comp (Frm.Std.simStd (N.prg who fun x => 0) (Frm.Arr.target a w) mk some (2 ^ 20) N.sim))
                (N.alg.res (Frm.Arr.target a w) true uY)) ∧
            ∀ (α : Type)
              (T :
                Skel.Prog (Frm.SH (Fin a.N) ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr) HX ⊕ p.A')
                  (Frm.SB Pb HY ⊕ p.C') α),
              have T' :=
                (Frm.Std.simStd (N.prg who fun x => 0) (Frm.Arr.target a w) mk some (2 ^ 20) N.sim).absorb
                  (p.σ.absorb T);
              Skel.Close
                (Frm.Arr.err a E 0 + 1 / 2 ^ 50 + Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) (Frm.Std.toAsk T'))
                (T.out p.R.sys) (T'.out (N.alg.res (Frm.Arr.target a w) true uY).sys)
-/
#guard_msgs in #check Frm.Arr.rows_dealt
/-- info: 'Frm.Arr.rows_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.rows_dealt

-- For the ring instance over a finite ring K, in a valid one-time configuration without conditional release and any setting
-- (with independent MAC keys if MACs are used), a list of all records exists. On the ordinary dealer a sound guard gives a
-- realization of F_alg with the configuration's error plus n·d·b/B, for n noise records and d powers of x. The setting
-- over K is a hypothesis.
/--
info: Frm.Arr.ring_dealt {K M Pr Pb HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (who : Pb → Option (List (Fin a.N)))
  (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ []) [Lean.Grind.CommRing K] {uK : List K} (hK : Frm.Arr.Lists uK)
  (n : Nat) {x : K} {d l e B b : Nat} {lo : Int} {gen : Skel.Dist (Fin (l + e) → K)} {pub : (Fin (l + e) → K) → Pb}
  {enc : M → K} {dec : K → M} {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool}
  (E : Frm.Arr.Env a K ((Fin (l + e) → K) × K) K)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam) :
  have N := Frm.Ev.Lat.gev K (Frm.Ev.ring x d l e B b lo gen pub enc dec guard);
  ∃ u,
    Frm.Arr.Lists u ∧
      have p :=
        Frm.Dl.onDealer w E (N.src mk n) (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk n) (N.prg who 0) uY u
          (fun e_1 => ⋯.elim) fun e_1 => ⋯.elim;
      N.Sound →
        Comp.Realizes (Frm.Arr.err a E 0 + ↑n * (↑d * (↑b / ↑B))) p.R
          (p.σ.comp (Frm.Std.simStd (N.prg who 0) (Frm.Arr.target a w) mk some n N.sim))
          (N.alg.res (Frm.Arr.target a w) true uY)
-/
#guard_msgs in #check Frm.Arr.ring_dealt
/-- info: 'Frm.Arr.ring_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.ring_dealt

-- If φ is a ring homomorphism from F to K, the ring instance is linear over F acting through φ, and its key, noise, bound on
-- the error, opened value and simulated value are the same over F as over K.
/--
info: Frm.Ev.ring_scalars {F K M Pr Pb HX HY : Type} [Lean.Grind.CommRing F] [Lean.Grind.CommRing K] {φ : F → K}
  (h : Frm.Ev.Scalars φ) {x : K} {N l w B b : Nat} {lo : Int} {gen : Skel.Dist (Fin (l + w) → K)}
  {pub : (Fin (l + w) → K) → Pb} {enc : M → K} {dec : K → M} {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool} :
  have L := Frm.Ev.ring x N l w B b lo gen pub enc dec guard;
  Frm.Ev.Lat.Linear F L ∧ Frm.Ev.Lat.gev F L = Frm.Ev.Lat.gev K L
-/
#guard_msgs in #check Frm.Ev.ring_scalars
/-- info: 'Frm.Ev.ring_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.ring_scalars

-- The ring Cyc F k, built from F by k square roots starting at −1, is F[x]/(x^N + 1) for N = 2^k: x^N = −1, the constants form
-- a ring homomorphism, and N coefficient maps are linear over F, read 1, x, …, x^(N−1) as unit vectors, take all values and
-- determine an element.
/--
info: Frm.Ev.Cyc.basis {F : Type} [Lean.Grind.CommRing F] (k : Nat) :
  Frm.Ev.Cyc.x F k ^ 2 ^ k = -1 ∧
    Frm.Ev.Scalars (Frm.Ev.Cyc.const k) ∧
      (∀ (i : Nat) (y z : Frm.Ev.Cyc F k) (r : F),
          Frm.Ev.Cyc.co k i (y + Frm.Ev.Cyc.const k r * z) = Frm.Ev.Cyc.co k i y + r * Frm.Ev.Cyc.co k i z) ∧
        (∀ (i j : Nat), i < 2 ^ k → j < 2 ^ k → Frm.Ev.Cyc.co k i (Frm.Ev.Cyc.x F k ^ j) = if i = j then 1 else 0) ∧
          (∀ (f : Nat → F) (i : Nat), i < 2 ^ k → Frm.Ev.Cyc.co k i (Frm.Ev.Cyc.of k f) = f i) ∧
            ∀ (y z : Frm.Ev.Cyc F k), (∀ (i : Nat), i < 2 ^ k → Frm.Ev.Cyc.co k i y = Frm.Ev.Cyc.co k i z) → y = z
-/
#guard_msgs in #check Frm.Ev.Cyc.basis
/-- info: 'Frm.Ev.Cyc.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Cyc.basis

-- If 2 is a square in F and 1 ≠ 0, then F[x]/(x^N + 1) with N = 2^k ≥ 4 has zero divisors, so it fails the condition that the
-- results on MAC openings put on the scalars.
/--
info: Frm.Ev.Cyc.not_free {F : Type} [Lean.Grind.CommRing F] {c : F} (hc : c * c = 2) (h1 : 1 ≠ 0) (k : Nat) :
  ¬Frm.Mac.Free (Frm.Ev.Cyc F (k + 2)) (Frm.Ev.Cyc F (k + 2))
-/
#guard_msgs in #check Frm.Ev.Cyc.not_free
/-- info: 'Frm.Ev.Cyc.not_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Cyc.not_free

-- Let a finite field F with more elements than parties map into a finite ring K by a ring homomorphism. For the ring instance
-- over K, each valid one-time configuration without conditional release, with or without MACs, has a setting with scalars F,
-- keys, coins and pads of mass 1 and MAC error |F|^(−λ), and a list of all records. On the ordinary dealer a sound guard gives
-- a realization of F_alg with the configuration's error plus n·d·b/B, and any guard adds the probability of passing it with a
-- large error.
/--
info: Frm.Arr.ring_field {F K M Pr Pb HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (who : Pb → Option (List (Fin a.N)))
  (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ []) [Lean.Grind.Field F] [Lean.Grind.CommRing K] {φ : F → K}
  (h : Frm.Ev.Scalars φ) {uF : List F} (hF : Frm.Arr.Lists uF) (hN : a.N < uF.length) {uK : List K}
  (hK : Frm.Arr.Lists uK) (n : Nat) {x : K} {d l e B b : Nat} {lo : Int} {gen : Skel.Dist (Fin (l + e) → K)}
  {pub : (Fin (l + e) → K) → Pb} {enc : M → K} {dec : K → M} {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool} :
  ∃ E u,
    E.Total ∧
      Frm.Arr.Lists u ∧
        (∀ (lam : Nat), E.eps lam = (↑uF.length)⁻¹ ^ lam) ∧
          Frm.Arr.Noisy hf w who mk E (Frm.Ev.Lat.gev K (Frm.Ev.ring x d l e B b lo gen pub enc dec guard)) n uY u
            (↑n * (↑d * (↑b / ↑B)))
-/
#guard_msgs in #check Frm.Arr.ring_field
/-- info: 'Frm.Arr.ring_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.ring_field

-- Module LWE over Z_q[x]/(x^1024 + 1) with q = 2^127 − 1, 15 bits in each coefficient scaled by 2^112 − 1, errors up to 2^30
-- and noise on 2^110 integers. The ring fails the condition that the results on MAC openings put on the scalars. With scalars
-- Z_q each valid one-time configuration without conditional release among fewer than q parties has a setting with MAC error
-- q^(−λ). The opened value of a ciphertext with a bounded error decodes to the output. Under a sound guard 2^20 slots cost
-- 2^(−50) beside the configuration's error, and any guard adds the probability of passing it with a large error.
/--
info: Frm.Arr.cyc_dealt {Pr Pb HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (who : Pb → Option (List (Fin a.N)))
  (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ []) {q k : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hk : k = 10)
  (hN : a.N < q) {l e : Nat} {gen : Skel.Dist (Fin (l + e) → Frm.Ev.Cyc (Fin q) k)}
  {pub : (Fin (l + e) → Frm.Ev.Cyc (Fin q) k) → Pb}
  {guard : Pb → (Fin l → Frm.Ev.Cyc (Fin q) k) × Frm.Ev.Cyc (Fin q) k × Pr → Frm.HP HX HY Bool} :
  ¬Frm.Mac.Free (Frm.Ev.Cyc (Fin q) k) (Frm.Ev.Cyc (Fin q) k) ∧
    ∃ E u,
      E.Total ∧
        Frm.Arr.Lists u ∧
          (∀ (lam : Nat), E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
            have N :=
              Frm.Ev.Lat.gev (Frm.Ev.Cyc (Fin q) k)
                (Frm.Ev.ring (Frm.Ev.Cyc.x (Fin q) k) (2 ^ k) l e (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub
                  (Frm.Arr.cycEnc q (2 ^ 15) (2 ^ 112 - 1) k) (Frm.Arr.cycDec q (2 ^ 15) (2 ^ 112 - 1) k) guard);
            (∀ (s : (Fin (l + e) → Frm.Ev.Cyc (Fin q) k) × Frm.Ev.Cyc (Fin q) k)
                (c : (Fin l → Frm.Ev.Cyc (Fin q) k) × Frm.Ev.Cyc (Fin q) k × Pr)
                (y : (Fin (l + e) → Frm.Ev.Cyc (Fin q) k) × Frm.Ev.Cyc (Fin q) k),
                N.good s c →
                  N.noise.Supp y → Frm.Arr.cycDec q (2 ^ 15) (2 ^ 112 - 1) k (c.snd.fst + N.opn c s y) = N.val c s) ∧
              Frm.Arr.Noisy hf w who mk E N (2 ^ 20) uY u (1 / 2 ^ 50)
-/
#guard_msgs in #check Frm.Arr.cyc_dealt
/-- info: 'Frm.Arr.cyc_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.cyc_dealt

-- At the parameters of cyc_dealt and for each degree 2^k, let the public key hold m samples whose errors have coefficients of
-- size at most η, with m·η = 2^30. The guard that reads the list of samples and the plaintext in the clear and checks the
-- ciphertext against them is sound, and it accepts each sum of at most m samples plus an encoded plaintext.
/--
info: Frm.Arr.cyc_sound {HX HY : Type} {q k l m η : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hm : m * η = 2 ^ 30) {Z : Type}
  (A : Fin m → Fin l → Frm.Ev.Cyc (Fin q) k) {gen : Skel.Dist (Fin (l + m) → Frm.Ev.Cyc (Fin q) k)} :
  have enc := Frm.Arr.cycEnc q (2 ^ 15) (2 ^ 112 - 1) k;
  have pub := fun s => Sum.inl fun i => Frm.Ev.inner (A i) s + s (Fin.natAdd l i);
  have L :=
    Frm.Ev.ring (Frm.Ev.Cyc.x (Fin q) k) (2 ^ k) l m (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub enc
      (Frm.Arr.cycDec q (2 ^ 15) (2 ^ 112 - 1) k) (Frm.Arr.coinGuard A enc);
  (∀ (s : Fin (l + m) → Frm.Ev.Cyc (Fin q) k),
      gen.Supp s → ∀ (i : Fin m), Frm.Ev.Small (Frm.Ev.Cyc (Fin q) k) η L.bs (s (Fin.natAdd l i))) →
    (Frm.Ev.Lat.gev (Frm.Ev.Cyc (Fin q) k) L).Sound ∧
      ∀ (s : Fin (l + m) → Frm.Ev.Cyc (Fin q) k) (I : List (Fin m)) (μ : Fin (2 ^ k) → Fin (2 ^ 15)),
        I.length ≤ m →
          L.guard (pub s)
              (fun j => Frm.Lss.ksum I fun x => A x j,
                (Frm.Lss.ksum I fun i => Frm.Ev.inner (A i) s + s (Fin.natAdd l i)) + enc μ, I, μ) =
            Frm.HP.ret true
-/
#guard_msgs in #check Frm.Arr.cyc_sound
/-- info: 'Frm.Arr.cyc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.cyc_sound

-- Consider Regev encryption with m public-key samples where t·Δ ≤ q, 2mη < Δ, and every key in the support of Gen has integer
-- errors of absolute value at most η. The guard checks each row against a plaintext and a listed subset of at most m samples,
-- both given in the clear. This guard is sound with b = mη.
/--
info: Frm.Ev.regev_sound {Pt HX HY : Type} {q t : Nat} [NeZero q] [NeZero t] (Δ l k m B η : Nat) (lo : Int)
  (A : Fin m → Fin l → Fin q) (gen : Skel.Dist (Fin (l + m) → Fin q)) (hq : t * Δ ≤ q) (hr : 2 * (m * η) < Δ)
  (hg : ∀ (s : Fin (l + m) → Fin q), gen.Supp s → ∀ (i : Fin m), ∃ z, z.natAbs ≤ η ∧ s (Fin.natAdd l i) = ↑z) :
  (Frm.Ev.Lat.gev (Fin q) (Frm.Ev.regev Δ l k m B η lo A gen Pt HX HY)).Sound
-/
#guard_msgs in #check Frm.Ev.regev_sound
/-- info: 'Frm.Ev.regev_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.regev_sound

-- Consider the one-dimensional instance over ℤ_q with key uniform on {b, −b}, encoding by scaling with Δ, rounding to ℤ_t, and
-- a guard accepting only a = 1, c = 0. If tΔ ≤ q and 2b < Δ, the guard is sound: for every key, each accepted query satisfies c
-- − as = enc(dec(c − as)) + z with |z| ≤ b.
/--
info: Frm.Ev.edge_sound {Pt HX HY : Type} {q t Δ B b : Nat} [NeZero q] [NeZero t] (hq : t * Δ ≤ q) (hr : 2 * b < Δ) :
  (Frm.Ev.Lat.gev (Fin q) (Frm.Ev.edge q t Δ B b Pt HX HY)).Sound
-/
#guard_msgs in #check Frm.Ev.edge_sound
/-- info: 'Frm.Ev.edge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.edge_sound

-- For Regev encryption over ℤ_q with t·Δ ≤ q and 2mη < Δ, take a ciphertext whose slots sum at most m samples b_i = ⟨A_i,s⟩ +
-- e_i with |e_i| ≤ η and add Δμ. For every A, guard and proof component, it is good: residue minus encoded decryption has
-- integer unit-vector coefficients of size at most mη. It decrypts exactly to μ.
/--
info: Frm.Ev.regev_good {Pb HX HY : Type} {q t Δ B : Nat} [NeZero q] [NeZero t] {l k m η : Nat} {lo : Int}
  {gen : Skel.Dist (Fin (l + m) → Fin q)} {Pr : Type} {pub : (Fin (l + m) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool} (hq : t * Δ ≤ q)
  (hr : 2 * (m * η) < Δ) (A : Fin m → Fin l → Fin q) {s : Fin (l + m) → Fin q}
  (hs : ∀ (i : Fin m), ∃ z, z.natAbs ≤ η ∧ s (Fin.natAdd l i) = ↑z) (I : Fin k → List (Fin m))
  (hI : ∀ (r : Fin k), (I r).length ≤ m) (μ : Fin k → Fin t) (π : Pr) (o : Fin k → Fin q) :
  have N := Frm.Ev.Lat.gev (Fin q) (Frm.Ev.rows q t Δ l m k B (m * η) lo gen pub guard);
  have c :=
    (fun r j => Frm.Lss.ksum (I r) fun x => A x j, fun r =>
      (Frm.Lss.ksum (I r) fun i => Frm.Ev.inner (A i) s + s (Fin.natAdd l i)) + Frm.Ev.scale q Δ (μ r), π);
  N.good (s, o) c ∧ N.val c (s, o) = μ
-/
#guard_msgs in #check Frm.Ev.regev_good
/-- info: 'Frm.Ev.regev_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.regev_good

-- In F_alg with key k ← Gen, fix a key-independent set U of inputs lying in V(k) for every k in the support of Gen. If the
-- distinguisher never has an honest party approve an input outside U, then the probability that an honest party approves some
-- input outside V(k) is exactly 0.
/--
info: Frm.Std.offside_zero {Pt Pb In X Out HX HY α : Type} (F : Frm.Alg X Pb In Out HX HY) (P : Frm.Pol Pt) (once : Bool)
  (uY : List HY) (V : X → In → Prop) {U : In → Prop} (h : ∀ (k : X) (m : In), F.gen.Supp k → U m → V k m)
  {T : Skel.Prog (Frm.Ev.TQ Pt In HX) (Frm.Ev.TA Pt Pb In Out HY) α} (hT : Skel.Prog.Budget (Frm.Std.outside P U) T 0) :
  Frm.Std.offside F P once uY V T = 0
-/
#guard_msgs in #check Frm.Std.offside_zero
/-- info: 'Frm.Std.offside_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.offside_zero

-- In F_alg, suppose Gen has total probability 1, party i is honest and the input m lies outside V(k) for every key k in the
-- support of Gen. Then the single call in which i approves m, for one set or for all sets, makes an honest approval outside
-- V(k) with probability exactly 1.
/--
info: Frm.Std.offside_one {Pt Pb In X Out HX HY : Type} (F : Frm.Alg X Pb In Out HX HY) (P : Frm.Pol Pt) (once : Bool)
  (uY : List HY) (V : X → In → Prop) (hF : F.gen.mass = 1) {i : Pt} (hi : P.cor i = false) {m : In}
  (h : ∀ (k : X), F.gen.Supp k → ¬V k m) (o : Option (List Pt)) :
  Frm.Std.offside F P once uY V (Comp.call (Sum.inl (Frm.SH.approve (i, m, o)))) = 1
-/
#guard_msgs in #check Frm.Std.offside_one
/-- info: 'Frm.Std.offside_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.offside_one

-- In F_alg with key k ← Gen, suppose that the inputs in U(pk) lie in V(k) for each key k with public key pk. If the distinguisher
-- has honest parties approve only inputs in U(pk) as long as the parties report pk or no key, whatever the other answers are,
-- the probability that an honest party approves an input outside V(k) is exactly 0.
/--
info: Frm.Std.offside_within {Pt Pb In X Out HX HY α : Type} (P : Frm.Pol Pt) (F : Frm.Alg X Pb In Out HX HY) (once : Bool)
  (uY : List HY) (V : X → In → Prop) {U : Pb → In → Prop} (h : ∀ (k : X) (m : In), F.gen.Supp k → U (F.pub k) m → V k m)
  {T : Skel.Prog (Frm.SH Pt In HX ⊕ Frm.FA Pt In HX) (Frm.SB Pb HY ⊕ Frm.FC Pt Pb In Out HY) α}
  (hT : ∀ (k : X), F.gen.Supp k → Frm.Std.Within P (U (F.pub k)) (F.pub k) T) : Frm.Std.offside F P once uY V T = 0
-/
#guard_msgs in #check Frm.Std.offside_within
/-- info: 'Frm.Std.offside_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.offside_within

-- The same for the scheme with presignatures as an oracle.
/--
info: Frm.Pre.offside_within {Pt Pb Pp In X Out HX HY α : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (P : Frm.Pol Pt)
  (uY : List HY) (V : X → In → Prop) {U : Pb → In → Prop} (h : ∀ (k : X) (m : In), F.gen.Supp k → U (F.pub k) m → V k m)
  {T : Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Pre.QA Pt In HX) (Frm.SB Pb HY ⊕ Frm.Pre.QC Pt Pb Pp In Out HY) α}
  (hT : ∀ (k : X), F.gen.Supp k → Frm.Std.Within P (U (F.pub k)) (F.pub k) T) : Frm.Pre.offside F P uY V T = 0
-/
#guard_msgs in #check Frm.Pre.offside_within
/-- info: 'Frm.Pre.offside_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.offside_within

-- A distinguisher that makes calls of the adversary, reads the public key pk at a party, draws an input in U(pk), has parties
-- approve it and goes on in the same way meets this premise. Calls of the adversary alone meet it.
/--
info: Frm.Std.within_send {Pt Pb In HX HY A C α β : Type} (P : Frm.Pol Pt) {U : Pb → In → Prop} {enc : Pb → Skel.Dist In}
  (h : ∀ (p : Pb) (m : In), (enc p).Supp m → U p m) (pre : Skel.Prog A C β) (i : Pt) (L : List Pt) (p : Pb) :
  (∀ (post : In → Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB Pb HY ⊕ C) α),
      (∀ (m : In), Frm.Std.Within P (U p) p (post m)) → Frm.Std.Within P (U p) p (Frm.Std.send pre i enc L post)) ∧
    ∀ (W : Skel.Prog A C α), Frm.Std.Within P (U p) p (Comp.inR W)
-/
#guard_msgs in #check Frm.Std.within_send
/-- info: 'Frm.Std.within_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.within_send

-- If the key is given to an honest party that then approves an input drawn from enc(pk), the probability of an honest approval
-- outside V(k) is exactly the probability over k and enc(pk) that the input lies outside V(k).
/--
info: Frm.Std.offside_send {Pt Pb In X Out HX HY : Type} (P : Frm.Pol Pt) (F : Frm.Alg X Pb In Out HX HY) (once : Bool)
  (uY : List HY) (V : X → In → Prop) {i : Pt} (hi : P.cor i = false) (enc : Pb → Skel.Dist In) :
  Frm.Std.offside F P once uY V (Frm.Std.send (Comp.call (Frm.FA.give i)) i enc [i] fun x => Skel.Prog.ret ()) =
    F.gen.E fun k => (enc (F.pub k)).Pr fun m => decide ¬V k m
-/
#guard_msgs in #check Frm.Std.offside_send
/-- info: 'Frm.Std.offside_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.offside_send

-- A sender of Regev encryptions under the reported public key, each row a sum of at most m samples plus a scaled plaintext,
-- meets the premise on approvals, whatever the adversary calls before and after.
/--
info: Frm.Ev.regev_send {Pt Pr HX HY : Type} {q t : Nat} [NeZero q] [NeZero t] (Δ : Nat) {l k m : Nat}
  (A : Fin m → Fin l → Fin q) {A' C' α β : Type} {d : Skel.Dist (Fin k → List (Fin m) × Fin t)}
  (hd : ∀ (z : Fin k → List (Fin m) × Fin t), d.Supp z → ∀ (r : Fin k), (z r).fst.length ≤ m) (π : Pr) (P : Frm.Pol Pt)
  (pre : Skel.Prog A' C' β) (i : Pt) (L : List Pt)
  (post : (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Skel.Prog A' C' α) (p : (Fin m → Fin q) ⊕ List Pt) :
  Frm.Std.Within P (Frm.Ev.RegevCt Δ A t p) p
    (Frm.Std.send pre i (Frm.Ev.regevEnc Δ A d π) L fun c => Comp.inR (post c))
-/
#guard_msgs in #check Frm.Ev.regev_send
/-- info: 'Frm.Ev.regev_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.regev_send

-- In the ideal execution with one honest party, one noise record and a guard that accepts, such a sender followed by the calls
-- that make the record, bind the slot and open it receives the opened value for its input, with the full distribution.
/--
info: Frm.Ev.Gev.send_opens {Pb In X O Out HX HY : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (o0 : O) {uY : List HY}
  (hg : ∀ (p : Pb) (m : In), N.guard p m = Frm.HP.ret true) {who : Pb → Option (List Unit)} {mk : List Unit → Pb}
  (hw : who (mk [()]) = some [()]) (x0 : X) (enc : Pb → Skel.Dist In) (G : Option O → Rat) :
  ((Frm.Std.send (Comp.call (Sum.inr (Sum.inl (Frm.Std.SA.give ())))) () enc [()] fun m =>
              Comp.inR (Frm.Ev.openOne m)).out
          (Frm.ideal (N.prg who o0) { cor := fun x => false, ok := fun x => x = [()] } x0 uY (N.src mk 1)).sys).E
      G =
    N.gen.E fun k => (enc (N.pub k)).E fun m => N.noise.E fun x => G (some (N.opn m k x))
-/
#guard_msgs in #check Frm.Ev.Gev.send_opens
/-- info: 'Frm.Ev.Gev.send_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.send_opens

-- Take Regev encryption with q = 2^127 − 1, t = 2^15, 2^31 < Δ ≤ q/t, 2^10 rows, flooding uniform on [−2^109, 2^109), and m samples
-- with errors at most η, mη = 2^30. With 2^20 noise records the ideal execution realizes F_alg with error 2^(−50) under the guard
-- that reads coins and plaintext. Under any guard, with an honest member in every allowed set, this one-sided bound holds for
-- each distinguisher that reads pk at a party and, whatever the other answers are, has only encryptions under pk honestly approved.
/--
info: Frm.Ev.regev_numbers {Pt Pr HX HY : Type} {Δ l m η : Nat} (hm : m * η = 2 ^ 30) (hq : 2 ^ 15 * Δ ≤ 2 ^ 127 - 1)
  (hΔ : 2 ^ 31 < Δ) (A : Fin m → Fin l → Fin (2 ^ 127 - 1)) {gen : Skel.Dist (Fin (l + m) → Fin (2 ^ 127 - 1))}
  (hg :
    ∀ (s : Fin (l + m) → Fin (2 ^ 127 - 1)), gen.Supp s → ∀ (i : Fin m), ∃ z, z.natAbs ≤ η ∧ s (Fin.natAdd l i) = ↑z)
  (who : (Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt → Option (List Pt)) (P : Frm.Pol Pt) {uY : List HY} (hY : uY ≠ [])
  (o0 : Fin (2 ^ 10) → Fin (2 ^ 127 - 1))
  (x0 : (Fin (l + m) → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1))) :
  (have N := Frm.Ev.Lat.gev (Fin (2 ^ 127 - 1)) (Frm.Ev.regev Δ l (2 ^ 10) m (2 ^ 110) η (-2 ^ 109) A gen Pt HX HY);
    Comp.Realizes (1 / 2 ^ 50) (Frm.ideal (N.prg who o0) P x0 uY (N.src Sum.inr (2 ^ 20)))
      (Frm.Std.simStd (N.prg who o0) P Sum.inr some (2 ^ 20) N.sim) (N.alg.res P true uY)) ∧
    ∀
      (guard :
        (Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt →
          (Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr → Frm.HP HX HY Bool),
      have N :=
        Frm.Ev.Lat.gev (Fin (2 ^ 127 - 1))
          (Frm.Ev.rows (2 ^ 127 - 1) (2 ^ 15) Δ l m (2 ^ 10) (2 ^ 110) (m * η) (-2 ^ 109) gen (Frm.Ev.regevPub A Pt)
            guard);
      (∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) →
        ∀ (α : Type)
          (T :
            Skel.Prog
              (Frm.SH Pt ((Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr) HX ⊕
                Frm.EA Pt ((Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr) Nat ⊕
                  Frm.Std.SA Pt ⊕ HX)
              (Frm.SB ((Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt) HY ⊕
                Frm.EC Pt ((Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt)
                    ((Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) × (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) × Pr)
                    (Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) ⊕
                  (((Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt) ⊕ Bool) ⊕ HY)
              α),
          (∀ (p : (Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt), Frm.Std.Within P (Frm.Ev.RegevCt Δ A (2 ^ 15) p) p T) →
            Skel.Close (1 / 2 ^ 50) (T.out (Frm.ideal (N.prg who o0) P x0 uY (N.src Sum.inr (2 ^ 20))).sys)
              (((Frm.Std.simStd (N.prg who o0) P Sum.inr some (2 ^ 20) N.sim).absorb T).out (N.alg.res P true uY).sys)
-/
#guard_msgs in #check Frm.Ev.regev_numbers
/-- info: 'Frm.Ev.regev_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.regev_numbers

-- At the same parameters and bound on the errors, each valid one-time configuration without conditional release and with fewer
-- than q parties has a setting on the ordinary dealer in which, for the same distinguishers, decryption under any guard is F_alg
-- up to the configuration's error plus 2^(−50), one-sidedly.
/--
info: Frm.Arr.regev_dealt {Pr HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) {q k Δ l m η : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1)
  (hk : k = 2 ^ 10) (hm : m * η = 2 ^ 30) (hN : a.N < q) (ht : 2 ^ 15 * Δ ≤ q) (hΔ : 2 ^ 31 < Δ)
  (A : Fin m → Fin l → Fin q) {gen : Skel.Dist (Fin (l + m) → Fin q)}
  (hg : ∀ (s : Fin (l + m) → Fin q), gen.Supp s → ∀ (i : Fin m), ∃ z, z.natAbs ≤ η ∧ s (Fin.natAdd l i) = ↑z)
  {guard : (Fin m → Fin q) ⊕ List (Fin a.N) → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool}
  (who : (Fin m → Fin q) ⊕ List (Fin a.N) → Option (List (Fin a.N))) {uY : List HY} (hU : uY ≠ []) :
  ∃ E u,
    E.Total ∧
      Frm.Arr.Lists u ∧
        (∀ (lam : Nat), E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
          let N :=
            Frm.Ev.Lat.gev (Fin q)
              (Frm.Ev.rows q (2 ^ 15) Δ l m k (2 ^ 110) (m * η) (-2 ^ 109) gen (Frm.Ev.regevPub A (Fin a.N)) guard);
          let p :=
            Frm.Dl.onDealer w E (N.src Sum.inr (2 ^ 20))
              (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) Sum.inr (2 ^ 20)) (N.prg who fun x => 0) uY u
              (fun e => ⋯.elim) fun e => ⋯.elim;
          ∀ (α : Type)
            (T :
              Skel.Prog (Frm.SH (Fin a.N) ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr) HX ⊕ p.A')
                (Frm.SB ((Fin m → Fin q) ⊕ List (Fin a.N)) HY ⊕ p.C') α),
            (∀ (y : (Fin m → Fin q) ⊕ List (Fin a.N)),
                Frm.Std.Within (Frm.Arr.target a w) (Frm.Ev.RegevCt Δ A (2 ^ 15) y) y T) →
              Skel.Close (Frm.Arr.err a E 0 + 1 / 2 ^ 50) (T.out p.R.sys)
                (((Frm.Std.simStd (N.prg who fun x => 0) (Frm.Arr.target a w) Sum.inr some (2 ^ 20) N.sim).absorb
                      (p.σ.absorb T)).out
                  (N.alg.res (Frm.Arr.target a w) true uY).sys)
-/
#guard_msgs in #check Frm.Arr.regev_dealt
/-- info: 'Frm.Arr.regev_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.regev_dealt

-- The uniform distribution on keys whose m errors have size at most η has total probability 1 and this set as its support.
/--
info: Frm.Arr.regev_keys (q l m η : Nat) [NeZero q] :
  ∃ u,
    u.Nodup ∧
      (Skel.Dist.unif u).mass = 1 ∧
        ∀ (s : Fin (l + m) → Fin q),
          (Skel.Dist.unif u).Supp s ↔ ∀ (i : Fin m), ∃ z, z.natAbs ≤ η ∧ s (Fin.natAdd l i) = ↑z
-/
#guard_msgs in #check Frm.Arr.regev_keys
/-- info: 'Frm.Arr.regev_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.regev_keys

-- Over a ring with errors on 1, x, …, x^(d−1), if dec removes errors up to mη, a sum of at most m public-key samples with errors
-- at most η, plus the encoded plaintext μ, is good with b = mη under any guard and decrypts exactly to μ.
/--
info: Frm.Ev.ring_good {Pb Pr M HX HY K : Type} [Lean.Grind.CommRing K] {x : K} {d l m B η : Nat} {lo : Int}
  {gen : Skel.Dist (Fin (l + m) → K)} {enc : M → K} {dec : K → M} {pub : (Fin (l + m) → K) → Pb}
  {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool} (A : Fin m → Fin l → K) {s : Fin (l + m) → K} :
  have L := Frm.Ev.ring x d l m B (m * η) lo gen pub enc dec guard;
  Frm.Ev.Lat.Decodes K L (m * η) →
    (∀ (i : Fin m), Frm.Ev.Small K η L.bs (s (Fin.natAdd l i))) →
      ∀ (I : List (Fin m)),
        I.length ≤ m →
          ∀ (μ : M) (π : Pr) (o : K),
            have c :=
              (fun j => Frm.Lss.ksum I fun x => A x j,
                (Frm.Lss.ksum I fun i => Frm.Ev.inner (A i) s + s (Fin.natAdd l i)) + enc μ, π);
            (Frm.Ev.Lat.gev K L).good (s, o) c ∧ (Frm.Ev.Lat.gev K L).val c (s, o) = μ
-/
#guard_msgs in #check Frm.Ev.ring_good
/-- info: 'Frm.Ev.ring_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.ring_good

-- Consider a guarded evaluation whose guard is sound: for every key in the support of the key generator and every input, each
-- accepting branch of the guard, for all answers of H, implies the input is good. Then every adversary with access to H and the
-- evaluation oracle gets an output on an input that is not good with probability exactly 0.
/--
info: Frm.Ev.Gev.unsound_zero {Pb In X O Out HX HY α : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (uY : List HY)
  (hs : N.Sound) (D : Pb → Skel.Prog (HX ⊕ In) (HY ⊕ Option Out) α) :
  Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) D = 0
-/
#guard_msgs in #check Frm.Ev.Gev.unsound_zero
/-- info: 'Frm.Ev.Gev.unsound_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.unsound_zero

-- Without soundness of the guard, a counterexample exists. If key generation has total probability 1 and some input, computed
-- from the public key, is accepted by the guard with no query to H but is not good for every supported key, then the adversary
-- asking that single input gets an output on a bad input with probability 1.
/--
info: Frm.Ev.Gev.unsound_one {Pb In X O Out HX HY : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (uY : List HY)
  (hF : N.gen.mass = 1) {m : Pb → In}
  (h : ∀ (k : X), N.gen.Supp k → N.guard (N.pub k) (m (N.pub k)) = Frm.HP.ret true ∧ ¬N.good k (m (N.pub k))) :
  (Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) fun p => Comp.call (Sum.inr (m p))) = 1
-/
#guard_msgs in #check Frm.Ev.Gev.unsound_one
/-- info: 'Frm.Ev.Gev.unsound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.unsound_one

-- Take a scalar scheme with key ±b, flooding uniform on [0, B) and one noise record. Assume t·Δ ≤ q, 2b < Δ, 0 < B, B + 2b ≤ q,
-- and that one honest approval accepts the ciphertext (1, 0). If a single simulator realizes F_alg from the ideal execution for
-- both fixed keys with error δ, then δ ≥ min(2b, B)/(2B).
/--
info: Frm.Ev.flood_needed {Pt HX HY : Type} {q t Δ B b : Nat} [NeZero q] [NeZero t] (hq : t * Δ ≤ q) (hr : 2 * b < Δ)
  (hB : 0 < B) (hw : B + 2 * b ≤ q) (P : Frm.Pol Pt) {i : Pt} (hi : P.cor i = false)
  (hs : P.Signed true [(i, (1, 0, ()), none)] (1, 0, ())) {uY : List HY} (o0 : Fin q) (x0 : Fin q × Fin q) {δ : Rat}
  {σ :
    Comp.Simu (Frm.EA Pt (Fin q × Fin q × Unit) Nat ⊕ Frm.Std.SA Pt ⊕ HX)
      (Frm.EC Pt (List Pt) (Fin q × Fin q × Unit) (Fin q) ⊕ (List Pt ⊕ Bool) ⊕ HY) (Frm.FA Pt (Fin q × Fin q × Unit) HX)
      (Frm.FC Pt (List Pt) (Fin q × Fin q × Unit) (Option (Fin t)) HY)} :
  have N := Frm.Ev.Lat.gev (Fin q) (Frm.Ev.edge q t Δ B b Pt HX HY);
  (∀ (s : Fin q),
      s ∈ [↑(-↑b), ↑↑b] →
        Comp.Realizes δ (Frm.ideal (N.prg some o0) P x0 uY ((N.at (s, 0)).src id 1)) σ
          ((N.at (s, 0)).alg.res P true uY)) →
    ↑(min (2 * b) B) / (2 * ↑B) ≤ δ
-/
#guard_msgs in #check Frm.Ev.flood_needed
/-- info: 'Frm.Ev.flood_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.flood_needed

/-! ## Linear systems (Section 4) -/

-- Take an oil–vinegar scheme whose form is linear in its second argument, whose oil map is linear and whose public map vanishes
-- on oil. If salts have total probability 1, oracle answers come from a nonempty list, and the key, not necessarily generated,
-- has full-rank vinegar values, then signing and verifying accepts with probability 1 from any oracle table.
/--
info: Frm.Oil.verifies {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  {S : Frm.Oil K Key Pk Sa Vn U V J} [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key]
  (h : S.Ok) (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ []) (x : Frm.Key.MX Sa (J → V) V Key)
  (f : ∃ v, S.Full x.snd.snd.snd (S.vin v)) (m : In) (τ : Skel.Table (In × Sa) (J → K)) :
  ((Skel.Prog.run (Skel.lazy uY) (((S.alg Pt In).eval x m).bind (S.vf ((S.alg Pt In).pub x) m)) τ).E fun r =>
      Skel.ind r.fst) =
    1
-/
#guard_msgs in #check Frm.Oil.verifies
/-- info: 'Frm.Oil.verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.verifies

-- Let the UOV/MAYO map be well formed, col invert its polar map and salts have total probability 1.
-- For an allowed set without duplicates with an honest member and a complete layer with error δ
-- for linear openings over the standard source, honest approval, session start and three fully delivered rounds give a
-- verifying signature with probability at least Pr[the key has a full-rank vinegar] − δ.
/--
info: Frm.Oil.oil_complete {K Key Pk Sa Vn U V J Pt In A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) (P : Frm.Pol Pt) {Q : List Pt → Prop} {W : List Pt} (ok : P.ok W)
  (q : Q W) (nd : W.Nodup) (hon : ∃ i, i ∈ W ∧ P.cor i = false) (hs : S.salt.mass = 1) {uY : List (J → K)}
  (hY : uY ≠ []) {n g : Nat} (lt : g < n) (m : In) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V)) (Frm.BB (Pk ⊕ List Pt) (Sa × V)) A' C'}
  {ρ :
    Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ Frm.Std.SA Pt)
      (Frm.Ad.VD Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ (Pk ⊕ List Pt) ⊕ Bool) A' C'}
  (c :
    Frm.Live.Complete δ (Frm.Key.linBox K P.cor Q)
      (Frm.Std.stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n) R ρ) :
  have H := List.filter (fun i => !P.cor i) W;
  (S.gen.Pr fun k => decide (∃ v, S.Full k (S.vin v))) ≤
    Frm.Ev.pr (Frm.scheme ((S.mayo col).prog K) P uY R)
        (((ρ.left (In × Sa) (J → K)).right (Pt × Frm.Act Nat In) Unit).absorb
          (Frm.Live.honestRun (Frm.Live.setup H W (some g)) true H none g m 2 (S.check m))) +
      δ
-/
#guard_msgs in #check Frm.Oil.oil_complete
/-- info: 'Frm.Oil.oil_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.oil_complete

-- For a well-formed UOV system, a right inverse col on full systems, salts of total probability 1, a nonempty H-answer list,
-- and a key with some full vinegar, the two values the program opens, salt then signature vector, averaged over the slot's
-- presignature, pass UOV verification with probability 1 for every slot, set W, input m and prior H table.
/--
info: Frm.Oil.opened_verifies {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ [])
  (k : Frm.Key.MX Sa (J → V) V Key) (f : ∃ v, S.Full k.snd.snd.snd (S.vin v)) (a : Nat) (W : List Pt) (m : In)
  (τ : Skel.Table (In × Sa) (J → K)) :
  (((S.mayo col).slot K k).E fun x =>
      (Skel.Prog.run (Skel.lazy uY)
            ((Frm.Std.trace ((S.mayo col).prog K) a [(S.alg Pt In).pub k, Sum.inr W] m (Frm.Std.two k x) 2 []).prog.bind
              fun l =>
              match Frm.Oil.join l with
              | some σ => S.vf ((S.alg Pt In).pub k) m σ
              | none => Skel.Prog.ret false)
            τ).E
        fun r => Skel.ind r.fst) =
    1
-/
#guard_msgs in #check Frm.Oil.opened_verifies
/-- info: 'Frm.Oil.opened_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.opened_verifies

-- Small example over a ring with 0 ≠ 1: UOV with v+1 vinegar variables, one oil variable and m+2 equations, key with arbitrary
-- O, P1 = 0 and P2_j(i,0) = 1 exactly when i = j = 0. No vinegar values give full rank, yet the whipped map on m+2 copies has
-- some that do, provided column 0 of each E_{0b} is the unit vector at index m+1−b.
/--
info: Frm.Oil.whip_full {K Sa : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Frm.Mod K Sa] {v m : Nat} (h01 : 0 ≠ 1)
  (gen : Skel.Dist (Frm.Oil.UKey K (v + 1) 1 (m + 2))) (salt : Skel.Dist Sa) (O : Frm.Oil.Mat K (v + 1) 1)
  (E : Fin (m + 2) → Fin (m + 2) → Frm.Oil.Mat K (m + 2) (m + 2))
  (hE : ∀ (b j : Fin (m + 2)), E 0 b j 0 = if j = b.rev then 1 else 0) :
  have S := Frm.Oil.uov gen salt;
  have k := Frm.Oil.key O fun j x => j = 0;
  (∀ (x : Fin (v + 1) → K), ¬S.Full k (S.vin x)) ∧ ∃ x, (S.whip (m + 2) E).Full k ((S.whip (m + 2) E).vin x)
-/
#guard_msgs in #check Frm.Oil.whip_full
/-- info: 'Frm.Oil.whip_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.whip_full

-- Small example over a finite commutative ring: UOV with v+1 vinegar variables, m oil variables and m equations, with any oil
-- matrix O, P1 = 0 and P2_j(i,a) = 1 exactly when i = 0 and a = j. For this key the all-ones vinegar values give full rank.
/--
info: Frm.Oil.uov_full {K Sa : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Frm.Mod K Sa] {v m : Nat}
  (gen : Skel.Dist (Frm.Oil.UKey K (v + 1) m m)) (salt : Skel.Dist Sa) (O : Frm.Oil.Mat K (v + 1) m) :
  (Frm.Oil.uov gen salt).Full (Frm.Oil.key O fun j a => a = j) ((Frm.Oil.uov gen salt).vin fun x => 1)
-/
#guard_msgs in #check Frm.Oil.uov_full
/-- info: 'Frm.Oil.uov_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_full

-- With uniform keys, 2^64 times the mean of Pr[vinegar not of full rank]ʳ is at most 2^(−206) over a field with 256 elements
-- with 68 vinegar variables, 44 oil variables, 44 equations and r ≥ 34, and at most 2^(−123) over a field with 16 elements
-- with 96 vinegar variables, 64 oil variables, 64 equations and r ≥ 48.
/--
info: Frm.Oil.uov_numbers {K : Type} [Lean.Grind.Field K] [Arith.FinT K] {Sa : Type} [Frm.Mod K Sa] (salt : Skel.Dist Sa)
  (r : Nat) :
  (Arith.card K = 256 →
      34 ≤ r →
        have S := Frm.Oil.uov (Unif.unifT (Frm.Oil.UKey K 68 44 44)) salt;
        (↑(2 ^ 64) * S.gen.E fun k => S.fails k ^ r) ≤ 1 / 2 ^ 206) ∧
    (Arith.card K = 16 →
      48 ≤ r →
        have S := Frm.Oil.uov (Unif.unifT (Frm.Oil.UKey K 96 64 64)) salt;
        (↑(2 ^ 64) * S.gen.E fun k => S.fails k ^ r) ≤ 1 / 2 ^ 123)
-/
#guard_msgs in #check Frm.Oil.uov_numbers
/-- info: 'Frm.Oil.uov_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_numbers

-- Fields with 256 and 16 elements exist, as towers of quadratic extensions of 𝔽₂, and over them the two bounds of uov_numbers
-- hold at r = 34 and r = 48.
/--
info: Frm.Oil.uov_fields {Sa Sa' : Type} [Frm.Mod Frm.Oil.F256 Sa] [Frm.Mod Frm.Oil.F16 Sa'] (salt : Skel.Dist Sa)
  (salt' : Skel.Dist Sa') :
  Arith.card Frm.Oil.F256 = 256 ∧
    Arith.card Frm.Oil.F16 = 16 ∧
      (have S := Frm.Oil.uov (Unif.unifT (Frm.Oil.UKey Frm.Oil.F256 68 44 44)) salt;
        (↑(2 ^ 64) * S.gen.E fun k => S.fails k ^ 34) ≤ 1 / 2 ^ 206) ∧
        have S := Frm.Oil.uov (Unif.unifT (Frm.Oil.UKey Frm.Oil.F16 96 64 64)) salt';
        (↑(2 ^ 64) * S.gen.E fun k => S.fails k ^ 48) ≤ 1 / 2 ^ 123
-/
#guard_msgs in #check Frm.Oil.uov_fields
/-- info: 'Frm.Oil.uov_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_fields

-- Over a finite field K, with v+1 vinegar variables and m+1 oil variables and equations, a draw of vinegar values lacks full
-- rank with probability 1/|K| for the key of uov_full and with probability 1 for P1 = P2 = 0. For any key distribution the mean
-- of Pr[not full rank]ʳ is at most |K|^(−r) plus the probability that the key is not the first one.
/--
info: Frm.Oil.uov_fails {K Sa : Type} [Lean.Grind.Field K] [Arith.FinT K] [Frm.Mod K Sa] {v m : Nat}
  (gen : Skel.Dist (Frm.Oil.UKey K (v + 1) (m + 1) (m + 1))) (salt : Skel.Dist Sa) (O : Frm.Oil.Mat K (v + 1) (m + 1))
  (r : Nat) :
  have S := Frm.Oil.uov gen salt;
  have k := Frm.Oil.key O fun j a => a = j;
  S.fails k = 1 / ↑(Arith.card K) ∧
    S.fails (Frm.Oil.key O fun x x_1 => False) = 1 ∧
      (gen.E fun k => S.fails k ^ r) ≤ (1 / ↑(Arith.card K)) ^ r + gen.Pr fun k' => decide (k' ≠ k)
-/
#guard_msgs in #check Frm.Oil.uov_fails
/-- info: 'Frm.Oil.uov_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_fails

-- If Pr[vinegar not of full rank]ʳ ≤ ε for every key in a set G, with ε ≥ 0, its mean over keys is at most ε plus the
-- probability of a key outside G.
/--
info: Frm.Oil.capped_term {K Key Pk Sa Vn U V J : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] (S : Frm.Oil K Key Pk Sa Vn U V J) (r : Nat)
  (G : Key → Prop) {ε : Rat} (h0 : 0 ≤ ε) (hG : ∀ (k : Key), G k → S.fails k ^ r ≤ ε) :
  (S.gen.E fun k => S.fails k ^ r) ≤ ε + S.gen.Pr fun k => decide ¬G k
-/
#guard_msgs in #check Frm.Oil.capped_term
/-- info: 'Frm.Oil.capped_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.capped_term

-- The probability that the key has no vinegar values of full rank is at most the mean over keys of Pr[vinegar not of full
-- rank]ʳ, for every r.
/--
info: Frm.Oil.none_full {K Key Pk Sa Vn U V J : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] (S : Frm.Oil K Key Pk Sa Vn U V J) [Nonempty Vn]
  (r : Nat) : (S.gen.Pr fun k => decide ¬∃ v, S.Full k (S.vin v)) ≤ S.gen.E fun k => S.fails k ^ r
-/
#guard_msgs in #check Frm.Oil.none_full
/-- info: 'Frm.Oil.none_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.none_full

-- Every oil-and-vinegar system has a choice col of right inverses: for each key k and vinegar v where the linear map A_{k,v}(y)
-- = polar(P_pk)(v, oil_k(y)) is surjective, col k v i is a preimage of the i-th unit vector. Nothing is claimed about computing
-- col.
/--
info: Frm.Oil.inv_exists {K Key Pk Sa Vn U V J : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] (S : Frm.Oil K Key Pk Sa Vn U V J) : ∃ col, S.Inv col
-/
#guard_msgs in #check Frm.Oil.inv_exists
/-- info: 'Frm.Oil.inv_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.inv_exists

-- If the point (m, σ.1) is absent from the lazily sampled H table, the UOV verifier on public key p, message m and signature σ
-- = (salt, σ.2) accepts with probability equal to the chance that a uniform draw from the answer list equals P_p(σ.2).
/--
info: Frm.Oil.vf_fresh {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] (S : Frm.Oil K Key Pk Sa Vn U V J) (p : Pk) (m : In)
  (σ : Sa × V) {uY : List (J → K)} {τ : Skel.Table (In × Sa) (J → K)} (e : Skel.look τ (m, σ.fst) = none) :
  ((Skel.Prog.run (Skel.lazy uY) (S.vf (Sum.inl p) m σ) τ).E fun r => Skel.ind r.fst) =
    (Skel.Dist.unif uY).Pr fun t => decide (S.P p σ.snd = t)
-/
#guard_msgs in #check Frm.Oil.vf_fresh
/-- info: 'Frm.Oil.vf_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.vf_fresh

-- For a correct oil-and-vinegar scheme whose single slot is made reusable in the ideal execution, a fixed key with a full-rank
-- vinegar vector and lossless salts, an adversary approving ℓ distinct messages at an honest member of an allowed set forges on
-- another with probability at least 1 − j/(ℓ+1), where |K × K^J| ≤ 2^j.
/--
info: Frm.Oil.reuse_forged_le {K J : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Arith.FinT (J → K)]
  {Key Pk Sa Vn U V Pt In : Type} [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J]
  [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col)
  {P : Frm.Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W) (hP : P.cor i = false) {m : In} {uY : List (J → K)}
  (hY : uY ≠ []) (k : Key) (hs : S.salt.mass = 1) (f : ∃ v, S.Full k (S.vin v)) (l : List In) (nd : (m :: l).Nodup)
  {j : Nat} (hj : Arith.card (K × (J → K)) ≤ 2 ^ j) :
  1 - ↑j / (↑l.length + 1) ≤ Frm.forge P false S.vf (S.reusable In col P uY k) (Frm.Oil.forger Frm.Oil.solve i W m l)
-/
#guard_msgs in #check Frm.Oil.reuse_forged_le
/-- info: 'Frm.Oil.reuse_forged_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.reuse_forged_le

-- Without one-time slots: in Exec of the UOV program with a reusable slot, key fixed to k, one record and a lossless salt, an
-- adversary opens that slot for inputs m ≠ m′ approved by an honest member of an allowed set. When some vinegar for k has full
-- rank, the two vectors differ by a nonzero oil vector with probability at least Pr[t ≠ t′], t, t′ uniform hash values.
/--
info: Frm.Oil.reuse_oil {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) (hs : S.salt.mass = 1) {P : Frm.Pol Pt} {i : Pt} {W : List Pt}
  (hW : P.ok W) (hi : i ∈ W) (hP : P.cor i = false) {m m' : In} (ne : m ≠ m') (uY : List (J → K)) (k : Key)
  (f : ∃ v, S.Full k (S.vin v)) :
  ((Skel.Dist.unif uY).E fun t => (Skel.Dist.unif uY).Pr fun t' => decide (t ≠ t')) ≤
    ((Frm.Oil.twice i W m m').out (S.reusable In col P uY k).sys).Pr fun o => decide (S.Leaks k o)
-/
#guard_msgs in #check Frm.Oil.reuse_oil
/-- info: 'Frm.Oil.reuse_oil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.reuse_oil

/-! ## Selection (Section 4) -/

-- For single-party LMS with one tree and fixed chain, leaf and node functions, signing and then verifying under the true root
-- accepts with probability 1, for every key, leaf index j < 2^h, randomiser, message and starting table of H, with H lazily
-- sampled uniformly from a nonempty set. This holds for the verifier with the test of the index and for the one without it.
/--
info: Frm.Pre.Lms.correct {h p w : Nat} {V In HX HY : Type} (L : Frm.Pre.Lms h p w V In HX HY) (x : Fin (2 ^ h) → Fin p → V)
  {j : Nat} (hj : j < 2 ^ h) (α : V) (m : In) {uY : List HY} (hY : uY ≠ []) (τ : Skel.Table HX HY) :
  ((Skel.Prog.run (Skel.lazy uY) ((L.sign x j α m).bind (L.verify (L.root x) m)) τ).Pr fun x => x.fst) = 1 ∧
    ((Skel.Prog.run (Skel.lazy uY) ((L.sign x j α m).bind (L.verifyAny (L.root x) m)) τ).Pr fun x => x.fst) = 1
-/
#guard_msgs in #check Frm.Pre.Lms.correct
/-- info: 'Frm.Pre.Lms.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.correct

-- Consider the LMS protocol on one-time slots over the resource for openings on the LMS source, with two parties, one corrupt,
-- and seed and randomizer draws of total probability 1. For one fixed adversary that approves one message on slot j (j < 2^h, j
-- < n) and delivers every opening, the opened values give an accepted signature with probability 1.
/--
info: Frm.Pre.Lms.runs {h p w : Nat} {V In HX HY : Type} (L : Frm.Pre.Lms h p w V In HX HY) {j n : Nat} (hj : j < 2 ^ h)
  (hn : j < n) (m : In) {uY : List HY} (hY : uY ≠ []) (hs : L.seeds.mass = 1) (hr : L.rand.mass = 1) :
  (Skel.Prog.out (L.session j m) (L.real true n uY).sys).Pr id = 1
-/
#guard_msgs in #check Frm.Pre.Lms.runs
/-- info: 'Frm.Pre.Lms.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.runs

-- For each two-bit key k, take a small example program on one-time slots with one honest party, no corruption, a standard
-- source with one record besides the key, and a one-bit H. It opens the zero map, then the key bit at position H(m). Exec(the
-- program, the source) realizes F_alg with presignatures with error 0, by a simulator forwarding the output.
/--
info: Frm.Pre.Twice.once_enough (k : Bool × Bool) :
  Comp.Realizes 0
    (Frm.ideal
      (have __src := Frm.Pre.Twice.many;
      { once := true, G := __src.G, W := __src.W, next := __src.next, o0 := __src.o0 })
      Frm.Pre.Twice.pol (fun x => false) [false, true] ((Frm.Pre.Twice.toy k).src Unit 1))
    (Frm.Pre.simPre
      (have __src := Frm.Pre.Twice.many;
      { once := true, G := __src.G, W := __src.W, next := __src.next, o0 := __src.o0 })
      Frm.Pre.Twice.pol Frm.Pre.mkS 1 Frm.Pre.selSim)
    (Frm.Pre.preRes ((Frm.Pre.Twice.toy k).two Unit) Frm.Pre.Twice.pol [false, true])
-/
#guard_msgs in #check Frm.Pre.Twice.once_enough
/-- info: 'Frm.Pre.Twice.once_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Twice.once_enough

-- Take u digits aᵢ in base w+1, followed by the v base-(w+1) digits of the checksum Σ(w − aᵢ), most significant first, and
-- assume u·w < (w+1)^v. If every digit of the encoding of a is at most the corresponding digit of the encoding of b, then a =
-- b. This concerns the encoding alone, without hash chains or game.
/--
info: Frm.Pre.winternitz_free {u w v : Nat} (hv : u * w < (w + 1) ^ v) {a b : Fin u → Fin (w + 1)}
  (h : ∀ (i : Fin (u + v)), Frm.Pre.winternitz v a i ≤ Frm.Pre.winternitz v b i) : a = b
-/
#guard_msgs in #check Frm.Pre.winternitz_free
/-- info: 'Frm.Pre.winternitz_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.winternitz_free

-- For the four rows of Table 1 in RFC 8554, the Winternitz size condition u·w < (w+1)^v holds: 256·1 < 2⁹, 128·3 < 4⁵,
-- 64·15 < 16³ and 32·255 < 256². These correspond to digits of 1, 2, 4 and 8 bits, with u+v = 265, 133, 67 and 34 digits.
/--
info: Frm.Pre.winternitz_sizes :
  have l :=
    List.map
      (fun P =>
        (Standards.Rfc8554.LMOTS.n * 8 / Standards.Rfc8554.LMOTS.w,
          Standards.Rfc8554.LMOTS.p - Standards.Rfc8554.LMOTS.n * 8 / Standards.Rfc8554.LMOTS.w,
          2 ^ Standards.Rfc8554.LMOTS.w - 1))
      Standards.Rfc8554.LMOTS.Table1;
  l = [(256, 9, 1), (128, 5, 3), (64, 3, 15), (32, 2, 255)] ∧
    ∀ (c : Nat × Nat × Nat), c ∈ l → c.fst * c.snd.snd < (c.snd.snd + 1) ^ c.snd.fst
-/
#guard_msgs in #check Frm.Pre.winternitz_sizes
/-- info: 'Frm.Pre.winternitz_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.winternitz_sizes

-- For all chain, leaf and tree-node hashes, a signature σ on digest y with index below 2^h is the signer's signature for that
-- index, its randomizer and y exactly when it verifies against root(x) and no value that the verifier hashes collides with the
-- signer's value at the same place of a chain, the leaf or the tree. Values are compared in V, so two values that spell one
-- byte string also collide. No adversary or probability is involved.
/--
info: Frm.Pre.Lms.accepts_only {In V HX HY : Type} {h w p : Nat} (L : Frm.Pre.Lms h p w V In HX HY)
  (x : Fin (2 ^ h) → Fin p → V) (σ : Frm.Pre.LSig h p V) (y : HY) :
  σ.j < 2 ^ h ∧ L.top σ y = L.root x ∧ ¬L.Clash x σ y ↔ σ.j < 2 ^ h ∧ σ = L.sig x σ.j σ.α y
-/
#guard_msgs in #check Frm.Pre.Lms.accepts_only
/-- info: 'Frm.Pre.Lms.accepts_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.accepts_only

-- The verifier with the test of the index makes the same call of H as the one without it, and accepts exactly when that one
-- accepts and the index is below 2^h.
/--
info: Frm.Pre.Lms.verify_eq {In V HX HY : Type} {h w p : Nat} (L : Frm.Pre.Lms h p w V In HX HY) (pk : V) (m : In)
  (σ : Frm.Pre.LSig h p V) : L.verify pk m σ = Skel.Prog.map (fun b => decide (σ.j < 2 ^ h) && b) (L.verifyAny pk m σ)
-/
#guard_msgs in #check Frm.Pre.Lms.verify_eq
/-- info: 'Frm.Pre.Lms.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.verify_eq

-- When values are symbolic terms and chain steps, leaves and tree nodes are the term constructors, ignoring index, level and
-- position, no signature collides with the signer's values in the sense of accepts_only.
/--
info: Frm.Pre.Lms.free_terms {In HX HY : Type} {h w p : Nat} (L : Frm.Pre.Lms h p w (Frm.Pre.Lms.Tm p) In HX HY)
  (x : Fin (2 ^ h) → Fin p → Frm.Pre.Lms.Tm p) (σ : Frm.Pre.LSig h p (Frm.Pre.Lms.Tm p)) (y : HY) :
  ¬{ v0 := L.v0, seeds := L.seeds, rand := L.rand, step := fun x x_1 x_2 => Frm.Pre.Lms.Tm.step,
          leaf := fun x => Frm.Pre.Lms.Tm.leaf, node := fun x x_1 => Frm.Pre.Lms.Tm.node, num := L.num, pt := L.pt,
          dig := L.dig }.Clash
      x σ y
-/
#guard_msgs in #check Frm.Pre.Lms.free_terms
/-- info: 'Frm.Pre.Lms.free_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.free_terms

-- In the stateful game of LMS and XMSS, take an adversary that asks to sign m₀ on a leaf j′ ≥ 2^h, then m on a leaf j < 2^h,
-- then m₂ on j again. Averaged over the seeds and a randomizer α, only m is signed on leaf j. The adversary loses if it outputs
-- m; otherwise the verifier, which is arbitrary, decides under the root.
/--
info: Frm.Pin.euf_one {In HX HY : Type} {h p w : Nat} {V : Type} (L : Frm.Pre.Lms h p w V In HX HY)
  (ver : Frm.Pre.Lms.Ver h p V In HX HY) (uY : List HY) {j j' : Nat} (hj : j < 2 ^ h) (hj' : ¬j' < 2 ^ h) (m₀ m m₂ : In)
  (g : V → List (Frm.Pre.Lms.SR h p V HY) → In × Frm.Pre.LSig h p V) :
  (L.euf ver uY fun pk =>
      Skel.Prog.ask (Sum.inr (j', m₀)) fun a =>
        Skel.Prog.ask (Sum.inr (j, m)) fun b =>
          Skel.Prog.ask (Sum.inr (j, m₂)) fun c => Skel.Prog.ret (g pk [a, b, c])) =
    L.seeds.E fun x =>
      Frm.Pin.wins uY
        (Skel.Prog.coin L.rand fun α =>
          (L.sign x j α m).bind fun s =>
            have r := g (L.root x) [Sum.inr none, Sum.inr (some s), Sum.inr none];
            if r.fst = m then Skel.Prog.ret false else ver (L.root x) r.fst r.snd)
-/
#guard_msgs in #check Frm.Pin.euf_one
/-- info: 'Frm.Pin.euf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.euf_one

-- In the stateful game of LMS and XMSS, take an adversary whose first call asks to sign m on a leaf j < 2^h and whose output is
-- a forgery on m, whatever calls it makes in between. For all parameters and verifiers, it wins with probability 0.
/--
info: Frm.Pin.euf_asked {In HX HY : Type} {h p w : Nat} {V : Type} (L : Frm.Pre.Lms h p w V In HX HY)
  (ver : Frm.Pre.Lms.Ver h p V In HX HY) (uY : List HY) {j : Nat} (hj : j < 2 ^ h) (m : In)
  (B : V → Frm.Pre.Lms.SR h p V HY → Skel.Prog (Frm.Pre.Lms.SQ In HX) (Frm.Pre.Lms.SR h p V HY) (Frm.Pre.LSig h p V)) :
  (L.euf ver uY fun pk => Skel.Prog.ask (Sum.inr (j, m)) fun a => Skel.Prog.map (fun x => (m, x)) (B pk a)) = 0
-/
#guard_msgs in #check Frm.Pin.euf_asked
/-- info: 'Frm.Pin.euf_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.euf_asked

-- With reusable slots, the LMS protocol over openings, with two parties and one corrupt, is forgeable, assuming L's point is
-- injective in the message, j < 2^h, j < n and draws of total probability 1. An explicit adversary signs two distinct inputs on
-- slot j and forges on a third, succeeding at least as often as, for uniform digests, each chain's third digit is at least one
-- of the other two.
/--
info: Frm.Pre.Lms.reuse {h p w : Nat} {V In HX HY : Type} (L : Frm.Pre.Lms h p w V In HX HY) {j n : Nat} (hj : j < 2 ^ h)
  (hn : j < n) {m₁ m₂ m : In} (h12 : m₂ ≠ m₁) (h1 : m ≠ m₁) (h2 : m ≠ m₂)
  (hp : ∀ (pk q r : V) (a b : In), L.pt pk q r a = L.pt pk q r b → a = b) (uY : List HY) (hs : L.seeds.mass = 1)
  (hr : L.rand.mass = 1) :
  ((Skel.Dist.unif uY).E fun y₁ =>
      (Skel.Dist.unif uY).E fun y₂ => (Skel.Dist.unif uY).Pr fun y => decide (L.Covers y₁ y₂ y)) ≤
    Frm.forge Frm.Sec.pair false (Frm.Pre.Lms.vf L.verify) (L.real false n uY) (L.twice j m₁ m₂ m)
-/
#guard_msgs in #check Frm.Pre.Lms.reuse
/-- info: 'Frm.Pre.Lms.reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.reuse

-- Without one-time slots, take a small example scheme with a two-bit key whose second opening reveals the key bit indexed by
-- H(m) ∈ {0,1}, using the ideal execution with sessions named by slot and input, one record and one honest party. If one
-- simulator makes it realize the scheme with presignatures with error δ for all four keys, then δ ≥ 1/4.
/--
info: Frm.Pre.Twice.once_needed {δ : Rat}
  (σ :
    Comp.Simu (Frm.EA Unit Bool Nat ⊕ Frm.Std.SA Unit ⊕ Bool)
      (Frm.EC Unit (Frm.Pre.SPb Unit Unit Unit) Bool (Bool → Bool) ⊕
        Frm.Pre.SC (Frm.Pre.SPb Unit Unit Unit) Unit ⊕ Bool)
      (Frm.Pre.QA Unit Bool Bool)
      (Frm.Pre.QC Unit (Frm.Pre.SPb Unit Unit Unit) Unit Bool ((Bool → Bool) × Option (Bool → Bool)) Bool))
  (h :
    ∀ (k : Bool × Bool),
      Comp.Realizes δ
        (Frm.ideal Frm.Pre.Twice.many Frm.Pre.Twice.pol (fun x => false) [false, true]
          ((Frm.Pre.Twice.toy k).src Unit 1))
        σ (Frm.Pre.preRes ((Frm.Pre.Twice.toy k).two Unit) Frm.Pre.Twice.pol [false, true])) :
  1 / 4 ≤ δ
-/
#guard_msgs in #check Frm.Pre.Twice.once_needed
/-- info: 'Frm.Pre.Twice.once_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Twice.once_needed

-- For LMS with two Winternitz chains, one uniform base-(w+1) digit plus its checksum, reusable instead of one-time slots let an
-- adversary forge with probability at least 1/3, for every w. There are two parties, one corrupt, and it signs two messages on
-- one leaf j < min(2^h, n). This assumes hash inputs injective in the message and seed and randomizer draws of total
-- probability 1.
/--
info: Frm.Pre.Lms.reuse_third {In V HX : Type} {h w : Nat} (L : Frm.Pre.Lms h (1 + 1) w V In HX (Fin (w + 1)))
  (e : ∀ (y : Fin (w + 1)), L.dig y = Frm.Pre.winternitz 1 fun x => y) {j n : Nat} (hj : j < 2 ^ h) (hn : j < n)
  {m₁ m₂ m : In} (h12 : m₂ ≠ m₁) (h1 : m ≠ m₁) (h2 : m ≠ m₂)
  (hp : ∀ (pk q r : V) (a b : In), L.pt pk q r a = L.pt pk q r b → a = b) (hs : L.seeds.mass = 1)
  (hr : L.rand.mass = 1) :
  1 / 3 ≤
    Frm.forge Frm.Sec.pair false (Frm.Pre.Lms.vf L.verify) (L.real false n (List.finRange (w + 1))) (L.twice j m₁ m₂ m)
-/
#guard_msgs in #check Frm.Pre.Lms.reuse_third
/-- info: 'Frm.Pre.Lms.reuse_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.reuse_third

-- The search tries consecutive counters, stops at the first admissible answer and gives up after the stated number of tries.
/--
info: Frm.Test.search_values :
  have S :=
    { v0 := 0, gen := Skel.Dist.zero, pub := fun x => (), pre := fun x => Skel.Dist.zero, first := fun x => true,
      pt := fun x x_1 x_2 m c => m + c, adm := fun y => if y % 2 = 0 then some (y / 2) else none,
      rev := fun x x_1 => true, bound := 0 };
  have τ := [(10, 1), (11, 3), (12, 8), (13, 4), (14, 5)];
  List.map (fun x => Frm.det τ (S.search () () (fun x => 0) 10 x.fst x.snd))
      [(2, 0), (3, 0), (9, 0), (1, 2), (1, 3), (1, 4), (0, 2)] =
    [some none, some (some 4), some (some 4), some (some 4), some (some 2), some none, some none]
-/
#guard_msgs in #check Frm.Test.search_values
/-- info: 'Frm.Test.search_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.search_values

/-! ## Public presignatures and re-randomized commitments (Section 4) -/

-- If the adversary makes at most q calls of H, counted on both interfaces, then for every public key y the key-only reduction
-- toKo, which simulates the seeded ideal execution from y alone, makes at most q random-oracle calls. Its coins, running time
-- and the adversary's other calls are not bounded.
/--
info: Frm.Sig.toKo_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (uY : List HY) (n : Nat)
  {T : Skel.Prog (Frm.Sig.Qy Pt In HX) (Frm.Sig.An Pt X Y In HY) (Pt × In × Y × X)} {q : Nat}
  (h : Skel.Prog.Budget Frm.Sig.cH T q) (y : Y) : Skel.Prog.Budget (fun x => 1) (Frm.Sig.toKo S P uY n T y) q
-/
#guard_msgs in #check Frm.Sig.toKo_budget
/-- info: 'Frm.Sig.toKo_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.toKo_budget

-- For nonempty sampling lists and any state with key x and approvals l, a call sign(m, d) of the offset signer returns a pair
-- (R, z), with the updated table holding h at (φx, R + d, m) and φz = R + chal(h)·φx, with probability 1 if m is accepted from
-- l, and with probability 0 otherwise.
/--
info: Frm.Sig.offs_signs {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (P : Frm.Pol Pt) (x : X)
  (τ : Skel.Table HX HY) (l : List (Frm.Appr Pt In)) (g : List Pt) (m : In) (d : Y) :
  (((Frm.Con.offs S P uY).adv (x, τ, l, g) (Frm.Con.OA.sign m d)).Pr fun o =>
      decide
        (∃ R z h,
          o.fst = Frm.Con.OC.sig R z ∧
            Skel.look o.snd.snd.fst (S.enc (S.φ x) (R + d) m) = some h ∧ S.φ z = R + Frm.Mod.smul (S.chal h) (S.φ x))) =
    if P.Signed true l m then 1 else 0
-/
#guard_msgs in #check Frm.Sig.offs_signs
/-- info: 'Frm.Sig.offs_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.offs_signs

-- Take Schnorr signatures over a field K with generator g ≠ 0, nonces uniform over a list holding each element of K once, and
-- an encoding injective in (commitment, message). Then the premises on re-randomized commitments hold with p = 1/|K|: nonces
-- are shift-invariant, each commitment is hit with probability at most 1/|K|, and the encoding is injective.
/--
info: Frm.Sig.schnorr_fit {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (gen : Skel.Dist K) {u : List K}
  (hu : Frm.Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0) {enc : G → G → In → HX}
  (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m') :
  (Frm.Sig.schnorr gen u chal g enc).Fit (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Sig.schnorr_fit
/-- info: 'Frm.Sig.schnorr_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.schnorr_fit

-- Let a scheme meet the premises on re-randomized commitments, and fix any verifier. Any adversary in the game with
-- presignatures showing R = φ(k) wins at most as often as its wrapper in the seed-first game, which shows φ(k) and a seed γ and
-- hashes φ(k)+φ(γ); the wrapper forwards calls and maps answers to φ(k)+φ(γ).
/--
info: Frm.Sig.seed_first {K X Y In HX HY Pt Sg : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {p : Rat} (F : S.Fit p) (vf : Frm.Sig.Pub Pt Y → In → Sg → Skel.Prog HX HY Bool)
  (uY : List HY) (B : Frm.Sig.Pub Pt Y → Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA Y X HY) (In × Sg)) :
  Frm.Pre.preEuf S.shown vf uY B ≤
    Frm.Pre.preEuf S.seedFirst vf uY fun y => Skel.Prog.map Prod.fst (Skel.Prog.via (Frm.Sig.shifted S) (B y) ())
-/
#guard_msgs in #check Frm.Sig.seed_first
/-- info: 'Frm.Sig.seed_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.seed_first

-- Drop the condition that H's input binds the message: the encoding agrees on m and some m′ ≠ m. In the ideal execution of the
-- seeded two-round Schnorr program on two records, with nonempty uX and uY, suppose every allowed set has an honest member and
-- some allowed set's only honest member is i. Then an adversary forges on unaccepted m′ with probability equal to the key
-- distribution's total mass.
/--
info: Frm.Sig.name_needed {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : P.ok W)
  (hiW : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (hP : ∀ (V : List Pt), P.ok V → ∃ l, l ∈ V ∧ P.cor l = false)
  {m m' : In} (hm : m ≠ m') (he : ∀ (y r : Y), S.enc y r m' = S.enc y r m) (hX : S.uX ≠ []) {uY : List HY}
  (hY : uY ≠ []) :
  Frm.forge P true S.vf (Frm.Sig.idl S (Frm.Sig.seeded S) P uY Frm.Sig.even 2) (Frm.Sig.moved S i m m') = S.gen.mass
-/
#guard_msgs in #check Frm.Sig.name_needed
/-- info: 'Frm.Sig.name_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.name_needed

-- In the game with presignatures for one-nonce Schnorr with public R, without approval check or cap on records, the ROS
-- adversary on distinct slots l wins with probability at least 1 − |l|κ. Here κ bounds each challenge value's probability, the
-- encoding is injective, m′ differs from both messages, and every e is a subset sum of weights over l.
/--
info: Frm.Sig.shown_ros {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {uY : List HY} {κ : Rat}
  (hκ : ∀ (c : K), ((Skel.Dist.unif uY).Pr fun y => decide (S.chal y = c)) ≤ κ) (hg : S.gen.mass = 1) (hX : S.uX ≠ [])
  (hY : uY ≠ []) (he : ∀ (y r r' : Y) (m m' : In), S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') {m : Bool → In}
  {m' : In} (hm : m false ≠ m true) (hm' : ∀ (b : Bool), m' ≠ m b) {l : List Nat} (hn : l.Nodup) {w : Nat → K}
  {dig : K → Nat → Bool} (hd : ∀ (e : K), (Frm.Lss.ksum l fun a => if dig e a = true then w a else 0) = e) :
  1 - ↑l.length * κ ≤ Frm.Pre.preEuf S.shown S.vf uY (Frm.Sig.ros S m m' l w dig)
-/
#guard_msgs in #check Frm.Sig.shown_ros
/-- info: 'Frm.Sig.shown_ros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.shown_ros

-- For Schnorr with a random oracle on (pk, R, m), over a ℤ_p-module with generator g ≠ 0, p prime and p ≤ 2ⁿ, an explicit ROS
-- adversary opening n slots and signing two distinct messages forges on a third with probability at least 1 − n/p in the game
-- with presignatures. The same bound holds when the public part adds a seed γ and the nonce is k+γ.
/--
info: Frm.Sig.shown_schnorr {In Pt : Type} {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y : Type}
  [Frm.Mod (Arith.Zp p) Y] {g : Y} (hg : g ≠ 0) {m : Bool → In} {m' : In} (hm : m false ≠ m true)
  (hm' : ∀ (b : Bool), m' ≠ m b) :
  have u := Arith.univ (Arith.Zp p);
  have S := Frm.Sig.schnorr (Skel.Dist.unif u) u id g fun y r m => (y, r, m);
  have B :=
    Frm.Sig.ros S m m' (List.range n) (fun x => 2 ^ x) fun e a =>
      (↑(have this := e;
            this)).testBit
        a;
  1 - ↑n * (1 / ↑(Arith.card (Arith.Zp p))) ≤ Frm.Pre.preEuf S.shown S.vf u B ∧
    1 - ↑n * (1 / ↑(Arith.card (Arith.Zp p))) ≤
      Frm.Pre.preEuf S.seedFirst S.vf u fun y => Skel.Prog.map Prod.fst (Skel.Prog.via (Frm.Sig.shifted S) (B y) ())
-/
#guard_msgs in #check Frm.Sig.shown_schnorr
/-- info: 'Frm.Sig.shown_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.shown_schnorr

/-! ## Signers and published vectors (Section 4) -/

-- Given as numbers the key x and nonce k of RFC 6979, A.2.5 (P-256, SHA-256, "sample"), x G is the published key Q. The
-- ECDSA signer over ℤ_n, with generator 1 and conv(k) the abscissa of k G, outputs the published (r, s), and verification
-- accepts both in this scalar model and by SEC 1 under Q.
/--
info: Frm.Vec.rfc6979_sample :
  Frm.Vec.Signs256 Frm.Vec.x6979 Frm.Vec.q6979
    75486370184466523516702714224272210659255809472406410223340475427961162083680 { len := 6, val := 126862285106277 }
    108478302882382504386260635397250479524259298414270181541635698882548524332822
    112080140797967428609887221250561337109878063180226093183577605221974133099944
-/
#guard_msgs in #check Frm.Vec.rfc6979_sample
/-- info: 'Frm.Vec.rfc6979_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc6979_sample

-- Given as numbers the clamped scalar a, nonce r and challenge c of RFC 8032, 7.1, test 1, the encoding of a B is the published
-- key. The Schnorr signer over ℤ_L with generator 1, its output encoded through B, gives the published signature, and S B = r B
-- + c (a B) holds on edwards25519.
/--
info: Frm.Vec.rfc8032_test1 :
  have a := 36144925721603087658594284515452164870581325872720374094707712194495455132720;
  have r :=
    2367685864793918820760658281706469898440682783741725977504635972868015130552574255946297729751531955922668158411754362626067829855208980039009695126303158;
  have c :=
    8330418374318453877305593039963243118404516881534716497174855478949682536611872763612979590919748364595573691387620693640258212958029701128430630950301991;
  Frm.Vec.edEnc (Standards.Rfc8032.Ed25519.mul a Standards.Rfc8032.Ed25519.B) =
      97407327787400415639667502615603022372991571135152837278227918677548317757722 ∧
    (Skel.Dist.map Frm.Vec.edSig
            (((Frm.Vec.plain [Frm.Vec.res Standards.Rfc8032.Ed25519.L r]).alg.eval
                  (Frm.Vec.res Standards.Rfc8032.Ed25519.L a) ()).out
              (Frm.Vec.const Unit (Frm.Vec.res Standards.Rfc8032.Ed25519.L c)))).Eqv
        (Skel.Dist.pure
          12011351208462539959025077763027208582627360327139873910766715388842138788463233341517762666886141900197996927467129252570073423797297108039314308817621003) ∧
      Standards.Rfc8032.Ed25519.mul
          (Frm.Vec.swap 32 43295718283745612600411948754815002591238683932154869542913030174413652889611)
          Standards.Rfc8032.Ed25519.B =
        Standards.Rfc7748.edwards25519.add
          (Standards.Rfc8032.Ed25519.mul (r % Standards.Rfc8032.Ed25519.L) Standards.Rfc8032.Ed25519.B)
          (Standards.Rfc8032.Ed25519.mul (c % Standards.Rfc8032.Ed25519.L)
            (Standards.Rfc8032.Ed25519.mul a Standards.Rfc8032.Ed25519.B))
-/
#guard_msgs in #check Frm.Vec.rfc8032_test1
/-- info: 'Frm.Vec.rfc8032_test1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8032_test1

-- Given as numbers secret key 3, nonce k and challenge c of BIP 340 vector 0, 3 G has the published abscissa and even ordinate,
-- and k G has odd ordinate. The signer over ℤ_n with generator 1, negating the nonce, gives the published signature, and s G −
-- c (3 G) has even ordinate and abscissa r on secp256k1.
/--
info: Frm.Vec.bip340_vector0 :
  have k := 13197915491876976259551408334663313131887465579707439106007590226688883891305;
  have c := 48720319366320448218248931228309816100339060958010591740548832691369990260430;
  (Frm.Vec.ptK 3).fst = 112711660439710606056748659173929673102114977341539408544630613555209775888121 ∧
    Frm.Vec.signK 3 = 1 ∧
      Frm.Vec.signK (Frm.Vec.res Standards.Sp800186.secp256k1.n k) = -1 ∧
        (Skel.Dist.map Frm.Vec.bipSig
                (((Frm.Sig.bipAlg (Frm.Vec.plain [Frm.Vec.res Standards.Sp800186.secp256k1.n k]) Frm.Vec.signK).eval 3
                      ()).out
                  (Frm.Vec.const Unit (Frm.Vec.res Standards.Sp800186.secp256k1.n c)))).Eqv
            (Skel.Dist.pure
              12204737083928548134994368089770955356804641330645555229289691779345660252778075612256462017312822121506280352882891691885620069379309174415405727091078848) ∧
          Option.map (fun R => (R.fst, R.snd % 2))
              (Standards.Sp800186.secp256k1.add
                  (Standards.Sp800186.secp256k1.mul
                    17170953369768172971624400341578227316292153015249431733033744705902925395648
                    (some Standards.Sp800186.secp256k1.G))
                  (Standards.Sp800186.secp256k1.mul (Standards.Sp800186.secp256k1.n - c)
                    (some (Frm.Vec.point Standards.Sp800186.secp256k1.p (Frm.Vec.ptK 3))))).val =
            some (105402166627418795092072804961744245450567089294823101265006251985280030114325, 0)
-/
#guard_msgs in #check Frm.Vec.bip340_vector0
/-- info: 'Frm.Vec.bip340_vector0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.bip340_vector0

-- On the 241 tests with 64-byte signatures in Wycheproof's file for P-256 and SHA-256, the 173 valid signatures are accepted and
-- the 68 others refused. Of these, 44 have r or s not below n and are refused before the ECDSA verifier runs. The group is ℤ_n × ℤ_n,
-- with (a, b) for a G + b Q and the abscissa 0 at infinity, and the oracle is SHA-256.
/--
info: Frm.Vec.wycheproof_ecdsa :
  (∀ (g : (Nat × Nat) × List (Nat × Bool × Frm.Vec.Bytes × Nat)),
      g ∈ Frm.Vec.wycheproof →
        ∀ (t : Nat × Bool × Frm.Vec.Bytes × Nat),
          t ∈ g.snd → Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.ecdsaBytes g.fst t.snd.snd.fst t.snd.snd.snd) t.snd.fst) ∧
    List.countP (fun x => x.snd.fst) (List.flatMap (fun x => x.snd) Frm.Vec.wycheproof) = 173 ∧
      List.countP (fun x => !x.snd.fst) (List.flatMap (fun x => x.snd) Frm.Vec.wycheproof) = 68 ∧
        List.countP
            (fun t =>
              decide
                ¬(t.snd.snd.snd / 2 ^ 256 < Standards.Sp800186.P256.n ∧
                    t.snd.snd.snd % 2 ^ 256 < Standards.Sp800186.P256.n))
            (List.flatMap (fun x => x.snd) Frm.Vec.wycheproof) =
          44
-/
#guard_msgs in #check Frm.Vec.wycheproof_ecdsa
/-- info: 'Frm.Vec.wycheproof_ecdsa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.wycheproof_ecdsa

-- In five of these tests the verifier's point is at infinity, which gives the key x = −h / r. Over ℤ_n with that key, the ECDSA
-- verifier refuses them for every conversion of points to scalars.
/--
info: Frm.Vec.wycheproof_infinity :
  (∀ (g : (Nat × Nat) × List (Nat × Bool × Frm.Vec.Bytes × Nat)),
      g ∈ Frm.Vec.wycheproof →
        ∀ (t : Nat × Bool × Frm.Vec.Bytes × Nat),
          t ∈ g.snd →
            t.fst ∈ [169, 205, 208, 222, 223] →
              (Standards.Sp800186.P256.mul (↑(Frm.Vec.keyAt t.snd.snd.fst t.snd.snd.snd))
                      (some Standards.Sp800186.P256.G)).val =
                  some g.fst ∧
                ∀ (conv : Arith.Zp Standards.Sp800186.P256.n → Arith.Zp Standards.Sp800186.P256.n),
                  Frm.Vec.Gives Frm.Vec.sha256
                    (Frm.Inv.ecdsaVf 1 conv id (Frm.Vec.res Standards.Sp800186.P256.n)
                      (Frm.Inv.Pub.key (Frm.Vec.keyAt t.snd.snd.fst t.snd.snd.snd)) t.snd.snd.fst
                      (Frm.Vec.res Standards.Sp800186.P256.n (t.snd.snd.snd / 2 ^ 256),
                        Frm.Vec.res Standards.Sp800186.P256.n (t.snd.snd.snd % 2 ^ 256)))
                    false) ∧
    List.countP (fun x => decide (x.fst ∈ [169, 205, 208, 222, 223]))
        (List.flatMap (fun x => x.snd) Frm.Vec.wycheproof) =
      5
-/
#guard_msgs in #check Frm.Vec.wycheproof_infinity
/-- info: 'Frm.Vec.wycheproof_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.wycheproof_infinity

-- On BIP 340's vectors 0 to 3, 6 to 13 and 15 to 18, with the oracle SHA-256 on the tagged input: s is below n and some point with
-- the abscissa r passes the verifier over ℤ_n, exactly for the valid signatures. The point at infinity counts as not even, which
-- refuses vector 9. Vector 4 has no secret key, and the keys of 5 and 14 are no points.
/--
info: Frm.Vec.bip340_verify (v : Nat × Bool × Nat × Nat × Frm.Vec.Bytes × Nat) :
  v ∈ Frm.Vec.bipVectors →
    have x :=
      Frm.Vec.signK (Frm.Vec.res Standards.Sp800186.secp256k1.n v.snd.snd.fst) *
        Frm.Vec.res Standards.Sp800186.secp256k1.n v.snd.snd.fst;
    (Frm.Vec.ptK x).fst = v.snd.snd.snd.fst ∧
      Frm.Vec.signK x = 1 ∧ (Frm.Vec.BipAccepts x v.snd.snd.snd.snd.fst v.snd.snd.snd.snd.snd ↔ v.snd.fst = true)
-/
#guard_msgs in #check Frm.Vec.bip340_verify
/-- info: 'Frm.Vec.bip340_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.bip340_verify

-- On the three examples of ECVRF-EDWARDS25519-SHA512-ELL2 in RFC 9381, with SHA-512 for the challenge and the hash of key and
-- message given as a point Q, the prover gives the published proof and the verifier accepts it. The verifier refuses the proof in
-- draft 10 of the RFC, whose challenge left out the key.
/--
info: Frm.Vec.rfc9381_ell2 (v : Nat × Nat × (Nat × Nat) × Nat × Nat) :
  v ∈ Frm.Vec.vrfVectors →
    have x := Frm.Vec.edKey v.fst;
    have Q := v.snd.snd.fst;
    have V := Frm.Vec.ecvrf Q (Frm.Vec.edNonce v.fst Q);
    (Frm.Vec.edAt Q (x, 0)).val = v.snd.fst ∧
      Frm.Vec.vrfBytes Q (Frm.Vec.vrfProof x v.snd.snd.snd.fst) = v.snd.snd.snd.fst ∧
        Frm.Vec.vrfBytes Q (Frm.Vec.vrfProof x v.snd.snd.snd.snd) = v.snd.snd.snd.snd ∧
          Frm.Vec.Gives Frm.Vec.sha512 (V.alg.eval x ()) (Frm.Vec.vrfProof x v.snd.snd.snd.fst) ∧
            Frm.Vec.Gives Frm.Vec.sha512 (V.vf (Frm.Sig.Pub.key (x, 0)) () (Frm.Vec.vrfProof x v.snd.snd.snd.fst))
                true ∧
              Frm.Vec.Gives Frm.Vec.sha512 (V.vf (Frm.Sig.Pub.key (x, 0)) () (Frm.Vec.vrfProof x v.snd.snd.snd.snd))
                false
-/
#guard_msgs in #check Frm.Vec.rfc9381_ell2
/-- info: 'Frm.Vec.rfc9381_ell2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc9381_ell2

-- On the four ACVP tests for LMS_SHA256_M32_H5 with LMOTS_SHA256_N32_W2, with SHA-256 in chains, leaf, tree and oracle, the
-- verifier accepts the valid signature and refuses the modified message and the modified signature. The modified header is refused
-- for its type before the verifier runs.
/--
info: Frm.Vec.acvp_lms :
  Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.lmsBytes Frm.Vec.lmsKey Frm.Vec.lmsValid.fst Frm.Vec.lmsValid.snd) true ∧
    Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.lmsBytes Frm.Vec.lmsKey Frm.Vec.lmsMessage.fst Frm.Vec.lmsMessage.snd) false ∧
      Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.lmsBytes Frm.Vec.lmsKey Frm.Vec.lmsSignature.fst Frm.Vec.lmsSignature.snd)
          false ∧
        Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.lmsBytes Frm.Vec.lmsKey Frm.Vec.lmsHeader.fst Frm.Vec.lmsHeader.snd) false
-/
#guard_msgs in #check Frm.Vec.acvp_lms
/-- info: 'Frm.Vec.acvp_lms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.acvp_lms

-- For every key, message and signature with the lengths and type codes of these parameter sets, and a message of fewer than
-- 2^61 − 54 bytes, this verifier answers as Algorithm 6 of RFC 8554 in note 000014.
/--
info: Frm.Vec.rfc8554_verify (pk m σ : Frm.Vec.Bytes) (hk : pk.len = 56 ∧ pk.get 0 4 = 5 ∧ pk.get 4 4 = 2)
  (hσ : σ.len = 4460 ∧ σ.get 4 4 = 2 ∧ σ.get 4296 4 = 5) (hm : List.length m.list < Standards.Rfc8554.limit) :
  Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.lmsBytes pk m σ)
    (Standards.Rfc8554.LMS.verify Standards.Rfc8554.LMOTS.Table1 Standards.Rfc8554.LMS.Table2 pk.list σ.list m.list hm)
-/
#guard_msgs in #check Frm.Vec.rfc8554_verify
/-- info: 'Frm.Vec.rfc8554_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8554_verify

-- The key and the signatures of three ACVP tests have these lengths and type codes, and their messages are short enough.
/--
info: Frm.Vec.rfc8554_premises :
  (Frm.Vec.lmsKey.len = 56 ∧ Frm.Vec.lmsKey.get 0 4 = 5 ∧ Frm.Vec.lmsKey.get 4 4 = 2) ∧
    ∀ (v : Frm.Vec.Bytes × Frm.Vec.Bytes),
      v ∈ [Frm.Vec.lmsValid, Frm.Vec.lmsMessage, Frm.Vec.lmsSignature] →
        (v.snd.len = 4460 ∧ v.snd.get 4 4 = 2 ∧ v.snd.get 4296 4 = 5) ∧ List.length v.fst.list < Standards.Rfc8554.limit
-/
#guard_msgs in #check Frm.Vec.rfc8554_premises
/-- info: 'Frm.Vec.rfc8554_premises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8554_premises

-- For each LM-OTS parameter set and each digest, the size condition holds, and the digit that RFC 8554 reads for chain i from the
-- digest and its checksum is digit i of the Winternitz encoding of the digest's digits.
/--
info: Frm.Vec.rfc8554_digits [P : Standards.Rfc8554.LMOTS.ParameterSet]
  (S : Vector Standards.Byte Standards.Rfc8554.LMOTS.n) :
  ∃ e,
    Standards.Rfc8554.LMOTS.n * 8 / Standards.Rfc8554.LMOTS.w * (2 ^ Standards.Rfc8554.LMOTS.w - 1) <
        (2 ^ Standards.Rfc8554.LMOTS.w - 1 + 1) ^
          Standards.Rfc8554.LMOTS.B.v Standards.Rfc8554.LMOTS.n Standards.Rfc8554.LMOTS.w ∧
      ∀ (i : Fin Standards.Rfc8554.LMOTS.p),
        ↑(Standards.Rfc8554.coef (S ++ Standards.Rfc8554.u16str ↑(Standards.Rfc8554.LMOTS.Cksm S).toFin ⋯).toList (↑i)
              Standards.Rfc8554.LMOTS.w ⋯) =
          ↑(Frm.Pre.winternitz (Standards.Rfc8554.LMOTS.B.v Standards.Rfc8554.LMOTS.n Standards.Rfc8554.LMOTS.w)
              (Frm.Vec.lmsDigits S) (Fin.cast e i))
-/
#guard_msgs in #check Frm.Vec.rfc8554_digits
/-- info: 'Frm.Vec.rfc8554_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8554_digits

-- The same for each parameter set of WOTS+ in RFC 8391 and each message of n bytes.
/--
info: Frm.Vec.rfc8391_digits [P : Standards.Rfc8391.WOTS] (M : Standards.Rfc8391.𝔹 Standards.Rfc8391.n) :
  Standards.Rfc8391.len_1 Standards.Rfc8391.n Standards.Rfc8391.w * (Standards.Rfc8391.w - 1) <
      (Standards.Rfc8391.w - 1 + 1) ^ Standards.Rfc8391.len_2 Standards.Rfc8391.n Standards.Rfc8391.w ∧
    ∀ (i : Fin Standards.Rfc8391.len),
      ↑(Standards.Rfc8391.baseWithChecksum M)[i] =
        ↑(Frm.Pre.winternitz (Standards.Rfc8391.len_2 Standards.Rfc8391.n Standards.Rfc8391.w) (Frm.Vec.wotsDigits M) i)
-/
#guard_msgs in #check Frm.Vec.rfc8391_digits
/-- info: 'Frm.Vec.rfc8391_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8391_digits

-- In the LMS instance of the vectors, going up the chains from the signature on a 256-bit digest y₁ reaches the 256-bit digest y
-- exactly when y = y₁.
/--
info: Frm.Vec.lms_cover (I : Frm.Vec.Bytes) {y₁ y : Nat} (h₁ : y₁ < 2 ^ 256) (h : y < 2 ^ 256) :
  (Frm.Vec.lms I).Covers y₁ y₁ y ↔ y₁ = y
-/
#guard_msgs in #check Frm.Vec.lms_cover
/-- info: 'Frm.Vec.lms_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.lms_cover

-- LMS with the parameters of lms, with each value of 32 bytes written as two elements of a prime field: its verifier equals
-- that of lms on every root of 32 bytes, message and signature, and every value of 32 bytes is read back as written.
/--
info: Frm.Vec.lmsFin_verify (I : Frm.Vec.Bytes) {pk : Nat} (hk : pk < 256 ^ 32) (m : Frm.Vec.Msg)
  (σ : Frm.Pre.LSig 5 133 (Frm.Vec.Half × Frm.Vec.Half)) :
  (Frm.Vec.lmsFin I).verify (Frm.Vec.enc pk) m σ = (Frm.Vec.lms I).verify pk m.val (Frm.Pre.Lms.read Frm.Vec.dec σ) ∧
    ∀ (y : Nat), y < 256 ^ 32 → Frm.Vec.dec (Frm.Vec.enc y) = y
-/
#guard_msgs in #check Frm.Vec.lmsFin_verify
/-- info: 'Frm.Vec.lmsFin_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.lmsFin_verify

-- On the bytes of a key and a signature with the types of these parameters, it is the verifier of rfc8554_verify.
/--
info: Frm.Vec.lmsFin_bytes (pk σ : Frm.Vec.Bytes) (m : Frm.Vec.Msg)
  (t : pk.get 0 4 = 5 ∧ pk.get 4 4 = 2 ∧ σ.get 4 4 = 2 ∧ σ.get 4296 4 = 5) :
  (Frm.Vec.lmsFin { len := 16, val := pk.get 8 16 }).verify (Frm.Vec.enc (pk.get 24 32)) m
      { j := σ.get 0 4, α := Frm.Vec.enc (σ.get 8 32), ys := fun i => Frm.Vec.enc (σ.get (40 + 32 * ↑i) 32),
        path := fun l => Frm.Vec.enc (σ.get (4300 + 32 * ↑l) 32) } =
    Frm.Vec.lmsBytes pk m.val σ
-/
#guard_msgs in #check Frm.Vec.lmsFin_bytes
/-- info: 'Frm.Vec.lmsFin_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.lmsFin_bytes

-- In this instance different messages give different inputs of H, for every key, index and randomizer.
/--
info: Frm.Vec.lmsFin_pt (I : Frm.Vec.Bytes) (pk q r : Frm.Vec.Half × Frm.Vec.Half) (a b : Frm.Vec.Msg)
  (e : (Frm.Vec.lmsFin I).pt pk q r a = (Frm.Vec.lmsFin I).pt pk q r b) : a = b
-/
#guard_msgs in #check Frm.Vec.lmsFin_pt
/-- info: 'Frm.Vec.lmsFin_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.lmsFin_pt

-- For this instance, with uniform chain starts and randomizers, a list of all tables and a setting exist in every configuration
-- of Lms.dealt with fewer parties than the field has elements, so its bound holds, with MAC error |K|^-λ for each delivery.
/--
info: Frm.Vec.lmsFin_dealt (I : Frm.Vec.Bytes) {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) (hN : a.N < Standards.Sp800186.P256.n)
  (W : Frm.Arr.World a) (n : Nat) {uY : List Nat} (hY : uY ≠ []) :
  have L := Frm.Vec.lmsFin I;
  L.seeds.mass = 1 ∧
    L.rand.mass = 1 ∧
      ∃ u E,
        Frm.Arr.Lists u ∧
          E.Total ∧
            (∀ (l : Nat), Frm.Mac.Indep (E.keys l) l) ∧
              (∀ (l : Nat), E.eps l = (↑Standards.Sp800186.P256.n)⁻¹ ^ l) ∧
                ∀
                  (T :
                    Skel.Prog
                      (Frm.SH (Fin a.N) Frm.Vec.Msg Frm.Vec.Bytes ⊕
                        (Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n)
                            (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n) (L.sel.prg (Fin a.N)) uY u
                            (fun e => ⋯.elim) fun e => ⋯.elim).A')
                      (Frm.SB (Frm.Pre.SPb (Fin a.N) (Frm.Vec.Half × Frm.Vec.Half) (Frm.Vec.Half × Frm.Vec.Half)) Nat ⊕
                        (Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n)
                            (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n) (L.sel.prg (Fin a.N)) uY u
                            (fun e => ⋯.elim) fun e => ⋯.elim).C')
                      (Fin a.N × Frm.Vec.Msg × Frm.Pre.LSig 5 133 (Frm.Vec.Half × Frm.Vec.Half))),
                  let s :=
                    Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n) (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n)
                      (L.sel.prg (Fin a.N)) uY u (fun e => ⋯.elim) fun e => ⋯.elim;
                  Frm.forge (Frm.Arr.target a W) true (Frm.Pre.Lms.vf L.verify) s.R T ≤
                    L.euf L.verify uY
                        (L.toEuf
                          (Frm.Pre.toPre
                            ((s.σ.comp
                                  (Frm.Pre.simPre (L.sel.prg (Fin a.N)) (Frm.Arr.target a W) Frm.Pre.mkS n
                                    Frm.Pre.selSim)).absorb
                              T))) +
                      (Frm.Arr.err a E 0 + 0)
-/
#guard_msgs in #check Frm.Vec.lmsFin_dealt
/-- info: 'Frm.Vec.lmsFin_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.lmsFin_dealt

-- For each key x and nonce k from 1 to n − 1 and each hash value, the ECDSA signer over ℤ_n with generator 1 and the abscissa of
-- k G on P-256 as r gives the pair (r, s) of RFC 6979, 2.4.
/--
info: Frm.Vec.rfc6979_pair (x k : Standards.Rfc6979.Range Standards.Sp800186.P256.n) (h1 : Standards.Bits) :
  (((Frm.Inv.ecdsa [Frm.Vec.res Standards.Sp800186.P256.n k.val] 1 Frm.Vec.abs256 id id).alg.eval
            (Frm.Vec.res Standards.Sp800186.P256.n x.val) ()).out
        (Frm.Vec.const Unit
          (Frm.Vec.res Standards.Sp800186.P256.n (Standards.Rfc6979.bits2int Standards.Sp800186.P256.n h1)))).Eqv
    (Skel.Dist.pure
      (Standards.Rfc6979.pair
        (Standards.Rfc6979.ECDSA.prime Standards.Sp800186.P256.weierstrass Standards.Sp800186.P256.n
            Standards.Sp800186.P256.G).r
        x h1 k))
-/
#guard_msgs in #check Frm.Vec.rfc6979_pair
/-- info: 'Frm.Vec.rfc6979_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc6979_pair

-- In the same setting, the signer that draws again on r = 0 or s = 0 keeps exactly the nonces that RFC 6979,
-- with erratum 3812, calls suitable.
/--
info: Frm.Vec.rfc6979_suitable (x k : Standards.Rfc6979.Range Standards.Sp800186.P256.n) (h1 : Standards.Bits) :
  Frm.Vec.res Standards.Sp800186.P256.n k.val ∈
      Frm.Inv.good (Arith.univ (Arith.Zp Standards.Sp800186.P256.n)) 1 Frm.Vec.abs256
        (Frm.Vec.res Standards.Sp800186.P256.n x.val)
        (Frm.Vec.res Standards.Sp800186.P256.n (Standards.Rfc6979.bits2int Standards.Sp800186.P256.n h1)) ↔
    Standards.Rfc6979.suitable
        (Standards.Rfc6979.ECDSA.prime Standards.Sp800186.P256.weierstrass Standards.Sp800186.P256.n
            Standards.Sp800186.P256.G).r
        x h1 k =
      true
-/
#guard_msgs in #check Frm.Vec.rfc6979_suitable
/-- info: 'Frm.Vec.rfc6979_suitable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc6979_suitable

-- For each pair of coordinates Q, each message below 2^61 bytes and each number σ, the ECDSA verifier of the Wycheproof tests
-- answers as SEC 1, 4.1.4 does on P-256 with SHA-256, for r and s the upper and lower parts of σ.
/--
info: Frm.Vec.sec1_verify (Q : Nat × Nat) (m : Frm.Vec.Bytes) (hm : m.len < 2 ^ 61) (σ : Nat) :
  Frm.Vec.Gives Frm.Vec.sha256 (Frm.Vec.ecdsaBytes Q m σ)
    (Standards.Sec1.verify Standards.Sp800186.P256 Standards.Fips180.SHA256.bytes
      (some (Frm.Vec.point Standards.Sp800186.P256.p Q)) m.list ↑(σ / 2 ^ 256) ↑(σ % 2 ^ 256))
-/
#guard_msgs in #check Frm.Vec.sec1_verify
/-- info: 'Frm.Vec.sec1_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.sec1_verify

-- For each private key and each message that is not too long, the Schnorr signer over ℤ_L with generator 1 and the oracle SHA-512
-- gives the Ed25519 signature of RFC 8032, 5.1.6. The scalar and the bytes of the public key are those of 5.1.5, the nonce is
-- that of step 2, and the output is encoded through B.
/--
info: Frm.Vec.rfc8032_sign (sk : Vector Standards.Byte 32) (M : Standards.Bytes) (hM : Standards.Rfc8032.Ed25519.Short M) :
  have k :=
    Frm.Vec.res Standards.Rfc8032.Ed25519.L
      (Frm.Vec.edH (List.drop 32 (Standards.Rfc8032.Ed25519.SHA512.hash sk.toList ⋯).toList ++ M));
  Frm.Vec.Gives Frm.Vec.edH
    (Skel.Prog.map Frm.Vec.edBytes
      ((Frm.Vec.edSigma (Standards.Rfc8032.Ed25519.publicKey sk) k).alg.eval
        (Frm.Vec.res Standards.Rfc8032.Ed25519.L (Standards.Rfc8032.Ed25519.secretScalar sk)) M))
    (Standards.Rfc8032.Ed25519.sign Standards.Rfc8032.Ed25519.Scheme.Ed25519 sk M hM)
-/
#guard_msgs in #check Frm.Vec.rfc8032_sign
/-- info: 'Frm.Vec.rfc8032_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8032_sign

-- For each modulus of 256 bytes, all positive exponents and each message below 2^61 bytes, with the encoding of PKCS #1 v1.5 as
-- the oracle, the RSA signer gives the signature of RFC 8017, 8.2.1, and on each string of 256 bytes the verifier answers as
-- 8.2.2 does.
/--
info: Frm.Vec.rfc8017_pkcs (n e d : Standards.Rfc8017.Positive) (hn : Standards.Rfc8017.k n.val = 256) (m : Frm.Vec.Bytes)
  (hm : m.len < 2 ^ 61) :
  (∃ S,
      Standards.Rfc8017.RSASSA_PKCS1_V1_5_SIGN Standards.Fips180.SHA256.bytes Standards.Rfc8017.id_sha256
            (Standards.Rfc8017.PrivateKey.first n d) m.list =
          some S ∧
        Frm.Vec.Gives Frm.Vec.pkcs
          ((Frm.Ev.fdh (Skel.Dist.pure (0, 0, 0)) fun x m => m).eval (↑d.val, ↑n.val, ↑e.val) m)
          (Standards.Rfc8017.OS2IP S.toList)) ∧
    ∀ (S : Vector Standards.Byte 256),
      ∃ b,
        Standards.Rfc8017.RSASSA_PKCS1_V1_5_VERIFY Standards.Fips180.SHA256.bytes Standards.Rfc8017.id_sha256
              { n := n, e := e } m.list S.toList =
            some b ∧
          Frm.Vec.Gives Frm.Vec.pkcs (Frm.Ev.rsaVf (fun x m => m) (n.val, e.val) m (Standards.Rfc8017.OS2IP S.toList)) b
-/
#guard_msgs in #check Frm.Vec.rfc8017_pkcs
/-- info: 'Frm.Vec.rfc8017_pkcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.rfc8017_pkcs

-- The modulus of the Wycheproof test below has 256 bytes.
/--
info: Frm.Vec.rfc8017_premises : 0 < Frm.Vec.rsaN ∧ Standards.Rfc8017.k Frm.Vec.rsaN = 256
-/
#guard_msgs in #check Frm.Vec.rfc8017_premises
/-- info: 'Frm.Vec.rfc8017_premises' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Vec.rfc8017_premises

-- With the encoding of PKCS #1 v1.5 as the oracle, the RSA signer gives the signature σ of a Wycheproof test for 2048 bits. The
-- verifier accepts σ, and refuses σ + N and 16 other invalid signatures of that file, among them other paddings and hashes.
/--
info: Frm.Vec.wycheproof_rsa :
  have m := { len := 6, val := 54091677184048 };
  Frm.Vec.Gives Frm.Vec.pkcs
      ((Frm.Ev.fdh (Skel.Dist.pure (0, 0, 0)) fun x m => m).eval (↑Frm.Vec.rsaD, ↑Frm.Vec.rsaN, 65537) m)
      Frm.Vec.rsaSig ∧
    Frm.Vec.Gives Frm.Vec.pkcs (Frm.Ev.rsaVf (fun x m => m) (Frm.Vec.rsaN, 65537) m Frm.Vec.rsaSig) true ∧
      ∀ (σ : Nat),
        σ ∈
            [Frm.Vec.rsaSig + Frm.Vec.rsaN, 0, 1, 2, Frm.Vec.rsaN - 1, Frm.Vec.rsaN, Frm.Vec.rsaN + 1, 2 ^ 2048 - 1] ++
              List.map (fun x => x.snd) Frm.Vec.rsaBad →
          Frm.Vec.Gives Frm.Vec.pkcs (Frm.Ev.rsaVf (fun x m => m) (Frm.Vec.rsaN, 65537) m σ) false
-/
#guard_msgs in #check Frm.Vec.wycheproof_rsa
/-- info: 'Frm.Vec.wycheproof_rsa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Vec.wycheproof_rsa

-- The verifiers of ECDSA, short Fiat–Shamir signatures, ECVRF, UOV and LMS refuse on public data that are not a key.
/--
info: Frm.Test.not_a_key {K G In HX HY Key Pk Sa Vn U J : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K U] (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) (S : Frm.Sig.Sigma K K G In HX HY) (V : Frm.Sig.Vrf K G In HX HY)
  (O : Frm.Oil K Key Pk Sa Vn U G J) {h p : Nat} (ver : Frm.Pre.Lms.Ver h p G In HX HY) (m : In) :
  (∀ (o : K × K), Frm.Inv.ecdsaVf g conv pt hs (Frm.Inv.Pub.slot [] ()) m o = Skel.Prog.ret false) ∧
    (∀ (o : K × K), S.vfShort (Frm.Sig.Pub.slot [] none) m o = Skel.Prog.ret false) ∧
      (∀ (o : G × K × K), V.vf (Frm.Sig.Pub.slot [] none) m o = Skel.Prog.ret false) ∧
        (∀ (o : Sa × G), O.vf (Sum.inr []) m o = Skel.Prog.ret false) ∧
          ∀ (o : Frm.Pre.LSig h p G), Frm.Pre.Lms.vf ver (Sum.inr ([], g)) m o = Skel.Prog.ret false
-/
#guard_msgs in #check Frm.Test.not_a_key
/-- info: 'Frm.Test.not_a_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.not_a_key

/-! ## Dealings that split (Section 5) -/

-- Every dealing splits trivially: the mask is the whole dealing, namely the public key and all shares, and the secret is the
-- unit value. The split condition alone therefore implies no hiding of the key.
/--
info: Frm.Con.splits_all {Pt Pb Sh : Type} (cor : Pt → Bool) (D : Skel.Dist (Pb × (Pt → Sh))) :
  Frm.Con.Splits cor D { gen := Skel.Dist.pure (), pub := fun a x => a.fst, sh := fun a x => a.snd } D fun a => a.snd
-/
#guard_msgs in #check Frm.Con.splits_all
/-- info: 'Frm.Con.splits_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.splits_all

-- Without the bound on corruptions, Shamir dealing fails: with shares of degree d, more than d corrupt parties at distinct
-- points recover the key by Lagrange interpolation. They forge a Schnorr-type signature on any input, for any party's key, any
-- local program and either acceptance rule, with probability equal to the dealing's total mass, provided the input does not
-- count as accepted without any approval.
/--
info: Frm.Con.shamir_real_won {K X Y In HX HY Pt N Im Rep Msg : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (L : Frm.Con.LPrg Pt In N Im Rep Msg X Y HX HY) (P : Frm.Pol Pt) {uY : List HY}
  (once : Bool) {pt : Pt → K} {d : Nat} {C : List Pt} (hC : ∀ (j : Pt), j ∈ C → P.cor j = true)
  (hD : Arith.Distinct pt C) (hd : d < C.length) (hY : uY ≠ []) (i : Pt) (m : In) (hP : ¬P.Signed once [] m) :
  have D := Frm.Con.linDeal S.gen S.φ S.uX (Frm.Con.powers pt) (List.range d) fun x => 1;
  Frm.forge P once (fun y => S.vf (Frm.Sig.Pub.key y)) (Frm.Con.real L P D uY)
      (Frm.Con.stealL S (Frm.Con.lagrange pt C) C i m) =
    D.mass
-/
#guard_msgs in #check Frm.Con.shamir_real_won
/-- info: 'Frm.Con.shamir_real_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.shamir_real_won

-- Let the allowed sets be those of at least T parties and the shares have degree d, at distinct nonzero points. More than d
-- corrupt parties forge with probability 1 on any input, for any local program: for every T, such as d + 1, under the rule for
-- reusable slots, where an accepted input needs one honest approval, and under the one-time rule if fewer than T are corrupt.
/--
info: Frm.Con.shamir_threshold_won {K X Y In HX HY Pt N Im Rep Msg : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (L : Frm.Con.LPrg Pt In N Im Rep Msg X Y HX HY) (cor : Pt → Bool) {uY : List HY}
  {pt : Pt → K} (hp : Frm.Con.Points pt) {d T : Nat} {C : List Pt} (hC : ∀ (j : Pt), j ∈ C ↔ cor j = true)
  (hn : C.Nodup) (hd : d < C.length) {once : Bool} (hT : once = false ∨ C.length < T) (hg : S.gen.mass = 1)
  (hX : S.uX ≠ []) (hY : uY ≠ []) (i : Pt) (m : In) :
  have D := Frm.Con.linDeal S.gen S.φ S.uX (Frm.Con.powers pt) (List.range d) fun x => 1;
  Frm.forge (Frm.Con.tOf cor T) once (fun y => S.vf (Frm.Sig.Pub.key y)) (Frm.Con.real L (Frm.Con.tOf cor T) D uY)
      (Frm.Con.stealL S (Frm.Con.lagrange pt C) C i m) =
    1
-/
#guard_msgs in #check Frm.Con.shamir_threshold_won
/-- info: 'Frm.Con.shamir_threshold_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.shamir_threshold_won

/-! ## Reduction to one machine (Section 5) -/

-- Parties running a local program over a dealer, tags and the random oracle answer every honest and adversary call with
-- probability 1 and do not stop, provided slot draws and the dealing have total probability 1. Nothing is said about what the
-- answers contain.
/--
info: Frm.Con.real_answers {Pt In N Im Rep Msg S Pb HX HY : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) {D : Skel.Dist (Pb × (Pt → S))} {uY : List HY} (hL : L.law.mass = 1) (hD : D.mass = 1)
  (hY : uY ≠ []) : Frm.Answers (Frm.Con.real L P D uY)
-/
#guard_msgs in #check Frm.Con.real_answers
/-- info: 'Frm.Con.real_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.real_answers

-- The central machine running a local program with a split key, over tags and the random oracle, answers every honest and
-- adversary call with probability 1 and does not stop, provided slot draws and key generation have total probability 1. Nothing
-- is said about what the answers contain.
/--
info: Frm.Con.execC_answers {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) {Y : Frm.Con.Split Pt A X Pb S} {uY : List HY} (hL : L.law.mass = 1) (hg : Y.gen.mass = 1)
  (hY : uY ≠ []) : Frm.Answers (Frm.Con.execC L P Y uY)
-/
#guard_msgs in #check Frm.Con.execC_answers
/-- info: 'Frm.Con.execC_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.execC_answers

-- Suppose some party is corrupt and a deterministic dealer gives public key p and share x to every party. If one simulator
-- makes the protocol over dealer, tags and random oracle realize the machine with fixed split (key x, public key p) with error
-- δ for both x = z and x = z′, z ≠ z′, then δ ≥ 1/2, for every program, corrupt set and allowed sets.
/--
info: Frm.Con.Bad.split_needed {Pt In N Im Rep Msg S Pb HX HY A : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) (uY : List HY) {j : Pt} (cj : P.cor j = true) (p : Pb) (sh : A → S → Pt → S) {z z' : S} (ne : z ≠ z')
  {δ : Rat}
  (σ :
    Comp.Simu (Pt × Frm.Con.LAct Pt In Rep ⊕ Frm.Con.DA Pt ⊕ Unit ⊕ HX)
      (Frm.Con.LA Im Msg ⊕ Option (Pb ⊕ S) ⊕ List (Pt × Frm.Con.Ctx Pt In Rep) ⊕ HY)
      (Frm.Con.CA Pt In Rep A ⊕ Unit ⊕ HX) (Frm.Con.CC Pt In Im Msg Pb ⊕ List (Pt × Frm.Con.Ctx Pt In Rep) ⊕ HY))
  (h :
    ∀ (x : S),
      x = z ∨ x = z' →
        Comp.Realizes δ (Frm.Con.real L P (Skel.Dist.pure (p, fun x_1 => x)) uY) σ
          (Frm.Con.execC L P (Frm.Con.Bad.fixed p sh x) uY)) :
  1 / 2 ≤ δ
-/
#guard_msgs in #check Frm.Con.Bad.split_needed
/-- info: 'Frm.Con.Bad.split_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.split_needed

-- Local rejection in one coordinate: a party sends z, a nonce uniform on [−g, g] plus its pieces, if |z| ≤ g − b. If all pieces
-- have size at most η and (number of pieces)·η ≤ b ≤ g, the machine that draws the known pieces behaves alike for any two
-- secrets of size at most η under a constant public key, for every distinguisher.
/--
info: Frm.Con.box_drawn {Pt In Pb HX HY : Type} (P : Frm.Pol Pt) (uY : List HY) {g b η : Nat} (d : Skel.Dist Int) (p : Pb)
  {J : Type} (js : List J) (has : Pt → J → Bool) (j0 : J) (hd : ∀ (y : Int), d.Supp y → y.natAbs ≤ η)
  (hb : js.length * η ≤ b) (hg : b ≤ g) {x x' : Int} (hx : x.natAbs ≤ η) (hx' : x'.natAbs ≤ η) :
  have Y := Frm.Con.pieceSplit d 0 (fun x => p) has j0;
  have D := Skel.prodF (Skel.setAt (fun x => d) j0 (Skel.Dist.pure 0)) (fun x => 0) js;
  Comp.Le 0 (Frm.Con.execD (Frm.Con.box Pt In Pb HX HY js g b) P (Y.at x) D uY)
    (Frm.Con.execD (Frm.Con.box Pt In Pb HX HY js g b) P (Y.at x') D uY)
-/
#guard_msgs in #check Frm.Con.box_drawn
/-- info: 'Frm.Con.box_drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.box_drawn

-- The same program on two pieces, in the machine that takes the known piece from the adversary, with 2b ≤ g. After the
-- adversary names 2g − b, an honest holder of both pieces never answers if the secret is positive, and answers one session
-- with probability at least 1/(2g+1) if the secret lies in [−b, 0].
/--
info: Frm.Con.Bad.named_shows {Pt In Pb HX HY : Type} (P : Frm.Pol Pt) (uY : List HY) {g b : Nat} (d : Skel.Dist Int) (p : Pb)
  {i : Pt} {W : List Pt} (m : In) (ci : P.cor i = false) (ok : P.ok W) (hi : i ∈ W) (has : Pt → Bool → Bool)
  (h : ∀ (j : Bool), has i j = true) (hg : 2 * b ≤ g) {x x' : Int} (hx : 0 < x) (hx' : x' ≤ 0) (hs : x'.natAbs ≤ b) :
  have R := fun y =>
    (Frm.Con.execC (Frm.Con.box Pt In Pb HX HY [false, true] g b) P
        ((Frm.Con.pieceSplit d 0 (fun x => p) has true).at y) uY).sys;
  ((Frm.Con.Bad.namePiece i W m (2 * ↑g - ↑b)).out (R x)).Pr id = 0 ∧
    1 / ↑(2 * g + 1) ≤ ((Frm.Con.Bad.namePiece i W m (2 * ↑g - ↑b)).out (R x')).Pr id
-/
#guard_msgs in #check Frm.Con.Bad.named_shows
/-- info: 'Frm.Con.Bad.named_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.named_shows

-- Suppose every public key the dealing can produce is one fixed p, the split always publishes p, and its key generation has
-- total probability 1. Then parties running any program on that dealing realize, with error 0, the machine over any such split;
-- the simulator draws its own dealing, runs all honest parties itself and never lets the machine act.
/--
info: Frm.Con.con_any_const {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) (uY : List HY) (D : Skel.Dist (Pb × (Pt → S))) (Y : Frm.Con.Split Pt A X Pb S) {p : Pb}
  (hD : ∀ (k : Pb × (Pt → S)), D.Supp k → k.fst = p) (hY : ∀ (a : A) (x : X), Y.pub a x = p) (hg : Y.gen.mass = 1)
  (a₀ : A) :
  Comp.Realizes 0 (Frm.Con.real L P D uY)
    (((Frm.Con.simC P.cor D fun a => a.snd).comp (Frm.Con.simD L P (fun x => true) fun a => a.snd)).comp
      (Frm.Con.simIdle a₀))
    (Frm.Con.execC L P Y uY)
-/
#guard_msgs in #check Frm.Con.con_any_const
/-- info: 'Frm.Con.con_any_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.con_any_const

/-! ## Binding factors (Section 5) -/

-- Take any binding factor and a dealer whose sharings have total probability 1 and satisfy φ(Σ_{i∈W} λ_i x_i) = pk on their
-- support. One session on slot 0 of the two-nonce program, among an allowed set W without repeats, with approvals given and
-- corrupt members following the program on their shown shares, yields a valid Schnorr signature with probability 1.
/--
info: Frm.Con.twoNonce_runs {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) (lam : List Pt → Pt → K)
  (P : Frm.Pol Pt) (W : List Pt) (m : In) (D : Skel.Dist (Y × (Pt → X))) (uY : List HY) (hX : S.uX ≠ []) (hY : uY ≠ [])
  (ho : P.ok W) (hn : W.Nodup) (hm : D.mass = 1)
  (hD : ∀ (k : Y × (Pt → X)), D.Supp k → S.φ (Frm.Lss.msum K W fun i => Frm.Mod.smul (lam W i) (k.snd i)) = k.fst) :
  (Skel.Prog.out (Frm.Con.run2 S bind lam P W m) (Frm.Con.real (Frm.Con.twoNonce S bind lam) P D uY).sys).Pr id = 1
-/
#guard_msgs in #check Frm.Con.twoNonce_runs
/-- info: 'Frm.Con.twoNonce_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.twoNonce_runs

-- With Shamir shares of degree d at distinct nonzero points and Lagrange weights, a run of the two-nonce program on m among any
-- W of at least d+1 distinct parties, with honest members approving and corrupt members following the protocol, gives a
-- verifying signature with probability 1, provided the nonce range is nonempty and key generation has total probability 1.
/--
info: Frm.Con.twoNonce_runs_shamir {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] {pt : Pt → K} (hp : Frm.Con.Points pt)
  {cor : Pt → Bool} {d : Nat} [Frm.Mod K X] [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY)
  (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) {uY : List HY} {W : List Pt} (m : In) (hX : S.uX ≠ [])
  (hY : uY ≠ []) (hg : S.gen.mass = 1) (ho : (Frm.Con.tOf cor (d + 1)).ok W) :
  (Skel.Prog.out (Frm.Con.run2 S bind (Frm.Con.lagrange pt) (Frm.Con.tOf cor (d + 1)) W m)
          (Frm.Con.real (Frm.Con.twoNonce S bind (Frm.Con.lagrange pt)) (Frm.Con.tOf cor (d + 1))
              (Frm.Con.linDeal S.gen S.φ S.uX (Frm.Con.powers pt) (List.range d) fun x => 1) uY).sys).Pr
      id =
    1
-/
#guard_msgs in #check Frm.Con.twoNonce_runs_shamir
/-- info: 'Frm.Con.twoNonce_runs_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.twoNonce_runs_shamir

-- Consider Schnorr signatures modulo a prime p ≤ 2^n with generator g ≠ 0 and uniform challenges, three parties with party 2
-- corrupt, one-time slots, allowed sets of at least two distinct parties, and a degree-1 sharing with valid weights on {0,2}.
-- If the binding factor reads neither the images nor the party, an explicit attack with n sessions on m forges on m′ ≠ m with
-- probability at least 1 − 1/p.
/--
info: Frm.Con.unbound_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Frm.Mod (Arith.Zp p) Y]
  (g : Y) (hg : g ≠ 0) (b : Y → List (Fin 3) → In → Y × Y × In) {m m' : In} (hm : m' ≠ m) (pt : Fin 3 → Arith.Zp p)
  (lam : List (Fin 3) → Fin 3 → Arith.Zp p) (hW : Frm.Con.Weights pt 1 [0, 2] (lam [0, 2])) :
  have u := Arith.univ (Arith.Zp p);
  have S := Frm.Sig.schnorr (Skel.Dist.unif u) u id g fun y r m => (y, r, m);
  have P := { cor := fun x => decide (x = 2), ok := fun W => W.Nodup ∧ 2 ≤ W.length };
  1 - 1 / ↑(Arith.card (Arith.Zp p)) ≤
    Frm.forge P true (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.real (Frm.Con.unbound S b lam) P
        (Frm.Con.linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun x => 1) u)
      (Frm.Con.Unb.adv S b lam (Frm.Con.Ros.binary p n 0 2 m m' fun b => if b = true then g else 0))
-/
#guard_msgs in #check Frm.Con.unbound_schnorr
/-- info: 'Frm.Con.unbound_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.unbound_schnorr

-- If the binding hash ignores the party index, an explicit adversary forges at level TS-UF-1 against the two-nonce Schnorr
-- machine with Lagrange weights and shares aᵢ+μᵢξ whenever T ≥ |Cs|+2, where only an honest i∉C approves m for an allowed
-- W⊇{i,j}, j≠i. It wins with probability equal to the total probability of key generation.
/--
info: Frm.Con.Bad.one_answer_level1 {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (uY : List HY) (b : Y → List Pt → In → (Pt → Y × Y) → HX) {pt : Pt → K}
  (hp : Frm.Con.Points pt) (P : Frm.Pol Pt) {Cs C W : List Pt} {T : Nat} {i j : Pt} (m : In) (hX : S.uX ≠ [])
  (hY : uY ≠ []) (hT : Cs.length + 2 ≤ T) (ok : P.ok W) (hn : W.Nodup) (hi : i ∈ W) (hj : j ∈ W) (ne : j ≠ i)
  (ci : P.cor i = false) (hC : ¬i ∈ C) :
  Frm.Ev.forgeTf (Frm.Ev.tf1 Cs T) (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.twoNonceGame S (fun y W m B x => b y W m B) (Frm.Con.lagrange pt) (Frm.Con.root pt C) P uY)
      (Frm.Con.Bad.oneAnswer S b W i j m (Frm.Con.lagrange pt W i * Frm.Con.root pt C i)⁻¹) =
    S.gen.mass
-/
#guard_msgs in #check Frm.Con.Bad.one_answer_level1
/-- info: 'Frm.Con.Bad.one_answer_level1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.one_answer_level1

/-! ## Commitments (Section 5) -/

-- If an adversary against the reference machine makes at most q_S reveals, and at most q_H calls of H (honest or adversarial)
-- plus responses, then the simulator that replaces the machine by the signing oracle makes at most q_S signing queries and at
-- most q_H calls of H.
/--
info: Frm.Con.simCr_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  {S : Frm.Sig.Sigma K X Y In HX HY} {P : Frm.Pol Pt} {Z : Frm.Con.Shr Pt K} {α : Type}
  {T : Skel.Prog (Frm.Con.CrQ Pt In X Y HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.RC Pt In X Y ⊕ Empty ⊕ HY) α}
  {qH qS : Nat} (h1 : Skel.Prog.Budget Frm.Con.rHash T qH) (h2 : Skel.Prog.Budget Frm.Con.rReveal T qS) :
  Skel.Prog.Budget Frm.Con.oHash ((Frm.Con.simCr S P Z).absorb T) qH ∧
    Skel.Prog.Budget Frm.Con.oSign ((Frm.Con.simCr S P Z).absorb T) qS
-/
#guard_msgs in #check Frm.Con.simCr_budget
/-- info: 'Frm.Con.simCr_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.simCr_budget

-- Take a forger against the network interface, with commitments to group elements, making at most q_H hash-weighted queries
-- (hashes and responses) and at most q_S openings. Wrapped in the network simulators and the key-only reduction that answers
-- signing by programming H, it asks H at most q_H times for every public key y. Failing branches count as within budget.
/--
info: Frm.Con.rounds_ko_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {DA' : Skel.Dist (Pt → X)} {qH qS : Nat}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.NetA Pt In Y Y HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.NetC Pt In X Y HY)
      (Pt × In × Y × X)}
  (h1 : Skel.Prog.Budget Frm.Con.nHash T qH) (h2 : Skel.Prog.Budget Frm.Con.nOpen T qS) (y : Y) :
  Skel.Prog.Budget (fun x => 1)
    (Frm.Con.toKoO S uY ((Frm.Con.simCr S P Z).absorb ((Frm.Con.simNetD S early P Z DA' id 0).absorb T)) y) qH
-/
#guard_msgs in #check Frm.Con.rounds_ko_budget
/-- info: 'Frm.Con.rounds_ko_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_ko_budget

-- Take an adversary against the standard commitment interface with at most q_H hash-weighted queries (hashes and responses) and
-- at most q_S openings. After it absorbs the commitment-translation simulator of the standard-commitment realization, the
-- resulting program against plain commitments keeps the same bounds q_H and q_S.
/--
info: Frm.Con.std_budget {K X Y V In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K Y] (f : V → Y) {C α : Type}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.SdA Pt In V Y HX (Frm.Con.DA Pt))
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.SdC Pt In X Y HY C) α}
  {qH qS : Nat} (h1 : Skel.Prog.Budget Frm.Con.sHash T qH) (h2 : Skel.Prog.Budget Frm.Con.sOpen T qS) :
  Skel.Prog.Budget Frm.Con.nHash ((Frm.Con.simStdCom f).absorb T) qH ∧
    Skel.Prog.Budget Frm.Con.nOpen ((Frm.Con.simStdCom f).absorb T) qS
-/
#guard_msgs in #check Frm.Con.std_budget
/-- info: 'Frm.Con.std_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_budget

-- The number by which the simulator for commit-and-reveal signing names a session together with a list of commitments is short:
-- it has at most 2 log₂ a + 3 bits for the session number a and for each number a of a commitment.
/--
info: Frm.Con.sub_short {In Pt : Type} (s : Frm.Con.Sess Pt In) (L : Pt → Nat) :
  (Frm.Con.sub s L).fst < 2 ^ (List.map (fun a => 2 * a.log2 + 3) (s.fst :: List.map L s.snd.fst)).sum
-/
#guard_msgs in #check Frm.Con.sub_short
/-- info: 'Frm.Con.sub_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.sub_short

-- Suppose nonces and hash values are drawn from nonempty sets, the dealer has total probability 1, and the weights recover the
-- public key from every dealt sharing (φ(Σ_{i∈W} λ_W(i)x_i) = y). Then one session of commit, echo, open and respond among an
-- allowed set W without repeats, with ideal commitments and tags and corrupt members following the protocol on their shown
-- shares, yields a valid signature with probability 1, in four rounds and in three.
/--
info: Frm.Con.rounds_runs {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (lam : List Pt → Pt → K) (P : Frm.Pol Pt) (s : Frm.Con.Sess Pt In)
  (D : Skel.Dist (Frm.Con.PK Pt Y × (Pt → X))) (uY : List HY) (hX : S.uX ≠ []) (hY : uY ≠ []) (ho : P.ok s.snd.fst)
  (hn : s.snd.fst.Nodup) (hm : D.mass = 1)
  (hD :
    ∀ (k : Frm.Con.PK Pt Y × (Pt → X)),
      D.Supp k → S.φ (Frm.Lss.msum K s.snd.fst fun i => Frm.Mod.smul (lam s.snd.fst i) (k.snd i)) = k.fst.fst) :
  (Skel.Prog.out (Frm.Con.run1 S lam P s) (Frm.Con.rounds S early lam P id uY (Frm.Con.dealer D P.cor)).sys).Pr id = 1
-/
#guard_msgs in #check Frm.Con.rounds_runs
/-- info: 'Frm.Con.rounds_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_runs

-- The commit, echo, open and respond system, over ideal commitments with any map f, tags and H, and a dealer for any linear
-- scheme (any matrix and key weights) publishing the key and the share images, does not stop. Every query on either interface
-- is answered with total probability 1, provided key generation has total probability 1 and nonce and hash values come from
-- nonempty sets.
/--
info: Frm.Con.rounds_dealt_answers {K X Y V In HX HY Pt J : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) {uY : List HY} (early : Bool) (lam : List Pt → Pt → K) (f : V → Y)
  (M : Pt → J → K) (js : List J) (ν : Pt → K) (hX : S.uX ≠ []) (hg : S.gen.mass = 1) (hY : uY ≠ []) :
  Frm.Answers
    (Frm.Con.rounds S early lam P f uY
      (Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.linDeal S.gen S.φ S.uX M js ν)) P.cor))
-/
#guard_msgs in #check Frm.Con.rounds_dealt_answers
/-- info: 'Frm.Con.rounds_dealt_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_dealt_answers

-- With a Shamir dealer of degree d (distinct nonzero points, Lagrange weights, key generation of total probability 1), a
-- session on a duplicate-free set of at least d+1 parties, driven in order with corrupt members following the protocol,
-- verifies with probability 1. This holds whether commitments take nonce images or nonces whose image the commitment resource
-- computes, with early or late echo.
/--
info: Frm.Con.rounds_runs_shamir {In HX HY Pt : Type} (early : Bool) (uY : List HY) (s : Frm.Con.Sess Pt In) {K X Y : Type}
  [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY) {pt : Pt → K}
  (hp : Frm.Con.Points pt) {cor : Pt → Bool} {d : Nat} (hX : S.uX ≠ []) (hY : uY ≠ []) (hg : S.gen.mass = 1)
  (ho : (Frm.Con.tOf cor (d + 1)).ok s.snd.fst) :
  have P := Frm.Con.tOf cor (d + 1);
  have R := Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.shamirDeal S pt d)) cor;
  (Skel.Prog.out (Frm.Con.run1 S (Frm.Con.lagrange pt) P s)
            (Frm.Con.rounds S early (Frm.Con.lagrange pt) P id uY R).sys).Pr
        id =
      1 ∧
    (Skel.Prog.out (Frm.Con.runK S P (Frm.Con.lagrange pt) s)
            (Frm.Con.rounds S early (Frm.Con.lagrange pt) P S.φ uY R).sys).Pr
        id =
      1
-/
#guard_msgs in #check Frm.Con.rounds_runs_shamir
/-- info: 'Frm.Con.rounds_runs_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_runs_shamir

-- With standard commitments, each corrupt commitment opened at once, and any dealer of total probability 1 whose shares
-- φ-reconstruct the public key with weights λ on an allowed duplicate-free set W, a session on W driven in order, with corrupt
-- members following the protocol, gives a valid Schnorr-type signature with probability 1, over any commutative ring.
/--
info: Frm.Con.std_runs {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (lam : List Pt → Pt → K) (P : Frm.Pol Pt) (uY : List HY)
  (s : Frm.Con.Sess Pt In) (D : Skel.Dist (Frm.Con.PK Pt Y × (Pt → X))) (hX : S.uX ≠ []) (hY : uY ≠ [])
  (ho : P.ok s.snd.fst) (hn : s.snd.fst.Nodup) (hm : D.mass = 1)
  (hD :
    ∀ (k : Frm.Con.PK Pt Y × (Pt → X)),
      D.Supp k → S.φ (Frm.Lss.msum K s.snd.fst fun i => Frm.Mod.smul (lam s.snd.fst i) (k.snd i)) = k.fst.fst) :
  1 ≤
    ((((((Frm.Con.openNow (Frm.Con.CLab Pt In) Y Y).left (Unit ⊕ HX) (List (Pt × Frm.Con.Echo Pt In) ⊕ HY)).right
                      (Frm.Con.DA Pt) (Option (Frm.Con.PK Pt Y ⊕ X))).right
                  (Pt × Frm.Con.NA Pt In Y) (Frm.Con.NC X Y)).absorb
              (Frm.Con.run1 S lam P s)).out
          (Frm.Con.roundsStd S early lam P id uY (Frm.Con.dealer D P.cor)).sys).Pr
      id
-/
#guard_msgs in #check Frm.Con.std_runs
/-- info: 'Frm.Con.std_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_runs

-- Over a field, for a list W of parties with pairwise distinct points and any d < |W|, the Lagrange coefficients at 0 are
-- weights at degree d: Σ_{i∈W} λ_i = 1 and Σ_{i∈W} λ_i·pt_i^{j+1} = 0 for every j < d.
/--
info: Frm.Con.weights_lagrange {K Pt : Type} [Lean.Grind.Field K] {pt : Pt → K} {W : List Pt} (hW : Arith.Distinct pt W)
  {d : Nat} (hd : d < W.length) : Frm.Con.Weights pt d W (Frm.Con.lagrange pt W)
-/
#guard_msgs in #check Frm.Con.weights_lagrange
/-- info: 'Frm.Con.weights_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.weights_lagrange

-- Over a field, let the evaluation points pt be nonzero and pairwise distinct. For any list C of parties and any party i ∉ C,
-- the weight ∏_{c∈C}(1 − pt_i/pt_c) is nonzero.
/--
info: Frm.Con.root_ne {K Pt : Type} [Lean.Grind.Field K] {pt : Pt → K} (hp : Frm.Con.Points pt) {C : List Pt} {i : Pt}
  (h : ¬i ∈ C) : Frm.Con.root pt C i ≠ 0
-/
#guard_msgs in #check Frm.Con.root_ne
/-- info: 'Frm.Con.root_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.root_ne

-- EdDSA over the ring ℤ, with scalars modulo a prime L, g ≠ 0, L·g = 0 and hash input injective in (R, m), on Shamir shares
-- modulo L with points and weights read as integers, meets the premises of the results on commit and reveal and on binding
-- factors: Fit with 1/L, the condition on the honest weights, the split, and the conditions on points and weights.
/--
info: Frm.Con.eddsa_shares {G In HX HY Pt : Type} [Frm.Mod Int G] {L : Nat} [Arith.FermatPrime L] {pt : Pt → Arith.Zp L}
  (hp : Frm.Con.Points pt) {gen : Skel.Dist (Fin L)} (chal : HY → Int) {g : G} (hg : Frm.Mod.smul (↑L) g = 0)
  (g0 : g ≠ 0) {enc : G → G → In → HX} (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m')
  {cor : Pt → Bool} {C : List Pt} (hC : ∀ (i : Pt), cor i = true → i ∈ C) :
  have S := Frm.Sig.eddsa g hg gen enc chal;
  have pt' := fun i => Frm.Con.up (pt i);
  S.Fit (1 / ↑L) ∧
    (Frm.Con.upShr pt C).Ok (Fin L) (Frm.Con.tOf cor (C.length + 1)) ∧
      (Frm.Con.Splits cor (Frm.Con.shamirDeal S pt' C.length) (Frm.Con.linSplit S.gen S.φ (Frm.Con.upShr pt C).μ)
          (Frm.Con.shamirKnown S pt' C.length) fun a j => a j) ∧
        (∀ (c : Pt) (x : Fin L), Frm.Mod.smul (1 + Frm.Con.up (-(pt c)⁻¹) * pt' c) x = 0) ∧
          ∀ (W : List Pt),
            (Frm.Con.tOf cor (C.length + 1)).ok W →
              Frm.Con.WeightsOn (Fin L) pt' C.length W ((Frm.Con.upShr pt C).lam W)
-/
#guard_msgs in #check Frm.Con.eddsa_shares
/-- info: 'Frm.Con.eddsa_shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.eddsa_shares

-- In the system of rounds_eddsa, with key generation of total probability 1, a session on a duplicate-free set of at least
-- |C|+1 parties, driven in order with corrupt members following the protocol, verifies with probability 1.
/--
info: Frm.Con.eddsa_runs {G In HX HY Pt : Type} [Frm.Mod Int G] {L : Nat} [Arith.FermatPrime L] {pt : Pt → Arith.Zp L}
  (hp : Frm.Con.Points pt) {gen : Skel.Dist (Fin L)} (chal : HY → Int) {g : G} (hg : Frm.Mod.smul (↑L) g = 0)
  (g0 : g ≠ 0) {enc : G → G → In → HX} (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m')
  {cor : Pt → Bool} {C : List Pt} (hC : ∀ (i : Pt), cor i = true → i ∈ C) (early : Bool) {uY : List HY}
  (hm : gen.mass = 1) (hY : uY ≠ []) (s : Frm.Con.Sess Pt In) (ho : (Frm.Con.tOf cor (C.length + 1)).ok s.snd.fst) :
  have S := Frm.Sig.eddsa g hg gen enc chal;
  have P := Frm.Con.tOf cor (C.length + 1);
  have R := Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.shamirDeal S (fun i => Frm.Con.up (pt i)) C.length)) cor;
  (Skel.Prog.out (Frm.Con.run1 S (Frm.Con.upShr pt C).lam P s)
          (Frm.Con.rounds S early (Frm.Con.upShr pt C).lam P id uY R).sys).Pr
      id =
    1
-/
#guard_msgs in #check Frm.Con.eddsa_runs
/-- info: 'Frm.Con.eddsa_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.eddsa_runs

-- With L the order of the base point of Ed25519, the element 8 of ℤ/8L is non-zero and L·8 = 0, while L·1 ≠ 0, so the group is
-- larger than the subgroup of the base point. The points 1, …, 5 modulo L are distinct and non-zero, and are read as 1, …, 5.
/--
info: Frm.Con.eddsa_met :
  let L := Standards.Rfc8032.Ed25519.L;
  Frm.Mod.smul (↑L) 8 = 0 ∧
    8 ≠ 0 ∧
      Frm.Mod.smul (↑L) 1 ≠ 0 ∧
        (Frm.Con.Points fun i => Frm.Vec.res L (↑i + 1)) ∧ ∀ (i : Fin 5), Frm.Con.up (Frm.Vec.res L (↑i + 1)) = ↑↑i + 1
-/
#guard_msgs in #check Frm.Con.eddsa_met
/-- info: 'Frm.Con.eddsa_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.eddsa_met

-- At the points 1, …, 5 modulo the order L of the base point of Ed25519, the weight of the first party in {1, 2}, read as an
-- integer, times any integer differs from 1: the condition on the weights fails as an equation in ℤ.
/--
info: Frm.Con.eddsa_not_int (μ : Int) :
  Frm.Con.up (Frm.Con.lagrange (fun i => Frm.Vec.res Standards.Rfc8032.Ed25519.L (↑i + 1)) [0, 1] 0) * μ ≠ 1
-/
#guard_msgs in #check Frm.Con.eddsa_not_int
/-- info: 'Frm.Con.eddsa_not_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.eddsa_not_int

-- Over 𝔽₇ with three parties at the points 1, 2, 3, all four point conditions hold together: the points are nonzero and
-- pairwise distinct (as in the commitment and adaptive developments), they have the inverses 1, 4, 5, and the list of the three
-- parties has no repeats and distinct images.
/--
info: Frm.points_seven :
  have pt := fun i => Fin.ofNat 7 (↑i + 1);
  Frm.Con.Points pt ∧
    Frm.Ad.Eng.All.Points pt ∧ Frm.Lss.Points pt (fun i => (pt i)⁻¹) [0, 1, 2] ∧ Arith.Distinct pt [0, 1, 2]
-/
#guard_msgs in #check Frm.points_seven
/-- info: 'Frm.points_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.points_seven

-- Take Schnorr over ℤ_p with generator g ≠ 0, three parties, party 2 corrupt, and signer sets of at least two distinct parties.
-- Without the nonce commitment, images kg are revealed at draw and a signer checks only its own second-round opening share.
-- Given degree-1 key shares, weights for {0,2} and p ≤ 2ⁿ, n sessions on m forge on m' ≠ m with probability at least 1 − 1/p.
/--
info: Frm.Con.rush_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Frm.Mod (Arith.Zp p) Y] (g : Y)
  (hg : g ≠ 0) {m m' : In} (hm : m' ≠ m) (pt : Fin 3 → Arith.Zp p) (lam : List (Fin 3) → Fin 3 → Arith.Zp p)
  (hW : Frm.Con.Weights pt 1 [0, 2] (lam [0, 2])) :
  have u := Arith.univ (Arith.Zp p);
  have S := Frm.Sig.schnorr (Skel.Dist.unif u) u id g fun y r m => (y, r, m);
  have P := { cor := fun x => decide (x = 2), ok := fun W => W.Nodup ∧ 2 ≤ W.length };
  1 - 1 / ↑(Arith.card (Arith.Zp p)) ≤
    Frm.forge P true (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.real (Frm.Con.oneNonce S lam) P
        (Frm.Con.linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range 1) fun x => 1) u)
      (Frm.Con.Ros.adv S (Frm.Con.Ros.binary p n 0 2 m m' fun b => if b = true then g else 0) lam)
-/
#guard_msgs in #check Frm.Con.rush_schnorr
/-- info: 'Frm.Con.rush_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rush_schnorr

-- Over a field, committed-nonce threshold signing (commit, list, open, respond; either echo placement) whose commitments lose
-- hiding or binding is forged on m′ ≠ m with probability ≥ 1 − p, where p bounds each challenge value's probability. This holds
-- when allowed sets contain an honest party, {h,c} is allowed with c corrupt, the key is φ(λ_h x_h + λ_c x_c), hash inputs
-- determine nonce images, and digit weights represent every field element.
/--
info: Frm.Con.weak_forges_field {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (w : Frm.Con.Flaw) (early : Bool) (lam : List Pt → Pt → K) (P : Frm.Pol Pt)
  (D : Skel.Dist (Y × (Pt → X))) (uY : List HY) (A : Frm.Con.Ros Pt In K Y) {p : Rat} (hX : S.uX ≠ []) (hY : uY ≠ [])
  (hA : A.Ok P) (hi : A.inv = fun x => x⁻¹) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  (he : ∀ (y r r' : Y) (m : In), S.enc y r m = S.enc y r' m → r = r')
  (hp : ∀ (c : K), ((Skel.Dist.unif uY).Pr fun y => decide (S.chal y = c)) ≤ p) (hD : D.mass = 1)
  (hk :
    ∀ (k : Y × (Pt → X)),
      D.Supp k →
        k.fst = S.φ (Frm.Mod.smul (lam [A.h, A.c] A.h) (k.snd A.h) + Frm.Mod.smul (lam [A.h, A.c] A.c) (k.snd A.c))) :
  1 - p ≤ Frm.forge P true S.vf (Frm.Con.weakRounds S w early lam P D uY) (Frm.Con.Weak.adv S A w lam)
-/
#guard_msgs in #check Frm.Con.weak_forges_field
/-- info: 'Frm.Con.weak_forges_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.weak_forges_field

-- For Schnorr over ℤ_p with generator g ≠ 0, three parties with threshold 2, party 2 corrupt, and Shamir degree 1 at distinct
-- nonzero points: if commitments fail to hide or to bind, a ROS adversary over n concurrent sessions with p ≤ 2ⁿ forges on m′ ≠
-- m, where only m is approved, with probability at least 1 − 1/p, with early or late echo.
/--
info: Frm.Con.weak_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Frm.Mod (Arith.Zp p) Y] (g : Y)
  (hg : g ≠ 0) {m m' : In} (hm : m' ≠ m) {pt : Fin 3 → Arith.Zp p} (hp : Frm.Con.Points pt) (w : Frm.Con.Flaw)
  (early : Bool) :
  have u := Arith.univ (Arith.Zp p);
  have S := Frm.Sig.schnorr (Skel.Dist.unif u) u id g fun y r m => (y, r, m);
  have P := Frm.Con.tOf (fun x => decide (x = 2)) 2;
  1 - 1 / ↑(Arith.card (Arith.Zp p)) ≤
    Frm.forge P true S.vf (Frm.Con.weakRounds S w early (Frm.Con.lagrange pt) P (Frm.Con.shamirDeal S pt 1) u)
      (Frm.Con.Weak.adv S (Frm.Con.Ros.binary p n 0 2 m m' fun b => if b = true then g else 0) w (Frm.Con.lagrange pt))
-/
#guard_msgs in #check Frm.Con.weak_schnorr
/-- info: 'Frm.Con.weak_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.weak_schnorr

/-! ## Proofs of knowledge (Section 5) -/

-- Take an adversary against the threshold Schnorr protocol with proofs of knowledge, with either echo placement, that makes at
-- most q_H hash calls and responses and at most q_S openings. The EUF-CMA adversary built from it with the protocol's simulators and any
-- public key then makes at most q_H random-oracle calls and q_S signing calls on every path.
/--
info: Frm.Con.rounds_cma_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) {DA' : Skel.Dist (Pt → X)}
  {qH qS : Nat}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.NetA Pt In X Y HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.NetC Pt In X Y HY)
      (Pt × In × Y × X)}
  (h1 : Skel.Prog.Budget Frm.Con.nHash T qH) (h2 : Skel.Prog.Budget Frm.Con.nOpen T qS) (p : Frm.Sig.Pub Pt Y) :
  have B :=
    Frm.Ev.toCma (((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))).absorb T)
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) B qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) B qS
-/
#guard_msgs in #check Frm.Con.rounds_cma_budget
/-- info: 'Frm.Con.rounds_cma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_cma_budget

-- Consider one session, on an allowed set W without repeats, of the threshold Schnorr protocol with proofs of knowledge and
-- either echo placement, where every party, corrupt ones included, follows the protocol and all messages are delivered. The summed
-- signature verifies under the public key with probability 1, provided the dealer does not stop and its shares always satisfy
-- φ(Σ_{i∈W} λ_W(i)x_i) = pk.
/--
info: Frm.Con.rounds_runs_pok {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (lam : List Pt → Pt → K)
  (s : Frm.Con.Sess Pt In) (D : Skel.Dist (Frm.Con.PK Pt Y × (Pt → X))) (hX : S.uX ≠ []) (hY : uY ≠ [])
  (ho : P.ok s.snd.fst) (hn : s.snd.fst.Nodup) (hm : D.mass = 1)
  (hD :
    ∀ (k : Frm.Con.PK Pt Y × (Pt → X)),
      D.Supp k → S.φ (Frm.Lss.msum K s.snd.fst fun i => Frm.Mod.smul (lam s.snd.fst i) (k.snd i)) = k.fst.fst) :
  (Skel.Prog.out (Frm.Con.runK S P lam s) (Frm.Con.rounds S early lam P S.φ uY (Frm.Con.dealer D P.cor)).sys).Pr id = 1
-/
#guard_msgs in #check Frm.Con.rounds_runs_pok
/-- info: 'Frm.Con.rounds_runs_pok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_runs_pok

/-! ## Resets (Section 5) -/

-- FROST2 over a field, extended by an adversary command that erases a party's session on a slot but keeps its nonces, is forged
-- on an unapproved input with probability at least 1 − 2p. This needs the key to be the image of the weighted shares of an
-- allowed set with one honest member, an honest member in every allowed set, hashes injective in the input and mutually
-- separated, and p bounding each challenge's probability.
/--
info: Frm.Con.Bad.reset_forges {K X Y In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (uY : List HY) (b : Y → List Pt → In → (Pt → Y × Y) → HX) (lam : List Pt → Pt → K)
  (P : Frm.Pol Pt) (D : Skel.Dist (Y × (Pt → X))) {i : Pt} {C : List Pt} {m₁ m₂ m₃ m : In} {p : Rat} (hX : S.uX ≠ [])
  (hY : uY ≠ []) (hm : D.mass = 1)
  (hD :
    ∀ (k : Y × (Pt → X)),
      D.Supp k → k.fst = S.φ (Frm.Lss.msum K (i :: C) fun j => Frm.Mod.smul (lam (i :: C) j) (k.snd j)))
  (ok : P.ok (i :: C)) (ci : P.cor i = false) (hC : ∀ (j : Pt), j ∈ C → P.cor j = true)
  (hh : ∀ (W : List Pt), P.ok W → ∃ k, k ∈ W ∧ P.cor k = false) (n : [m₁, m₂, m₃, m].Nodup)
  (hp : ∀ (c : K), ((Skel.Dist.unif uY).Pr fun h => decide (S.chal h = c)) ≤ p)
  (ie : ∀ (y r r' : Y) (m m' : In), S.enc y r m = S.enc y r' m' → m = m')
  (ib : ∀ (y : Y) (W : List Pt) (B : Pt → Y × Y) (m m' : In), b y W m B = b y W m' B → m = m')
  (sep : ∀ (y : Y) (W : List Pt) (B : Pt → Y × Y) (m : In) (r : Y) (m' : In), b y W m B ≠ S.enc y r m') :
  1 - 2 * p ≤
    Frm.forge P true (fun y => S.vf (Frm.Sig.Pub.key y)) (Frm.Con.Bad.resettable (Frm.Con.Bad.frost2 S b lam) P D uY)
      (Frm.Con.Bad.thrice S b lam i C m₁ m₂ m₃ m)
-/
#guard_msgs in #check Frm.Con.Bad.reset_forges
/-- info: 'Frm.Con.Bad.reset_forges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.reset_forges

-- Over a commutative ring K and a K-module X, three answers zₜ = d + ρₜe + cₜw on one nonce pair (d, e) determine w. If δ
-- inverts (ρ₂−ρ₁)(c₃−c₁) − (ρ₃−ρ₁)(c₂−c₁), then δ((ρ₃−ρ₂)z₁ + (ρ₁−ρ₃)z₂ + (ρ₂−ρ₁)z₃) = w.
/--
info: Frm.Con.Bad.three_answers {K X : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (d e w : X) {ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ δ : K}
  (h : δ * Frm.Con.Bad.det3 ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ = 1) :
  Frm.Con.Bad.solve3 δ ρ₁ ρ₂ ρ₃ (d + Frm.Mod.smul ρ₁ e + Frm.Mod.smul c₁ w) (d + Frm.Mod.smul ρ₂ e + Frm.Mod.smul c₂ w)
      (d + Frm.Mod.smul ρ₃ e + Frm.Mod.smul c₃ w) =
    w
-/
#guard_msgs in #check Frm.Con.Bad.three_answers
/-- info: 'Frm.Con.Bad.three_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.three_answers

-- Resets break FROST2. Take Schnorr over a finite field K with threshold |C|+1, corrupt set C, and Shamir shares of degree |C|
-- at distinct nonzero points. An extra adversary query clears an honest party's session on a slot but keeps its nonce pair. An
-- adversary running three sessions on one slot forges on an unapproved input with probability at least 1 − 2/|K|.
/--
info: Frm.Con.Bad.reset_schnorr {K Y In Pt : Type} [Lean.Grind.Field K] {pt : Pt → K} (hp : Frm.Con.Points pt)
  {cor : Pt → Bool} [Arith.FinT K] [Frm.Mod K Y] (g : Y) {C : List Pt} {i : Pt} (hn : (i :: C).Nodup)
  (hC : ∀ (j : Pt), cor j = true ↔ j ∈ C) {m₁ m₂ m₃ m : In} (n : [m₁, m₂, m₃, m].Nodup) :
  have S := Frm.Sig.schnorr (Skel.Dist.unif (Arith.univ K)) (Arith.univ K) id g fun y r m => Sum.inl (y, r, m);
  have b := fun y W m B => Sum.inr (y, W, m, B);
  have P := Frm.Con.tOf cor (C.length + 1);
  1 - 2 * (1 / ↑(Arith.card K)) ≤
    Frm.forge P true (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.Bad.resettable (Frm.Con.Bad.frost2 S b (Frm.Con.lagrange pt)) P
        (Frm.Con.linDeal S.gen S.φ S.uX (Frm.Con.powers pt) (List.range C.length) fun x => 1) (Arith.univ K))
      (Frm.Con.Bad.thrice S b (Frm.Con.lagrange pt) i C m₁ m₂ m₃ m)
-/
#guard_msgs in #check Frm.Con.Bad.reset_schnorr
/-- info: 'Frm.Con.Bad.reset_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.reset_schnorr

-- Over a commutative ring K and a K-module X, two answers k + c·w and k + c′·w on one nonce k determine w: if δ(c − c′) = 1,
-- then δ·((k + c·w) − (k + c′·w)) = w.
/--
info: Frm.Con.Bad.two_answers {K X : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (k w : X) {c c' δ : K}
  (h : δ * (c - c') = 1) : Frm.Mod.smul δ (k + Frm.Mod.smul c w + Frm.Mod.smul (-1) (k + Frm.Mod.smul c' w)) = w
-/
#guard_msgs in #check Frm.Con.Bad.two_answers
/-- info: 'Frm.Con.Bad.two_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Bad.two_answers

/-! ## Shares, tags and pads (Section 6) -/

-- With f + 1 or more corrupt parties, a Shamir dealer of degree f (pairwise differences of evaluation points invertible,
-- coefficient distribution of total probability 1) fails. Take a source that draws the secret uniformly from a list u of
-- distinct values, creates record 0 on an adversary call and shows the secret as public data. The MPC layer then realizes
-- F_open only with error at least 1 − 1/|u|.
/--
info: Frm.Mut.shamir_few_needed {Pt K L O : Type} [Lean.Grind.CommRing K] [Frm.Mod K O] {B : Frm.BoxPar Pt K O} {f : Nat}
  {pt inv : Pt → K} {bad : Nat → List Pt} {C : List Pt} (hC : C.Nodup) (hl : f + 1 ≤ C.length)
  (hc : ∀ (j : Pt), j ∈ C → B.cor j = true) (hd : ∀ (i j : Pt), i ≠ j → ∃ w, w * (pt i - pt j) = 1)
  {U : Skel.Dist (Nat → K)} (hU : U.mass = 1) (i : Pt) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat}
  (σ :
    Comp.Simu (Frm.Lss.EA Pt Pt L K O (Nat × Pt ⊕ Unit)) (Frm.Lss.EC Pt Pt L K O (Option (Pt → K) ⊕ Unit))
      (Frm.BN Pt L K O ⊕ Unit) (Frm.BD Pt L K O ⊕ Unit)) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt inv bad;
  Comp.Realizes δ (Frm.Lss.engine S B (Frm.Dl.dealerG S B.cor U (Frm.Mut.lateBorn Pt u))) σ
      ((Frm.box B).on (Frm.Mut.late Pt u)) →
    1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.shamir_few_needed
/-- info: 'Frm.Mut.shamir_few_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.shamir_few_needed

-- Messages under dealt tags are numbered for each sender, and the mask of a slot with a seed lies in the record that its first
-- step opens.
/--
info: Frm.Test.numberings :
  Frm.Tag.cnt [(1, 7), (2, 8), (1, 9)] 1 = 2 ∧
    Frm.Tag.nth [(1, 7), (2, 8), (1, 9)] 1 1 = some 7 ∧
      Frm.Tag.nth [(1, 7), (2, 8), (1, 9)] 2 0 = some 8 ∧
        Frm.Tag.nth [(1, 7), (2, 8), (1, 9)] 2 1 = none ∧
          ∀ {K Y : Type} [inst : Lean.Grind.CommRing K] [inst_1 : Frm.Mod K Y] (S : Frm.Sig.Sigma K K Y Unit Unit Unit)
            (x : Frm.Sum.GReq Unit (Frm.Lab Nat Unit) K K) (y : Y) (p q : Frm.Sig.Pub Unit Y),
            (Frm.Sum.seedPrg S).next x.r.lab.fst [Frm.Sig.Pub.key y, p, q] () [] =
              Frm.HP.ret (some fun x_1 => x_1 (Frm.Sum.seedRec x))
-/
#guard_msgs in #check Frm.Test.numberings
/-- info: 'Frm.Test.numberings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Test.numberings

/-! ## Shamir openings (Section 6) -/

-- For a dealable source, one committee, linear allowed maps, honest rows of each opening set recovering the value, and dealer
-- coins of total probability 1: every test's expectation on the fair opening resource (whole-set delivery, optional cap) is at
-- most that on the Shamir-type MPC layer over the ordinary dealer with the explicit relay.
/--
info: Frm.Lss.lss_serves_dealer {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} (hQ : S.Quorum B.cor B.Q) (hL : Frm.Lss.Linear K B)
  (cap : Option Nat) (Z : Frm.Src Pt Pb X A C) (N : Frm.Dl.Born Z.init Z.hon Z.adv) (hc : ∀ (i : Pt), S.com i = 0)
  {U : Skel.Dist (Nat → X)} (hU : U.mass = 1) :
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole cap).on Z) (Frm.Lss.relay S B.cor (fun i r x e => (i, r, e)) A C)
    (Frm.Lss.engine S B (Frm.Dl.dealerG S B.cor U N))
-/
#guard_msgs in #check Frm.Lss.lss_serves_dealer
/-- info: 'Frm.Lss.lss_serves_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.lss_serves_dealer

-- For every linear secret-sharing scheme, corruption map, quorum family and allowed-set test: if the source of shares does not
-- stop (its initial state and every honest or adversary call have total probability 1), then the MPC layer running the parties'
-- opening protocol over this source and an ideal tag channel does not stop, under any schedule. Nothing about returned values
-- is claimed.
/--
info: Frm.Dl.open_total {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (S : Frm.Lss.Par Pt R K)
  [Frm.Mod K O] (B : Frm.BoxPar Pt X O) {Y : Frm.Src Pt Pb (R → X) A C} (l : Frm.Answers Y) :
  Frm.Answers (Frm.Lss.engine S B Y)
-/
#guard_msgs in #check Frm.Dl.open_total
/-- info: 'Frm.Dl.open_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.open_total

-- With error 0 and a fixed relaying simulator, fair release on records Y (whole set W, Q W, any cap) realizes MAC-tagged Shamir
-- openings of degree f from the ordinary dealer, if coefficients, keys and tags are uniform over their types, points are
-- distinct and invertible, at most f parties are corrupt, Q-sets have at least 2f+1 members, allowed maps are linear, and
-- Q-requests pass.
/--
info: Frm.Tag.opens_serve {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {lam f : Nat}
  {all : List Pt} {uK : List F} {w : List (Fin lam → Pt → O)} {pt inv : Pt → F} {bad : List Pt} (B : Frm.BoxPar Pt X O)
  {u : List X} {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Tag.Full F all uK w)
  (hm : ∀ (x : X), x ∈ u) (few : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W)
  (hL : Frm.Lss.Linear F B) {V : Frm.Req Pt L X O → Prop} (hV : ∀ (r : Frm.Req Pt L X O), B.Q r.W → V r)
  (cap : Option Nat) :
  Comp.Realizes 0 ((Frm.Arr.fair B (fun W U => B.Q W ∧ U = W) cap).on Y)
    ((Frm.Lss.relay (Frm.Dl.sham f pt inv []) B.cor (fun i r x e => (i, r, e)) A C).comp
      (Frm.Tag.bring F (Frm.Tag.linear F lam Prod.fst Prod.snd) B.cor (Frm.Tag.openShape Pt Pt L X O) (Nat × Pt ⊕ A)
        (Option (Pt → X) ⊕ C)))
    (Frm.Tag.opens (Frm.Dl.sham f pt inv []) B all uK w V (Frm.Dl.ordinary f pt inv B.cor u Z))
-/
#guard_msgs in #check Frm.Tag.opens_serve
/-- info: 'Frm.Tag.opens_serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.opens_serve

-- The layer of Tag.rep_tags serves: with error 0 and a network that brings the tags, it does all that the fair resource for
-- openings does (whole sets, any cap), for linear maps, coins of total probability 1 and the sets of Dl.rep_serves.
/--
info: Frm.Tag.rep_tags_serve {Pt K Pb X O L : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {J f t : Nat}
  {sets : Nat → List Pt} {B : Frm.BoxPar Pt X O} (h : Frm.Dl.Covers J f sets t B.cor B.Q) (hL : Frm.Lss.Linear K B)
  {d : Skel.Dist X} (m : Nat) (hd : d.mass = 1) (gen : Skel.Dist X) (pub : X → Pb) (mk : List Pt → Pb)
  (cap : Option Nat) :
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole cap).on (Frm.Std.stdSrc gen pub (fun x => Skel.Dist.pure B.x0) mk 0))
    ((Frm.Lss.relay (Frm.Dl.rep K J sets) B.cor (fun i r x e => (i, r, e)) (Frm.Std.SA Pt) (Pb ⊕ Bool)).comp
      (Frm.Tag.bring (Fin (m + 1)) (Frm.Tag.whole (Frm.Lss.Msg Pt Nat L X O) m) B.cor (Frm.Tag.openShape Pt Nat L X O)
        (Nat × Pt ⊕ Frm.Std.SA Pt) (Option (Nat → X) ⊕ Pb ⊕ Bool)))
    (Frm.Tag.repOpens K L m J sets B d gen pub mk)
-/
#guard_msgs in #check Frm.Tag.rep_tags_serve
/-- info: 'Frm.Tag.rep_tags_serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.rep_tags_serve

-- Over a field with nonzero evaluation points, distinct within a committee, take degree-(deg c) Shamir openings with tags, on a
-- source whose records hold 0. A set W of one committee c has at least deg c+1 distinct members, at most deg c of them honest,
-- including the requester. The request is allowed and linear into a nontrivial module. Then every simulator realizing F_open
-- errs by at least 1.
/--
info: Frm.Lss.shamir_few {Pt L X O F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {com : Pt → Nat}
  {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt} {δ : Rat} {B : Frm.BoxPar Pt X O} (h0 : B.x0 = 0)
  (hu : ∀ (i : Pt), inv i * pt i = 1) (hd : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
  {r : Frm.Req Pt L X O} {c : Nat} (hn : r.W.Nodup) (hW : ∀ (j : Pt), j ∈ r.W → com j = c) (hl : deg c + 1 ≤ r.W.length)
  (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ r.W)
  (hc : B.cor i = false) (few : (List.filter (fun j => !B.cor j) r.W).length ≤ deg c)
  {τ :
    Comp.Simu (Frm.Lss.EA Pt Pt L X O (Frm.Lss.DN Pt X ⊕ Empty)) (Frm.Lss.EC Pt Pt L X O (Option (Pt → X) ⊕ Empty))
      (Frm.BN Pt L X O ⊕ Empty) (Frm.BD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Lss.engine (Frm.Lss.shamir com deg pt inv bad) B
        ((Frm.Lss.deal (Frm.Lss.shamir com deg pt inv bad) B.cor B.x0).on (Frm.Lss.const Pt B.x0)))
      τ ((Frm.box B).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Lss.shamir_few
/-- info: 'Frm.Lss.shamir_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_few

-- Over a field with nonzero evaluation points, distinct within a committee, take Shamir openings of degree at least 1 whose tag
-- checks always pass, on a source whose records hold 0. W lies in one committee and has more distinct members than the degree.
-- The requester is honest, whatever the corrupt set. The request is allowed and linear into a nontrivial module. Then every
-- simulator realizing F_open errs by at least 1.
/--
info: Frm.Lss.shamir_untagged {Pt L X O F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {com : Pt → Nat}
  {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt} {δ : Rat} {B : Frm.BoxPar Pt X O} (h0 : B.x0 = 0)
  (hu : ∀ (i : Pt), inv i * pt i = 1) (hd : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
  {r : Frm.Req Pt L X O} {c : Nat} (hn : r.W.Nodup) (hW : ∀ (j : Pt), j ∈ r.W → com j = c) (hl : deg c + 1 ≤ r.W.length)
  (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ r.W)
  (hc : B.cor i = false) (one : 1 ≤ deg c)
  {τ :
    Comp.Simu (Frm.Lss.EA Pt Pt L X O (Frm.Lss.DN Pt X ⊕ Empty)) (Frm.Lss.EC Pt Pt L X O (Option (Pt → X) ⊕ Empty))
      (Frm.BN Pt L X O ⊕ Empty) (Frm.BD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Lss.untagged (Frm.Lss.shamir com deg pt inv bad) B
        ((Frm.Lss.deal (Frm.Lss.shamir com deg pt inv bad) B.cor B.x0).on (Frm.Lss.const Pt B.x0)))
      τ ((Frm.box B).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Lss.shamir_untagged
/-- info: 'Frm.Lss.shamir_untagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_untagged

-- Over a field with nonzero evaluation points, distinct within a committee, take degree-(deg c) Shamir openings with tags that
-- omit the receiver's test of its own opening share, on a source whose records hold 0. Let W lie in one committee c with at
-- least deg c+1 distinct members, at most deg c+1 honest, including the requester. If the request is admissible and linear into
-- a nontrivial module, every simulator realizing F_open errs by at least 1.
/--
info: Frm.Lss.shamir_unowned {Pt L X O F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {com : Pt → Nat}
  {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt} {δ : Rat} {B : Frm.BoxPar Pt X O} (h0 : B.x0 = 0)
  (hu : ∀ (i : Pt), inv i * pt i = 1) (hd : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
  {r : Frm.Req Pt L X O} {c : Nat} (hn : r.W.Nodup) (hW : ∀ (j : Pt), j ∈ r.W → com j = c) (hl : deg c + 1 ≤ r.W.length)
  (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ r.W)
  (hc : B.cor i = false) (few : (List.filter (fun j => !B.cor j) r.W).length ≤ deg c + 1)
  {τ :
    Comp.Simu (Frm.Lss.EA Pt Pt L X O (Frm.Lss.DN Pt X ⊕ Empty)) (Frm.Lss.EC Pt Pt L X O (Option (Pt → X) ⊕ Empty))
      (Frm.BN Pt L X O ⊕ Empty) (Frm.BD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Lss.unowned (Frm.Lss.shamir com deg pt inv bad) B
        ((Frm.Lss.deal (Frm.Lss.shamir com deg pt inv bad) B.cor B.x0).on (Frm.Lss.const Pt B.x0)))
      τ ((Frm.box B).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Lss.shamir_unowned
/-- info: 'Frm.Lss.shamir_unowned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_unowned

-- Over a field with nonzero evaluation points distinct within a committee, let W in Q have at least deg c+1 distinct members,
-- all in one committee c of degree deg c, with at least one but at most deg c honest, and let O be nonzero. For an admissible
-- linear request reading no records, such as an echo, the Shamir MPC layer over any source that does not stop realizes F_open
-- only with error at least 1.
/--
info: Frm.Lss.few_echo {Pt F Pb L X O A C A' C' : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {com : Pt → Nat}
  {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt} {δ : Rat} {B : Frm.BoxPar Pt X O}
  (hu : ∀ (i : Pt), inv i * pt i = 1) (hd : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
  {r : Frm.Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {v : O}
  (hv : v ≠ 0) {i : Pt} (hc : B.cor i = false) {c : Nat} {Y : Frm.Src Pt Pb (Pt → X) A' C'} (hY : Y.init.mass = 1)
  {Z : Frm.Src Pt Pb X A C} (hn : r.W.Nodup) (hW : ∀ (j : Pt), j ∈ r.W → com j = c) (hl : deg c + 1 ≤ r.W.length)
  (hi : i ∈ r.W) (few : (List.filter (fun j => !B.cor j) r.W).length ≤ deg c)
  {τ : Comp.Simu (Frm.Lss.EA Pt Pt L X O A') (Frm.Lss.EC Pt Pt L X O C') (Frm.BN Pt L X O ⊕ A) (Frm.BD Pt L X O ⊕ C)}
  (h : Comp.Realizes δ (Frm.Lss.engine (Frm.Lss.shamir com deg pt inv bad) B Y) τ ((Frm.box B).on Z)) : 1 ≤ δ
-/
#guard_msgs in #check Frm.Lss.few_echo
/-- info: 'Frm.Lss.few_echo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.few_echo

/-! ## MAC openings (Section 6) -/

-- If the source answers every call with total probability 1 and is dealable, then MAC openings over degree-f Shamir sharing,
-- with the ordinary dealer, the tag channel and no delivery cap, do too. This assumes distinct nonzero points, each party
-- listed once, at most f corrupt, repetition-free allowed sets of size at least f+1, linear allowed maps, and uK, u listing F
-- and X once.
/--
info: Frm.Mac.openings_total {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {f : Nat} (lam : Nat)
  {pt : Pt → F} {B : Frm.BoxPar Pt X O} {all : List Pt} {uK : List F} {u : List X} {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Mac.Setting f pt B all uK u) (l : Frm.Answers Y) :
  Frm.Answers (Frm.Mac.openings f lam pt B all uK u Z L)
-/
#guard_msgs in #check Frm.Mac.openings_total
/-- info: 'Frm.Mac.openings_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.openings_total

-- With error 0, the resource for openings behind a network that delivers, on the source, realizes MAC openings over degree-f
-- Shamir sharing with the ordinary dealer, via the simulator relay built from the tag log and corrupt holdings. That resource
-- releases to all honest members of W, at most n releases in total. This assumes a dealable source and the setting of
-- openings_total.
/--
info: Frm.Mac.openings_serve {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {f : Nat} (lam : Nat)
  {pt : Pt → F} {B : Frm.BoxPar Pt X O} {all : List Pt} {uK : List F} {u : List X} {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Mac.Setting f pt B all uK u) (n : Nat) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => [];
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole (some n)).on Y)
    (Frm.Mac.relay S B.cor (Frm.Mac.fromHoldings S B.cor) fun a => Comp.inR (Comp.call a))
    (Frm.Mac.openings f lam pt B all uK u Z L)
-/
#guard_msgs in #check Frm.Mac.openings_serve
/-- info: 'Frm.Mac.openings_serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.openings_serve

-- For a finite field F, a finite F-module of values and nonzero, pairwise distinct points for f+1 parties, the setting of MAC
-- openings holds when parties 1,…,f are corrupt, only the full set of f+1 parties is allowed, and the allowed openings are the
-- F-linear maps reading the named records.
/--
info: Frm.Dl.mac_setting {F X O : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] [Arith.FinT F] [Arith.FinT X]
  {f : Nat} {pt : Fin (f + 1) → F} (nz : ∀ (i : Fin (f + 1)), pt i ≠ 0)
  (inj : ∀ (i j : Fin (f + 1)), i ≠ j → pt i ≠ pt j) :
  Frm.Mac.Setting f pt (Frm.Ev.linBox F (fun j => decide (j ≠ 0)) (fun x => x = List.finRange (f + 1)) 0)
    (List.finRange (f + 1)) (Arith.univ F) (Arith.univ X)
-/
#guard_msgs in #check Frm.Dl.mac_setting
/-- info: 'Frm.Dl.mac_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.mac_setting

-- Take the setting of openings_total, a source that does not stop, and an allowed request on no records whose allowed set W has
-- f+1 members, one honest and one corrupt. Let O have a nonzero element and n ≤ |F|^λ. Then against distinguishers making at
-- most n deliveries, any simulator for MAC openings against F_open has error at least n|F|^(−λ).
/--
info: Frm.Mac.openings_exact {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {f lam n : Nat}
  {pt : Pt → F} {B : Frm.BoxPar Pt X O} {all : List Pt} {uK : List F} {u : List X} (s : Frm.Mac.Setting f pt B all uK u)
  {Y : Frm.Src Pt Pb X A C} (hY : Y.init.mass = 1) (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {r : Frm.Req Pt L X O}
  (hG : r.G = []) (hl : r.W.length = f + 1) (hq : B.Q r.W) (ha : B.adm r.G r.fn) {v : O} (hv : v ≠ 0) {i j : Pt}
  (mi : i ∈ r.W) (ci : B.cor i = false) (mj : j ∈ r.W) (cj : B.cor j = true) (hn : n ≤ uK.length ^ lam) {δ : Rat}
  {τ :
    Comp.Simu (Frm.Mac.EA Pt Pt L X O (Nat × Pt ⊕ A)) (Frm.Mac.EC Pt Pt L X O (Frm.Mac.Peek Pt Pt F X ⊕ C))
      (Frm.BN Pt L X O ⊕ A) (Frm.BD Pt L X O ⊕ C)}
  (h : Comp.LeB Frm.Mac.deliveries n δ (Frm.Mac.openings f lam pt B all uK u Z L) (τ.on ((Frm.box B).on Y))) :
  ↑n * (↑uK.length)⁻¹ ^ lam ≤ δ
-/
#guard_msgs in #check Frm.Mac.openings_exact
/-- info: 'Frm.Mac.openings_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.openings_exact

-- With tags that authenticate no sender, MAC openings on the dealer, with keys of total probability 1 and any deals, over a
-- dealable source that does not stop, with n ≥ 1 deliveries, realize F_open on that source only with error at least 1 for any
-- simulator, whenever an echo is allowed for an honest member and W has a second honest member.
/--
info: Frm.Mac.tags_needed_dealer {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} {lam n : Nat} {Ω : Skel.Dist (Frm.Mac.Keys Pt K)} (hΩ : Ω.mass = 1)
  (D : Skel.Dist (Frm.Mac.Deal Pt R X)) {Y : Frm.Src Pt Pb X A C} (hY : Y.init.mass = 1)
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (hn : 1 ≤ n) {r : Frm.Req Pt L X O} (hG : r.G = []) {i j : Pt}
  (ok : Frm.Lss.May K B r [i]) (m : j ∈ r.W) (c : B.cor j = false) (ne : j ≠ i) {δ : Rat}
  {τ :
    Comp.Simu (Frm.Mac.EA Pt R L X O (Nat × Pt ⊕ A)) (Frm.Mac.EC Pt R L X O (Frm.Mac.Peek Pt R K X ⊕ C))
      (Frm.BN Pt L X O ⊕ A) (Frm.BD Pt L X O ⊕ C)}
  (h : Comp.Realizes δ (Frm.Mac.untagged S B lam n (Frm.Mac.dealer S B.cor Ω D Z)) τ ((Frm.box B).on Y)) : 1 ≤ δ
-/
#guard_msgs in #check Frm.Mac.tags_needed_dealer
/-- info: 'Frm.Mac.tags_needed_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.tags_needed_dealer

-- For a request whose set W is in Q and whose map fn on its records is allowed, reads only those records and is linear over the
-- field F, the honest members of any list V ⊆ W form a list of parties allowed to make this request. This is a bookkeeping
-- lemma with no system, simulator or bound.
/--
info: Frm.Lss.may_hon {Pt F L X O : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {B : Frm.BoxPar Pt X O}
  {r : Frm.Req Pt L X O} (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {V : List Pt} (hs : V ⊆ r.W) :
  Frm.Lss.May F B r (List.filter (fun j => !B.cor j) V)
-/
#guard_msgs in #check Frm.Lss.may_hon
/-- info: 'Frm.Lss.may_hon' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Lss.may_hon

/-! ## Plain sums (Section 6) -/

-- With linear maps, every party in committee 0, and sum sets that are unconditional, free of repeats and recovered by
-- coefficients co, plain sums under pairwise pads, on a dealer with any coins of total probability 1 over a dealable source,
-- let the adversary compute each sum once all honest members asked, with error 0. This is not a secrecy claim.
/--
info: Frm.Sum.padPair_serves_dealer {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {d : Skel.Dist O} {S : Frm.Lss.Par Pt R K} {co : List Pt → Pt × R → K} {B : Frm.BoxPar Pt X O}
  {Q' : Frm.Sum.GReq Pt L X O → Prop} (hd : d.mass = 1) (hL : Frm.Lss.Linear K B) {Z : Frm.Src Pt Pb X A C}
  (T : Frm.Dl.Born Z.init Z.hon Z.adv) (hc : ∀ (i : Pt), S.com i = 0) (hQ' : Frm.Sum.SumSets S co Q')
  (γ : Frm.Sum.GReq Pt L X O → Nat) {U₀ : Skel.Dist (Nat → X)} (hU : U₀.mass = 1) :
  Comp.Realizes 0 ((Frm.Arr.fairSum B Q' γ).on Z) (Frm.Sum.padAdder K S co B.cor (Frm.Sum.corPads K B.cor) A C)
    (Frm.Sum.padEnginePair S co B Q' d (Frm.Dl.dealerG S B.cor U₀ T))
-/
#guard_msgs in #check Frm.Sum.padPair_serves_dealer
/-- info: 'Frm.Sum.padPair_serves_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.padPair_serves_dealer

-- Over a field with distinct invertible points, take degree-f Shamir shares from the ordinary dealer with coefficients uniform
-- on a nonempty list, exactly f corrupt parties, and the plain sum allowed on a set of at least f+1 distinct parties with two
-- honest members. With all pads 0, sums realize F_sum on a late value uniform on a repetition-free list u only with error at
-- least 1 − 1/|u|.
/--
info: Frm.Mut.pads_needed_dealer {Pt K L : Type} [Lean.Grind.Field K] {Q' : Frm.Sum.GReq Pt L K K → Prop} {u : List K}
  {lab : L} {W : List Pt} {f : Nat} {pt inv : Pt → K} {bad : List Pt} {B : Frm.BoxPar Pt K K}
  (h : Frm.Dl.Few f pt inv bad B.cor) (hn : bad.Nodup) (hf : bad.length = f) (hc : ∀ (j : Pt), j ∈ bad → B.cor j = true)
  (hW : Frm.Dl.Big (f + 1) W) {a b : Pt} (ha : a ∈ W ∧ B.cor a = false) (hb : b ∈ W ∧ B.cor b = false) (ne : a ≠ b)
  {w : List K} (hw : w ≠ []) (hu : u.Nodup) (hu' : u ≠ []) (hq : Q' (Frm.Mut.plainSum lab W))
  (adm : B.adm [0] fun v => v 0) {δ : Rat}
  (σ :
    Comp.Simu
      ((Frm.Lss.Dlv Pt Pt L K K ⊕ Pt × Frm.Sum.GReq Pt L K K) ⊕ ((Nat × Pt ⊕ Unit) ⊕ Unit) ⊕ Frm.Sum.Naming Pt L K K)
      ((Bool ⊕ Option K) ⊕ ((Option (Pt → K) ⊕ Unit) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L K K)) ⊕ Unit)
      ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Unit) ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Unit))
  (r :
    Comp.Realizes δ
      (Frm.Sum.padEngineAll (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B Q' (Skel.Dist.pure 0)
        (Frm.Dl.ordinary f pt inv B.cor w (Frm.Mut.lateBorn Pt u)))
      σ ((Frm.Sum.gbox B Q').on (Frm.Mut.late Pt u))) :
  1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.pads_needed_dealer
/-- info: 'Frm.Mut.pads_needed_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.pads_needed_dealer

-- Over a field with distinct invertible points, take degree-f Shamir shares from the ordinary dealer, exactly f corrupt
-- parties, and plain and zero sums allowed on a set of at least f+1 distinct parties with two honest members. With
-- shift-invariant pads of total probability 1 that repeat across requests, sums realize F_sum on a late value uniform on a
-- repetition-free list u only with error at least 1 − 1/|u|.
/--
info: Frm.Mut.pad_once_needed_dealer {Pt K L : Type} [Lean.Grind.Field K] {Q' : Frm.Sum.GReq Pt L K K → Prop} {u : List K}
  {lab : L} {W : List Pt} {f : Nat} {pt inv : Pt → K} {bad : List Pt} {B : Frm.BoxPar Pt K K}
  (h : Frm.Dl.Few f pt inv bad B.cor) (hn : bad.Nodup) (hf : bad.length = f) (hc : ∀ (j : Pt), j ∈ bad → B.cor j = true)
  (hW : Frm.Dl.Big (f + 1) W) {a b : Pt} (ha : a ∈ W ∧ B.cor a = false) (hb : b ∈ W ∧ B.cor b = false) (ne : a ≠ b)
  {w : List K} (hw : w ≠ []) (hu : u.Nodup) (hu' : u ≠ []) {d : Skel.Dist K} (hd : Frm.Sum.Flat K d)
  (hq : Q' (Frm.Mut.plainSum lab W) ∧ Q' (Frm.Mut.zeroSum lab W))
  (adm : (B.adm [0] fun v => v 0) ∧ B.adm [0] fun x => 0) {δ : Rat}
  (σ :
    Comp.Simu
      ((Frm.Lss.Dlv Pt Pt L K K ⊕ Pt × Frm.Sum.GReq Pt L K K) ⊕ ((Nat × Pt ⊕ Unit) ⊕ Unit) ⊕ Frm.Sum.Naming Pt L K K)
      ((Bool ⊕ Option K) ⊕ ((Option (Pt → K) ⊕ Unit) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L K K)) ⊕ Unit)
      ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Unit) ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Unit))
  (r :
    Comp.Realizes δ
      ((Frm.Sum.summers (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B Q').on
        ((Comp.Res.par (Frm.Dl.ordinary f pt inv B.cor w (Frm.Mut.lateBorn Pt u))
              (Frm.Lss.tags B.cor (Frm.Lss.Msg Pt Pt L K K))).par
          (Frm.Mut.samePads B.cor d (Frm.Mut.plainSum lab W))))
      σ ((Frm.Sum.gbox B Q').on (Frm.Mut.late Pt u))) :
  1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.pad_once_needed_dealer
/-- info: 'Frm.Mut.pad_once_needed_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.pad_once_needed_dealer

-- Let the source hold a value uniform on a repetition-free nonempty list u. Take an allowed request with an honest member that
-- outputs record 0 and whose claims hold for every value. Then F_sum without its network interface realizes F_sum with error 0.
-- The resource with fair output realizes this muted F_sum only with error at least 1 − 1/|u|.
/--
info: Frm.Mut.mute_fails {Pt K L : Type} (B : Frm.BoxPar Pt K K) (Q' : Frm.Sum.GReq Pt L K K → Prop)
  (γ : Frm.Sum.GReq Pt L K K → Nat) (r : Frm.Sum.GReq Pt L K K) (hG : r.r.G = [0]) (hf : r.r.fn = fun v => v 0)
  (hc : r.gate = true → ∀ (v : Nat → K), Frm.Sum.Holds r.chk v) (hq : Q' r ∧ Frm.Sum.GReq.Ok B r) {i : Pt}
  (hi : i ∈ r.r.W ∧ B.cor i = false) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
  Comp.Realizes 0 (Frm.Mut.mute B Q' (Frm.Mut.secret Pt u))
      (Frm.Mut.toSrc (Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) (Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) Empty Empty)
      ((Frm.Sum.gbox B Q').on (Frm.Mut.secret Pt u)) ∧
    ∀ (net : Comp.Simu (Frm.Sum.GReq Pt L K K ⊕ Empty) (K ⊕ Empty) Empty Empty) (δ : Rat),
      Comp.Realizes δ ((Frm.Arr.fairSum B Q' γ).on (Frm.Mut.secret Pt u)) net
          (Frm.Mut.mute B Q' (Frm.Mut.secret Pt u)) →
        1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.mute_fails
/-- info: 'Frm.Mut.mute_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.mute_fails

/-! ## Sums with a product (Section 6) -/

-- Take the ordinary dealer of degree f with uniform coefficients over all of X, invertible differences of points, a dealable
-- source, and pads of total probability 1 summing to zero. Then the resource for sums with fair release realizes, with error 0
-- via the adder, honest product-recovery shares plus pads, for unconditional requests of a linear map plus one product among at
-- least 2f+1 distinct parties.
/--
info: Frm.Dl.quad_serves {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {cor : Pt → Bool} (dif : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) {u : List X}
  (hm : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (Q' : Frm.Sum.GReq Pt L X O → Prop) (x0 : X)
  (hQ' :
    ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.gate = false ∧ Frm.Sum.Quad K x.r.G x.r.fn ∧ Frm.Dl.Big (2 * f + 1) x.r.W)
  {d : Skel.Dist O} (hd : d.mass = 1) :
  Comp.Realizes 0
    ((Frm.Arr.fairSum { cor := cor, Q := fun x => False, adm := fun x x_1 => True, x0 := x0 } Q' fun x => 0).on Y)
    (Frm.Sum.quadAdder K cor (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv [])))
      (fun x => Skel.Prog.ret 0) A C)
    (Frm.Sum.quadEngineAll K (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))) cor Q' d
      (Frm.Dl.ordinary f pt inv cor u Z))
-/
#guard_msgs in #check Frm.Dl.quad_serves
/-- info: 'Frm.Dl.quad_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.quad_serves

-- Over a finite field K, take degree-f Shamir shares from the ordinary dealer, exactly f corrupt parties, and W of at least f+1
-- parties with at most f honest. Local products of shares, weighted for degree f and padded uniformly, do not realize the sum
-- resource for v₀·v₁: on a source publishing uniform x and holding records x and 0, every simulator errs by at least 1 − 2/|K|.
/--
info: Frm.Mut.mult_needed_dealer {Pt K L : Type} [Lean.Grind.Field K] {cor : Pt → Bool} {W : List Pt} {f : Nat}
  {pt inv : Pt → K} {C : List Pt} {u : List K} (h : Frm.Dl.Few f pt inv C cor) (hC : C.Nodup) (hf : C.length = f)
  (hc : ∀ (j : Pt), j ∈ C → cor j = true) (hW : W.Nodup) (hl : f + 1 ≤ W.length)
  (hh : (List.filter (fun i => !cor i) W).length ≤ f) (hn : u.Nodup) (hu : ∀ (x : K), x ∈ u) (lab : L) {δ : Rat}
  (τ :
    Comp.Simu (Pt × Frm.Sum.GReq Pt L K K ⊕ (Nat × Pt ⊕ Nat) ⊕ Frm.Sum.Naming Pt L K K)
      (Option K ⊕ (Option (Pt → K) ⊕ Unit) ⊕ Unit) ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Nat)
      ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Unit)) :
  Comp.Realizes δ
      (Frm.Sum.quadEngineAll K (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv []))) cor
        (fun x => x = Frm.Mut.prodSum lab W) (Skel.Dist.unif u)
        (Frm.Dl.ordinary f pt inv cor u (Frm.Mut.madeBorn Pt u)))
      τ ((Frm.Sum.qbox cor 0 fun x => x = Frm.Mut.prodSum lab W).on (Frm.Mut.made Pt u)) →
    1 - 2 * (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.mult_needed_dealer
/-- info: 'Frm.Mut.mult_needed_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.mult_needed_dealer

-- For every field K, label and party list, the request for a sum with a product that reads records 0 and 1 and opens v₀·v₁,
-- with no claims and no condition, has an admissible quadratic form: a K-linear map of records 0 and 1 plus a bilinear map
-- applied to two of them. This is a well-formedness fact, with no adversary or bound.
/--
info: Frm.Mut.prodSum_quad {Pt K L : Type} [Lean.Grind.Field K] (lab : L) (W : List Pt) :
  Frm.Sum.Quad K (Frm.Mut.prodSum lab W).r.G (Frm.Mut.prodSum lab W).r.fn
-/
#guard_msgs in #check Frm.Mut.prodSum_quad
/-- info: 'Frm.Mut.prodSum_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.prodSum_quad

/-! ## Verified sums (Section 6) -/

-- Suppose a dealable source answers every call with total probability 1. Then verified sums over a field on the ordinary
-- dealer, built from Shamir shares, MACs, pairwise pads and tags with no cap on deliveries, answer every honest and adversary
-- call with total probability 1, in any order. This says nothing about correctness.
/--
info: Frm.Mac.Vs.vsums_total {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {lam N : Nat}
  (f : Nat) (pt inv : Pt → F) (B : Frm.BoxPar Pt X O) (U : Frm.Mac.Vs.Lists Pt F X O lam N) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (l : Frm.Answers Y) : Frm.Answers (Frm.Mac.Vs.vsums f pt inv B U Z L)
-/
#guard_msgs in #check Frm.Mac.Vs.vsums_total
/-- info: 'Frm.Mac.Vs.vsums_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsums_total

-- Assume every allowed set has at least f+1 distinct parties, differences of evaluation points are invertible and maps are
-- linear, with no bound on corruptions. Then uncapped verified sums on the ordinary dealer reproduce exactly, with error 0,
-- every run of the resource that delivers a request's value to all honest members of its set, only once all opened it with some
-- member honest, within n deliveries in total.
/--
info: Frm.Mac.Vs.vsums_serve {Pt F Pb L X O A C : Type} {lam N : Nat} {B : Frm.BoxPar Pt X O} [Lean.Grind.Field F]
  [Frm.Mod F X] [Frm.Mod F O] {f : Nat} {pt inv : Pt → F} (hu : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (U : Frm.Mac.Vs.Lists Pt F X O lam N) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (hL : Frm.Lss.Linear F B) (n : Nat) :
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole (some n)).on Y)
    ((Frm.Mac.Vs.relay B.cor).comp
      (((Frm.Mac.Vs.pairAdder L O lam f pt inv B.cor A C).left Unit (List (Pt × Frm.Req Pt L X O))).right
        (Frm.Mac.Vs.VQ Pt L X O lam) (Frm.Mac.Vs.VA F X lam)))
    (Frm.Mac.Vs.vsums f pt inv B U Z L)
-/
#guard_msgs in #check Frm.Mac.Vs.vsums_serve
/-- info: 'Frm.Mac.Vs.vsums_serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsums_serve

-- If a field F, a set X and an F-module O with a nonzero element are finite and listed completely without repeats, then for
-- every n, λ and N the complete enumerations assumed by the theorems on verified sums and on tags exist for n+1 points, with
-- the given list of F. No bound relating |F| to n is required or implied.
/--
info: Frm.Dl.lists_exist {F X O : Type} [Lean.Grind.Field F] [Frm.Mod F O] {uK : List F} {uX : List X} {uO : List O}
  (hK : Frm.Arr.Lists uK) (hX : Frm.Arr.Lists uX) (hO : Frm.Arr.Lists uO) {v : O} (hv : v ≠ 0) (n lam N : Nat) :
  (∃ U, U.fld = uK ∧ ∃ w, Frm.Tag.Full F U.pts U.fld w) ∧ ∃ w, Frm.Tag.Full F (List.finRange (n + 1)) uK w
-/
#guard_msgs in #check Frm.Dl.lists_exist
/-- info: 'Frm.Dl.lists_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.lists_exist

-- If tags are dropped, so every check passes, verified sums on shares and pads realize the resource for verified sums on a
-- constant source with no error below 1, for any simulator. This assumes an allowed set with two distinct honest members, a
-- linear admissible map reading no records, key laws of total probability 1, and a delivery cap of at least 1.
/--
info: Frm.Mac.Vs.vsum_untagged {Pt Rw K L X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {lam : Nat}
  {B : Frm.BoxPar Pt X O} (S : Frm.Lss.Par Pt Rw K) (co : List Pt → Pt × Rw → K)
  (d : Skel.Dist (Frm.Mac.Vs.Au Pt lam O)) {r : Frm.Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W) (ha : B.adm r.G r.fn)
  (hr : Frm.Lin K r.G r.fn) {i j : Pt} (mi : i ∈ r.W) (ci : B.cor i = false) (mj : j ∈ r.W) (cj : B.cor j = false)
  (ne : j ≠ i) {n : Nat} (hn : 1 ≤ n) {a0 : Frm.Mac.Vs.Al Pt K} {Ω : Skel.Dist (Frm.Mac.Vs.Al Pt K)} (hΩ : Ω.mass = 1)
  {D : Skel.Dist (Frm.Mac.Vs.Be Pt X lam)} (hD : D.mass = 1) {δ : Rat}
  {τ :
    Comp.Simu
      (Frm.Mac.Vs.VQ Pt L X O lam ⊕
        ((Frm.Lss.Dlv Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O) ⊕
              Pt × Frm.Sum.GReq Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Frm.Lss.DN Pt (Frm.Mac.Vs.Au Pt lam X) ⊕ Empty) ⊕ Unit) ⊕
              Frm.Sum.Naming Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
          Unit)
      (Frm.Mac.Vs.VA K X lam ⊕
        ((Bool ⊕ Option (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Option (Rw → Frm.Mac.Vs.Au Pt lam X) ⊕ Empty) ⊕
                List (Pt × Frm.Lss.Msg Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O))) ⊕
              Unit) ⊕
          List (Pt × Frm.Req Pt L X O))
      (Frm.Ad.VN Pt L X O ⊕ Empty) (Frm.Ad.VD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ (Frm.Mac.Vs.untagged B n a0 Ω D (Frm.Mac.Vs.belowAll S co B d (Frm.Lss.const Pt B.x0))) τ
      ((Frm.Ad.vbox B).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Mac.Vs.vsum_untagged
/-- info: 'Frm.Mac.Vs.vsum_untagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsum_untagged

-- For MAC-checked sums over a constant source, take honest keys uniform over a repetition-free u in each of λ coordinates,
-- fixed corrupt keys, at most n deliveries, and an allowed linear request on no records with an honest member of W. If O has a
-- nonzero value, every simulator for verified sums errs by at least k·|u|^(−λ), for all k ≤ min(n, |u|^λ).
/--
info: Frm.Mac.Vs.vsum_attained {Pt Rw K L X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {lam : Nat}
  {B : Frm.BoxPar Pt X O} (S : Frm.Lss.Par Pt Rw K) (co : List Pt → Pt × Rw → K)
  (d : Skel.Dist (Frm.Mac.Vs.Au Pt lam O)) {r : Frm.Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W) (ha : B.adm r.G r.fn)
  (hr : Frm.Lin K r.G r.fn) {i : Pt} (mi : i ∈ r.W) (ci : B.cor i = false) {v : O} (hv : v ≠ 0) {all : List Pt}
  (hall : all.Nodup) (hm : ∀ (i : Pt), i ∈ all) {u : List K} (hu : u.Nodup) (hu' : u ≠ []) {n k : Nat} (hk : k ≤ n)
  (hk' : k ≤ u.length ^ lam) {a0 : Frm.Mac.Vs.Al Pt K} {D : Skel.Dist (Frm.Mac.Vs.Be Pt X lam)} (hD : D.mass = 1)
  {δ : Rat}
  {τ :
    Comp.Simu
      (Frm.Mac.Vs.VQ Pt L X O lam ⊕
        ((Frm.Lss.Dlv Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O) ⊕
              Pt × Frm.Sum.GReq Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Frm.Lss.DN Pt (Frm.Mac.Vs.Au Pt lam X) ⊕ Empty) ⊕ Unit) ⊕
              Frm.Sum.Naming Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
          Unit)
      (Frm.Mac.Vs.VA K X lam ⊕
        ((Bool ⊕ Option (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Option (Rw → Frm.Mac.Vs.Au Pt lam X) ⊕ Empty) ⊕
                List (Pt × Frm.Lss.Msg Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O))) ⊕
              Unit) ⊕
          List (Pt × Frm.Req Pt L X O))
      (Frm.Ad.VN Pt L X O ⊕ Empty) (Frm.Ad.VD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Mac.Vs.engine B n a0 (Frm.Mac.Vs.alLaw all u lam) D (Frm.Mac.Vs.belowAll S co B d (Frm.Lss.const Pt B.x0))) τ
      ((Frm.Ad.vbox B).on (Frm.Lss.const Pt B.x0))) :
  ↑k * (↑u.length)⁻¹ ^ lam ≤ δ
-/
#guard_msgs in #check Frm.Mac.Vs.vsum_attained
/-- info: 'Frm.Mac.Vs.vsum_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsum_attained

/-! ## Conditional sums (Section 6) -/

-- For dealable records, the one-time release of F_sum realizes with error 0 the MPC layer for conditional sums with pairwise
-- pads over masked dealt shares; the simulator sums honest messages, corrupt shares and pads. Assumes one committee,
-- product-recovering coefficients, linear allowed functions, no plain openings, bilinear mask products, masks covering claims,
-- one W per mask record, lossless distributions.
/--
info: Frm.Sum.gatePair_serves_dealer {Pt R K Pb L X M U O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {d : Skel.Dist O} {S : Frm.Lss.Par Pt R K} {co : List Pt → Pt × R → K} {B : Frm.BoxPar Pt X O}
  {Q' : Frm.Sum.GReq Pt L X O → Prop} (hd : d.mass = 1) (hL : Frm.Lss.Linear K B) {Z : Frm.Src Pt Pb X A C}
  (T : Frm.Dl.Born Z.init Z.hon Z.adv) (hc : ∀ (i : Pt), S.com i = 0) [Frm.Mod K M] {D : Skel.Dist U}
  {V : Frm.Sum.Cover K U M D d} {γ : Frm.Sum.GReq Pt L X O → Nat} (hD : D.mass = 1) (hQ : ∀ (W : List Pt), ¬B.Q W)
  (hV : Frm.Sum.Bilinear V) (hC : Frm.Sum.Covered V γ Q') (hM : Frm.Sum.MultSets S co Q') {U₁ : Skel.Dist (Nat → X × M)}
  (hU : U₁.mass = 1) :
  Comp.Realizes 0 ((Frm.Arr.fairSum B Q' γ).on Z)
    ((Frm.Sum.lower V γ A C).comp
      ((Frm.Sum.quadAdder K B.cor (Frm.Sum.locP S co) (Frm.Sum.corPads K B.cor) A C).right Empty Empty))
    (Frm.Sum.gateEnginePair V γ S co B Q'
      (Frm.Dl.dealerG S B.cor U₁ (Frm.Dl.maskBorn Z T D fun w g x => (x, V.cov w g))))
-/
#guard_msgs in #check Frm.Sum.gatePair_serves_dealer
/-- info: 'Frm.Sum.gatePair_serves_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gatePair_serves_dealer

-- Small example over a field F with l ≥ 1 and y ∈ F^l: a conditional request among parties {0,1,2} with f = 1 opens record 0,
-- reads records {0,1}, and carries the claim ‘record 1 = y’. It meets the set conditions (3 = 2f+1 distinct parties, one claim,
-- conditional record 1 < 2) and both maps are linear. The claim holds for some record values and fails for others.
/--
info: Frm.Dl.vec_admits {F : Type} [Lean.Grind.Field F] {l : Nat} (c : Fin l) (y : Fin l → F) :
  have x :=
    { r := { lab := (), W := [0, 1, 2], G := [0, 1], fn := fun v => v 0 }, chk := [(fun v => v 1, y)], gate := true };
  Frm.Sum.VecSets 1 2 1 (fun x => 1) (fun x => [0, 1, 2]) x ∧
    Frm.Sum.GReq.Ok { cor := fun x => decide (x = 2), Q := fun x => False, adm := Frm.Lin F, x0 := fun x => 0 } x ∧
      (∃ v, Frm.Sum.Holds x.chk v) ∧ ∃ v, ¬Frm.Sum.Holds x.chk v
-/
#guard_msgs in #check Frm.Dl.vec_admits
/-- info: 'Frm.Dl.vec_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.vec_admits

-- Take degree-f Shamir shares at distinct nonzero points, at most f corrupt parties, a set W of at least 2f+1 distinct parties
-- and a uniform secret in a finite field K. Allow only two conditional sums on W with false claims 0 = 1 and 0 = y (y ∉ {0,1})
-- sharing one mask. Then the layer realizes F_sum with error 0. If parties forget used masks, every simulator errs by at least
-- 1 − 1/|K|.
/--
info: Frm.Mut.shamir_once {Pt K L : Type} [Lean.Grind.Field K] {f N n : Nat} {pt : Pt → K} {bad W : List Pt} {cor : Pt → Bool}
  (p0 : ∀ (i : Pt), pt i ≠ 0) (pd : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) (few : bad.length ≤ f)
  (hc : ∀ (j : Pt), cor j = true → j ∈ bad) (hW : W.Nodup) (hl : 2 * f + 1 ≤ W.length) (hN : 0 < N) (hn' : 0 < n)
  {D : Skel.Dist (Frm.Sum.Covers K N n)} (hD : Frm.Sum.Flat K D) {u : List K} (hn : u.Nodup) (hu : ∀ (x : K), x ∈ u)
  {y : K} (h0 : y ≠ 0) (h1 : y ≠ 1) (lab : L) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => bad;
  have V := Frm.Sum.fieldCover hD (Skel.Dist.unif u);
  have B := { cor := cor, Q := fun x => False, adm := Frm.Lin K, x0 := 0 };
  have Q' := fun r => r = Frm.Mut.claimSum lab W 1 ∨ r = Frm.Mut.claimSum lab W y;
  have E :=
    Frm.Sum.quadEngineAll K (Frm.Sum.locP S (Frm.Sum.coM S)) B.cor (Frm.Sum.Below V (fun x => 0) B Q')
      (Skel.Dist.unif u) ((Frm.Lss.deal S B.cor (B.x0, V.m0)).on (Frm.Sum.covered V (Frm.Mut.secret Pt u)));
  Comp.Realizes 0 ((Frm.Sum.gater V (fun x => 0) B Q').on E)
      (Frm.Sum.gateSimAll V (fun x => 0) S (Frm.Sum.coM S) B.cor Empty Empty)
      ((Frm.Sum.gbox B Q').on (Frm.Mut.secret Pt u)) ∧
    ∀ (δ : Rat)
      (τ :
        Comp.Simu
          (Empty ⊕
            Pt × Frm.Sum.GReq Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K ⊕
              (Frm.Lss.DN Pt (K × (Nat → K)) ⊕ Empty) ⊕
                Frm.Sum.Naming Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K)
          (Empty ⊕ Option K ⊕ (Option (Pt → K × (Nat → K)) ⊕ Empty) ⊕ Unit)
          ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Empty) ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Empty)),
      Comp.Realizes δ ((Frm.Mut.forgetful V (fun x => 0) B Q').on E) τ ((Frm.Sum.gbox B Q').on (Frm.Mut.secret Pt u)) →
        1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.shamir_once
/-- info: 'Frm.Mut.shamir_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.shamir_once

-- Consider the layer for conditional sums over dealt shares of a secret uniform on a list u of distinct values, with flat pads
-- and mask law, linear maps, hiding shares, a bilinear mask and multiplicative sets. Suppose conditional sums with false claims
-- 0 = 1 on W and 0 = y on W′ (y ∉ {0,1}) share one mask, and W and W′ have no common honest member. Then every simulator errs
-- by at least 1 − 1/|u|.
/--
info: Frm.Mut.layer_set_needed {Pt R K L : Type} [Lean.Grind.Field K] {M U : Type} [Frm.Mod K M] {D : Skel.Dist U}
  {d : Skel.Dist K} (V : Frm.Sum.Cover K U M D d) (γ : Frm.Sum.GReq Pt L K K → Nat) (B : Frm.BoxPar Pt K K)
  (Q' : Frm.Sum.GReq Pt L K K → Prop) (S : Frm.Lss.Par Pt R K) (co : List Pt → Pt × R → K) {lab lab' : L}
  {W W' : List Pt} {y : K} (hD : D.mass = 1) (hd : Frm.Sum.Flat K d) (hL : Frm.Lss.Linear K B) (hS : S.Hides B.cor)
  (hV : Frm.Sum.Bilinear V)
  (hC :
    ∀ (x : Frm.Sum.GReq Pt L K K),
      Q' x → x.gate = true → γ x ∈ x.r.G ∧ ∀ (v : Nat → K), V.fit (γ x) (Frm.Sum.errs K x v))
  (hM : Frm.Sum.MultSets S co Q') (q : Q' (Frm.Mut.claimSum lab W 1)) (q' : Q' (Frm.Mut.claimSum lab' W' y))
  (hb : (B.adm [0] fun v => v 0) ∧ B.adm [0] fun x => 0) {i i' : Pt} (hi : i ∈ W ∧ B.cor i = false)
  (hi' : i' ∈ W' ∧ B.cor i' = false) (hW : ∀ (j : Pt), j ∈ W → j ∈ W' → B.cor j = true) (h0 : y ≠ 0) (h1 : y ≠ 1)
  {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat}
  (τ :
    Comp.Simu
      (Empty ⊕
        Pt × Frm.Sum.GReq Pt (Frm.Sum.GReq Pt L K K × Bool) (K × M) K ⊕
          (Frm.Lss.DN Pt (K × M) ⊕ Empty) ⊕ Frm.Sum.Naming Pt (Frm.Sum.GReq Pt L K K × Bool) (K × M) K)
      (Empty ⊕ Option K ⊕ (Option (R → K × M) ⊕ Empty) ⊕ Unit) ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Empty)
      ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Empty))
  (h :
    Comp.Realizes δ
      (Frm.Sum.gateEngineAll V γ S co B Q'
        ((Frm.Lss.deal S B.cor (B.x0, V.m0)).on (Frm.Sum.covered V (Frm.Mut.secret Pt u))))
      τ ((Frm.Sum.gbox B Q').on (Frm.Mut.secret Pt u))) :
  1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.layer_set_needed
/-- info: 'Frm.Mut.layer_set_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.layer_set_needed

-- Over a field, conditional sums with a fixed mask table (no random draw), run over the resource for sums, fail to realize
-- F_sum. The only allowed request is the false claim 0 = y with y ≠ 0, W has an honest member, and the source holds a uniform
-- secret from a list u of distinct values. Then every simulator errs by at least 1 − 1/|u|.
/--
info: Frm.Mut.fixed_mask_fails {Pt K L : Type} [Lean.Grind.Field K] {N n : Nat} (m : Frm.Sum.Covers K N n) (d : Skel.Dist K)
  (cor : Pt → Bool) (lab : L) {W : List Pt} {i : Pt} (hi : i ∈ W ∧ cor i = false) {y : K} (h0 : y ≠ 0) {u : List K}
  (hn : u.Nodup) (hu : u ≠ []) {δ : Rat}
  (σ :
    Comp.Simu
      (Empty ⊕
        (Frm.BN Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K ⊕
            Frm.Sum.GN Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K) ⊕
          Empty)
      (Empty ⊕
        (Frm.BD Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K ⊕
            Frm.Sum.GD Pt (Frm.Sum.GReq Pt L K K × Bool) (K × (Nat → K)) K) ⊕
          Empty)
      ((Frm.BN Pt L K K ⊕ Frm.Sum.GN Pt L K K) ⊕ Empty) ((Frm.BD Pt L K K ⊕ Frm.Sum.GD Pt L K K) ⊕ Empty)) :
  have B := { cor := cor, Q := fun x => False, adm := Frm.Lin K, x0 := 0 };
  Comp.Realizes δ
      ((Frm.Sum.gater (Frm.Mut.fixedCover m d) (fun x => 0) B fun x => x = Frm.Mut.claimSum lab W y).on
        ((Frm.Sum.qbox cor (0, fun x => 0) fun x => True).on
          (Frm.Sum.covered (Frm.Mut.fixedCover m d) (Frm.Mut.secret Pt u))))
      σ ((Frm.Sum.gbox B fun x => x = Frm.Mut.claimSum lab W y).on (Frm.Mut.secret Pt u)) →
    1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Mut.fixed_mask_fails
/-- info: 'Frm.Mut.fixed_mask_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mut.fixed_mask_fails

/-! ## Generation of shares (Section 6) -/

-- Over a finite field K with n ≥ 1 presignatures, one scripted adversary reveals the share of the first presignature, fixes
-- exactly that value, gives party i the key and hands it the presignature. Party i then reads a presignature (ρ, ρx) with
-- probability 1 in the Boneh–Boyen round, and (k, 1/k, x/k) with probability at least 1 − 2/|K| in the ECDSA round.
/--
info: Frm.Inv.rounds_hand {Pt In HX HY K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K} {n : Nat}
  (hu : Frm.Inv.All u) (pt : In → HX) (hn : 0 < n) (i : Pt) (g : G) (g₂ : G₂) (conv : G → K) (hs : HY → K)
  (sc : In → HY → K) :
  ((Frm.Inv.probe i (Frm.Inv.fetch i 0 id) fun x x_1 v => decide (v.snd.fst = v.fst * x_1.fst)).out
            (Comp.Res.sys ((Frm.Inv.bbRound u g₂ pt g sc).box n))).Pr
        id =
      1 ∧
    1 - 2 * (↑u.length)⁻¹ ≤
      ((Frm.Inv.probe i (Frm.Inv.fetch i (0, 0) id) fun x x_1 v =>
                decide (v.fst * v.snd.fst = 1 ∧ v.fst * v.snd.snd.fst = x_1.fst)).out
            (Comp.Res.sys ((Frm.Inv.ecdsaRound u g conv pt hs).box n))).Pr
        id
-/
#guard_msgs in #check Frm.Inv.rounds_hand
/-- info: 'Frm.Inv.rounds_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.rounds_hand

-- For key laws of total probability 1, the same scripted adversary gives party i a slot (ρ, ρx), (ρ, ρx, θ), (ρ, ρx, θ, s) or
-- (θ, ρ, ρ(x + θy)) in the four rounds of masked_couple: the relation holds with probability 1, and θ passes any test p with
-- the probability that a uniform value does.
/--
info: Frm.Inv.masked_hand {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K} (g₂ : G₂)
  (pt : In → HX) (hu : Frm.Inv.All u) {n : Nat} (hn : 0 < n) (i : Pt) {gen : Skel.Dist K} (hg : gen.mass = 1)
  {gen₂ : Skel.Dist (K × K)} (hg₂ : gen₂.mass = 1) (g : G) (sc : In → HY → K) (B : In → HY → G) (B' : In → HY → K → G)
  (p : K → Bool) :
  ((Frm.Inv.probe i (Frm.Inv.fetch i 0 id) fun x x_1 v => decide (v.snd.fst = v.fst * x_1.fst)).out
            (Comp.Res.sys (((Frm.Inv.bbRound u g₂ pt g sc).keys gen).box n))).Pr
        id =
      1 ∧
    ((Frm.Inv.probe i (Frm.Inv.fetch i 0 id) fun x x_1 v => decide (v.snd.fst = v.fst * x_1.fst) && p v.snd.snd.fst).out
              (Comp.Res.sys (((Frm.Inv.bbsRound u g₂ pt B).keys gen).box n))).Pr
          id =
        (Skel.Dist.unif u).Pr p ∧
      ((Frm.Inv.probe i (Frm.Inv.fetch i 0 id) fun x x_1 v =>
                    decide (v.snd.fst = v.fst * x_1.fst) && p v.snd.snd.fst).out
                (Comp.Res.sys (((Frm.Inv.bbsPlusRound u g₂ pt B').keys gen).box n))).Pr
            id =
          (Skel.Dist.unif u).Pr p ∧
        ((Frm.Inv.probe i (Frm.Inv.fetch i (0, 0) id) fun x x_1 v =>
                    decide (v.snd.snd.fst = v.snd.fst * (x_1.fst + v.fst * x_1.snd.fst)) && p v.fst).out
                (Comp.Res.sys (((Frm.Inv.bbFullRound u g₂ pt g sc).keys gen₂).box n))).Pr
            id =
          (Skel.Dist.unif u).Pr p
-/
#guard_msgs in #check Frm.Inv.masked_hand
/-- info: 'Frm.Inv.masked_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.masked_hand

-- Replicated sharing of one key (standard source, no other records) serves, with error 0 under the relay simulator, the fair
-- resource for openings with delivery to whole sets and any cap. This is one-sided and gives no secrecy. It assumes linear
-- maps, coins of total probability 1, excluded sets of at most f parties, corrupt parties inside one excluded set, and
-- duplicate-free opening sets of at least 2f+1 parties.
/--
info: Frm.Dl.rep_serves {Pt K Pb X O L : Type} {n f t : Nat} {sets : Nat → List Pt} [Lean.Grind.CommRing K] [Frm.Mod K X]
  [Frm.Mod K O] {B : Frm.BoxPar Pt X O} (h : Frm.Dl.Covers n f sets t B.cor B.Q) (hL : Frm.Lss.Linear K B)
  {d : Skel.Dist X} (hd : d.mass = 1) (gen : Skel.Dist X) (pub : X → Pb) (mk : List Pt → Pb) (cap : Option Nat) :
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole cap).on (Frm.Std.stdSrc gen pub (fun x => Skel.Dist.pure B.x0) mk 0))
    (Frm.Lss.relay (Frm.Dl.rep K n sets) B.cor (fun i r x e => (i, r, e)) (Frm.Std.SA Pt) (Pb ⊕ Bool))
    (Frm.Dl.repLayer K L n sets B d gen pub mk)
-/
#guard_msgs in #check Frm.Dl.rep_serves
/-- info: 'Frm.Dl.rep_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rep_serves

-- The standard source with presignatures for n records is a dealable source. The key becomes live once given to a party. Record
-- g+1 becomes live when the adversary creates it (g < n), drawing (pp, st) from F. Its value is fixed then and never changes.
/--
info: Frm.Dl.preBorn {Pt Pb Pp In X Out HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb)
  (n : Nat) : Frm.Dl.Born (Frm.Pre.preSrc F mk n).init (Frm.Pre.preSrc F mk n).hon (Frm.Pre.preSrc F mk n).adv
-/
#guard_msgs in #check Frm.Dl.preBorn
/-- info: 'Frm.Dl.preBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.preBorn

-- The source of the inversion class with n records is a dealable source. All values are drawn at the start. The key becomes
-- live once given to a party, and record a+1 once the adversary hands it to a party. Each value stays fixed.
/--
info: Frm.Dl.clsBorn {Pt In X O HX HY Ky Pk Sp : Type} (C : Frm.Inv.Cls Ky Pk Sp In X O HX HY) (n : Nat) :
  Frm.Dl.Born (C.src n).init (C.src n).hon (C.src n).adv
-/
#guard_msgs in #check Frm.Dl.clsBorn
/-- info: 'Frm.Dl.clsBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.clsBorn

-- The source of the Fiat–Shamir class is a dealable source. The key x and n uniform nonces are drawn at the start. When a
-- record is created, the adversary may see the commitment φ(k). The key becomes live once given to a party, and record g+1 once
-- handed to a party. Values never change.
/--
info: Frm.Dl.sigBorn {Pt K In X Y HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (sh : Nat → Bool) (n : Nat) :
  Frm.Dl.Born (Frm.Sig.src S sh n).init (Frm.Sig.src S sh n).hon (Frm.Sig.src S sh n).adv
-/
#guard_msgs in #check Frm.Dl.sigBorn
/-- info: 'Frm.Dl.sigBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.sigBorn

-- For parties enumerated by a list and any f, some finite family of sets of at most f parties contains every corrupt set of at
-- most f members in one of its sets. The quorum condition (distinct parties, at least 2f+1) is only restated; no such quorum is
-- asserted to exist.
/--
info: Frm.Dl.covers_all {Pt : Type} {all : List Pt} (ha : ∀ (i : Pt), i ∈ all) (f : Nat) :
  ∃ n sets,
    ∀ (cor : Pt → Bool),
      (List.filter cor all).length ≤ f → ∃ t, Frm.Dl.Covers n f sets t cor fun W => W.Nodup ∧ 2 * f + 1 ≤ W.length
-/
#guard_msgs in #check Frm.Dl.covers_all
/-- info: 'Frm.Dl.covers_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.covers_all

-- If a source is dealable, so is the source with a mask u ~ D, drawn at the start and never shown to the adversary, where an
-- honest read of record g returns emb(u,g,x) in place of its value x. Nothing is claimed about hiding.
/--
info: Frm.Dl.maskBorn {Pt Pb X X₀ U A C : Type} (S : Frm.Src Pt Pb X₀ A C) (Z : Frm.Dl.Born S.init S.hon S.adv)
  (D : Skel.Dist U) (emb : U → Nat → X₀ → X) :
  Frm.Dl.Born (Frm.Sum.withMask S D emb).init (Frm.Sum.withMask S D emb).hon (Frm.Sum.withMask S D emb).adv
-/
#guard_msgs in #check Frm.Dl.maskBorn
/-- info: 'Frm.Dl.maskBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.maskBorn

-- The standard source is dealable: no record is live at the start; honest reads change nothing and return only the entry
-- (public data and value) of a live record; adversary calls never alter existing entries or values; record 0 becomes live only
-- through a call giving the key to a party, record g+1 only through a successful draw into slot g, which fixes its value.
/--
info: Frm.Dl.stdBorn {Pt Pb X : Type} (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb) (n : Nat) :
  Frm.Dl.Born (Frm.Std.stdSrc gen pub D mk n).init (Frm.Std.stdSrc gen pub D mk n).hon
    (Frm.Std.stdSrc gen pub D mk n).adv
-/
#guard_msgs in #check Frm.Dl.stdBorn
/-- info: 'Frm.Dl.stdBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.stdBorn

-- In replicated additive sharing over a commutative ring with n shares, share k held by every party outside set k, each set of
-- at most f parties, and set t < n containing all corrupt parties: shifting the secret through share t changes no corrupt
-- share, and honest members of any quorum of at least 2f+1 distinct parties linearly recover it.
/--
info: Frm.Dl.Covers.spec {Pt K : Type} {n f t : Nat} {sets : Nat → List Pt} [Lean.Grind.CommRing K] {cor : Pt → Bool}
  {Q : List Pt → Prop} (h : Frm.Dl.Covers n f sets t cor Q) :
  (Frm.Dl.rep K n sets t).Hides cor ∧ (Frm.Dl.rep K n sets t).Quorum cor Q
-/
#guard_msgs in #check Frm.Dl.Covers.spec
/-- info: 'Frm.Dl.Covers.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.Covers.spec

-- Over a finite field K, removing only the mask μ from the round generating BBS records (ρ, ρx) reveals ρx to the adversary.
-- With at least one record besides the key, every realization of the standard BBS source by this round has error at least 1 −
-- 2/|K| for every simulator; this is vacuous when |K| ≤ 2.
/--
info: Frm.Inv.product_mask_needed {Pt In HX HY : Type} {n : Nat} {K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G]
  [Frm.Mod K G₂] {u : List K} (hu : Frm.Inv.All u) (pt : In → HX) (hn : 0 < n) (i : Pt) (g₂ : G₂) (g : G)
  (sc : In → HY → K) (sim : Skel.Dist K) {δ : Rat}
  {σ : Comp.Simu (Frm.Inv.BA Pt K) (Frm.Inv.BC G₂ K) (Frm.Inv.SA Pt) (Frm.Inv.SC G₂ Unit)}
  (h : Comp.Realizes δ ((Frm.Inv.bareRound u g₂ pt g sc sim).box n) σ ((Frm.Inv.bbCls u g₂ pt g sc).src n)) :
  1 - 2 * (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Inv.product_mask_needed
/-- info: 'Frm.Inv.product_mask_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.product_mask_needed

-- Over a finite field K, removing only the check that the adversary's fixed value equals the true share from the masked round
-- generating BBS records (ρ, ρx) yields records (ρ, μ + z) for any z. With at least one record besides the key, every
-- realization of the standard BBS source by this round has error at least 1 for every simulator.
/--
info: Frm.Inv.check_needed {Pt In HX HY : Type} {n : Nat} {K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂]
  {u : List K} (hu : Frm.Inv.All u) (pt : In → HX) (hn : 0 < n) (i : Pt) (g₂ : G₂) (g : G) (sc : In → HY → K) {δ : Rat}
  {σ : Comp.Simu (Frm.Inv.BA Pt K) (Frm.Inv.BC G₂ K) (Frm.Inv.SA Pt) (Frm.Inv.SC G₂ Unit)}
  (h : Comp.Realizes δ ((Frm.Inv.bbRound u g₂ pt g sc).loose n) σ ((Frm.Inv.bbCls u g₂ pt g sc).src n)) : 1 ≤ δ
-/
#guard_msgs in #check Frm.Inv.check_needed
/-- info: 'Frm.Inv.check_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.check_needed

-- Over a finite field K, removing only the test kγ ≠ 0 from the ECDSA presignature round drawing k, γ, μ uniformly from K
-- gives, with at least one record besides the key, error at least 1/|K| for every simulator in any realization of the ECDSA
-- source, which has nonzero key x and records (k, k⁻¹, k⁻¹x), k nonzero.
/--
info: Frm.Inv.test_needed {Pt In HX HY : Type} {n : Nat} {K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K}
  (hu : Frm.Inv.All u) (pt : In → HX) (hn : 0 < n) (i : Pt) (g : G) (conv : G → K) (hs : HY → K)
  (sim : Skel.Dist (K × K)) {δ : Rat}
  {σ : Comp.Simu (Frm.Inv.BA Pt (K × K)) (Frm.Inv.BC G (K × K)) (Frm.Inv.SA Pt) (Frm.Inv.SC G Unit)}
  (h : Comp.Realizes δ ((Frm.Inv.untested u g conv pt hs sim).box n) σ ((Frm.Inv.ecdsaLate u g conv pt hs).src n)) :
  (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Inv.test_needed
/-- info: 'Frm.Inv.test_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.test_needed

/-! ## Online variants (Section 6) -/

-- If each step of the program's next-map algorithm makes at most L calls of H, the simulator for the online variant with quorum
-- delivery makes, per adversary call, at most L calls of H and one Bind and one Open per party event, forwarding other calls at
-- most once. Approval reads and Loads are not counted.
/--
info: Frm.Late.sim_cost {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L)
  (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (h b o : Nat) (c : A → Nat) :
  (Frm.Late.sim Γ P Z B A C).Cost
    (Sum.elim (fun x => h * L + (b + o)) (Sum.elim (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) c)) fun x => h))
    (Frm.iCost h b o c)
-/
#guard_msgs in #check Frm.Late.sim_cost
/-- info: 'Frm.Late.sim_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.sim_cost

-- If each program step makes at most L calls of the hash oracle, then for any simulator σ of the layer the composed simulator
-- for the online variant with sums makes, on every path, at most 2L calls of the hash oracle, one Bind and one Open per party
-- activation, and one call of the hash oracle per adversary call of the hash oracle, not counting approvals, loads or σ's own
-- calls.
/--
info: Frm.Sum.simAll_budget {Pt Pb In Sl X O HX HY A C A' C' : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (kind : Nat → Frm.Sum.Kind) (h b o : Nat) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop) (hL : Γ.Calls L) (d : Skel.Dist O)
  (σ :
    Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GN Pt (Frm.Lab Sl In) X O) ⊕ A)
      ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GD Pt (Frm.Lab Sl In) X O) ⊕ C))
  {H B' α : Type} (cH : H → Nat) {T : Skel.Prog (H ⊕ Pt × Frm.Sum.Act Sl In O ⊕ A' ⊕ HX) (B' ⊕ Unit ⊕ C' ⊕ HY) α}
  {n : Nat}
  (hT :
    Skel.Prog.Budget (Sum.elim cH (Sum.elim (fun x => h * L + (h * L + (b + o))) (Sum.elim (fun x => 0) fun x => h))) T
      n) :
  Skel.Prog.Budget (Sum.elim cH (Frm.iCost h b o fun x => 0)) ((Frm.Sum.simAll Γ kind P B Q' d σ).absorb T) n
-/
#guard_msgs in #check Frm.Sum.simAll_budget
/-- info: 'Frm.Sum.simAll_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.simAll_budget

-- If each step of the online program makes at most L calls of H, each step of the simulator for the online variant over the
-- resource for verified sums makes at most L calls of H per party activation, at most one Bind and one Open per log, allow or
-- look call, and forwards adversary and H calls one for one; approvals and record reads are uncounted.
/--
info: Frm.Ad.W.simRun_cost {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (h b o : Nat) (c : A → Nat) :
  (Frm.Ad.W.simRun Γ P B A C).Cost (Sum.elim (fun x => h * L) (Sum.elim (Sum.elim (fun x => b + o) c) fun x => h))
    (Frm.iCost h b o c)
-/
#guard_msgs in #check Frm.Ad.W.simRun_cost
/-- info: 'Frm.Ad.W.simRun_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.simRun_cost

-- Take the simulator for the online variant showing sum labels once all honest members of W request them and other labels after
-- one request. If each program step calls H at most L times, each simulator step costs at most L calls of H per party
-- activation, one Bind and one Open per resource call, and one call per adversary or H call; loads and approval reads are
-- uncounted.
/--
info: Frm.Ad.W.simMix_cost {Pt Pb In Sl X O HX HY A C : Type} (sum : Frm.Lab Sl In → Bool) {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {L : Nat} (hL : Γ.Calls L) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (h b o : Nat) (c : A → Nat) :
  (Frm.Ad.W.simMix sum Γ P B A C).Cost (Sum.elim (fun x => h * L) (Sum.elim (Sum.elim (fun x => b + o) c) fun x => h))
    (Frm.iCost h b o c)
-/
#guard_msgs in #check Frm.Ad.W.simMix_cost
/-- info: 'Frm.Ad.W.simMix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.simMix_cost

-- Let each program step call H at most L times, and take any simulator σ of a layer for sums and openings. If a distinguisher
-- costs at most n on every path, at hL+b+o per party activation, h per call of H and nothing per call to the layer, then with σ
-- and the simulator of the variant with no echo inside it costs at most n, at h per call of H, b per Bind and o per Open.
-- Repeated looks at a sum open once. Calls at the honest interface keep their price, and calls at the source are free.
/--
info: Frm.Ad.W.mix_budget {Pt Pb In Sl X O HX HY A C A' C' H B' α : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (h b o : Nat) (sum : Frm.Lab Sl In → Bool) (hL : Γ.Calls L) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (σ : Comp.Simu A' C' (Frm.Ad.VN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.Ad.VD Pt (Frm.Lab Sl In) X O ⊕ C)) (cH : H → Nat)
  {T : Skel.Prog (H ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (B' ⊕ Unit ⊕ C' ⊕ HY) α} {n : Nat}
  (hT : Skel.Prog.Budget (Sum.elim cH (Sum.elim (fun x => h * L + (b + o)) (Sum.elim (fun x => 0) fun x => h))) T n) :
  Skel.Prog.Budget (Sum.elim cH (Frm.iCost h b o fun x => 0))
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.Ad.W.simMix sum Γ P B A C)).absorb T) n
-/
#guard_msgs in #check Frm.Ad.W.mix_budget
/-- info: 'Frm.Ad.W.mix_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.mix_budget

-- For any program, corrupt set and allowed sets, and configuration, the online variant with late signer sets and copies over a
-- resource R with lazily sampled H does not stop if R does not stop, on any honest call and adversary calls within budget n.
-- R's calls keep their costs and scheduling; deliveries and H are free. Nothing is claimed about outputs.
/--
info: Frm.Late.scheme_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) {uY : List HY} (h : uY ≠ []) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Comp.Live R Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.Late.scheme Γ P Z uY R) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim (Sum.elim Frm.any okA) Frm.any))
    (Sum.elim (fun x => 0) (Sum.elim (Sum.elim (fun x => 0) c) fun x => 0)) n
-/
#guard_msgs in #check Frm.Late.scheme_live
/-- info: 'Frm.Late.scheme_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.scheme_live

-- For every program, conditional release over F_sum is complete for one session: if honest members of W approve and begin,
-- report each value, and claim gives the true value of each claimed step after any reports, the opened values equal in distribution the program's values on
-- the true records, assuming honest members have not used the slot, reads give fixed records, every request is allowed, and
-- corrupt members stay silent.
/--
info: Frm.Sum.gated_complete {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {kind : Nat → Frm.Sum.Kind} {claim : List O → O} {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O}
  {Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop} {uY : List HY} {S : Frm.Src Pt Pb X A C} {s : S.σ} {a : Sl} {m : In}
  {W : List Pt} {rec : Nat → Pb × X} (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B)
  (R : Frm.Sum.Session Γ P B S s a m W rec) (hQ : Frm.Sum.Admits Γ kind B Q' a (Frm.Sum.data rec (Γ.G a)) W m)
  (h :
    ∀ (vs : List O) (φ : (Nat → X) → O),
      kind (vs.length + 1) = Frm.Sum.Kind.silent →
        Frm.Sum.Yields (Γ.next a (Frm.Sum.data rec (Γ.G a)) m vs) (some φ) → claim vs = φ (Frm.Sum.values rec))
  (j : Nat) (ps : Pt → Frm.Sum.PS Pt Pb In Sl X O)
  (hp : ∀ (i : Pt), i ∈ W → P.cor i = false → (ps i).ph a = Frm.Sum.Ph.idle) (b : Frm.BSt Pt Pb (Frm.Lab Sl In) X O)
  (hb : Frm.Sum.Fits b.c (Γ.G a) rec) (log : List (Pt × Frm.Sum.GReq Pt (Frm.Lab Sl In) X O)) (τ : (Frm.oracle uY).σ) :
  (Skel.Dist.map (fun x => x.fst)
        (Skel.Prog.run (Frm.Sum.schemeS Γ kind P uY ((Frm.Sum.gbox B Q').on S)).sys.step
          (Frm.Sum.drive Γ kind claim P a (Frm.Sum.data rec (Γ.G a)) W m j []) (ps, ((b, log), s), τ))).Eqv
    (Skel.Dist.map (fun x => x.fst)
      (Skel.Prog.run (Skel.lazy uY) (Frm.Std.trace Γ a (Frm.Sum.data rec (Γ.G a)) m (Frm.Sum.values rec) j []).prog τ))
-/
#guard_msgs in #check Frm.Sum.gated_complete
/-- info: 'Frm.Sum.gated_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gated_complete

-- In the setting of gated_complete, with no premise on the claims: the coordinator obtains each list of values on which its
-- claims are true at least as often as the program gives it on the true records.
/--
info: Frm.Sum.gated_claims {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {kind : Nat → Frm.Sum.Kind}
  {claim : List O → O} {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O} {Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop}
  {uY : List HY} {S : Frm.Src Pt Pb X A C} {s : S.σ} {a : Sl} {m : In} {W : List Pt} {rec : Nat → Pb × X}
  (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B) (R : Frm.Sum.Session Γ P B S s a m W rec)
  (hQ : Frm.Sum.Admits Γ kind B Q' a (Frm.Sum.data rec (Γ.G a)) W m) (j : Nat) (ps : Pt → Frm.Sum.PS Pt Pb In Sl X O)
  (hp : ∀ (i : Pt), i ∈ W → P.cor i = false → (ps i).ph a = Frm.Sum.Ph.idle) (b : Frm.BSt Pt Pb (Frm.Lab Sl In) X O)
  (hb : Frm.Sum.Fits b.c (Γ.G a) rec) (log : List (Pt × Frm.Sum.GReq Pt (Frm.Lab Sl In) X O)) (τ : Skel.Table HX HY)
  {F : List O → Rat} (hF : ∀ (vs : List O), 0 ≤ F vs) :
  ((Skel.Prog.run (Skel.lazy uY) (Frm.Std.trace Γ a (Frm.Sum.data rec (Γ.G a)) m (Frm.Sum.values rec) j []).prog τ).E
      fun r => if Frm.Sum.Kept kind claim r.fst then F r.fst else 0) ≤
    (Skel.Prog.run (Frm.Sum.schemeS Γ kind P uY ((Frm.Sum.gbox B Q').on S)).sys.step
          (Frm.Sum.drive Γ kind claim P a (Frm.Sum.data rec (Γ.G a)) W m j []) (ps, ((b, log), s), τ)).E
      fun r => F r.fst
-/
#guard_msgs in #check Frm.Sum.gated_claims
/-- info: 'Frm.Sum.gated_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gated_claims

-- For a standard slot on the standard source, with maps reading only named records, a scripted benign run of j rounds of
-- conditional release, where all honest members of the set act and corrupt ones stay idle, yields exactly the distribution of
-- the program's values on a fresh key and record, provided the conditional sum allows every request and claim gives the true
-- value of each claimed round for all keys and records, as when no round is claimed.
/--
info: Frm.Sum.gated_std_complete {Pt Pb In Sl X O HX HY : Type} {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n g : Nat} {W : List Pt} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {a : Sl} {m : In} {uY : List HY} {kind : Nat → Frm.Sum.Kind} {claim : List O → O}
  {Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop} (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B)
  (h : Frm.Sum.StdSlot Γ P B pub mk n a g W m) (hQ : ∀ (k : X), Frm.Sum.Admits Γ kind B Q' a [pub k, mk W] W m)
  (ht :
    ∀ (k x : X) (vs : List O) (φ : (Nat → X) → O),
      gen.Supp k →
        (D k).Supp x →
          kind (vs.length + 1) = Frm.Sum.Kind.silent →
            Frm.Sum.Yields (Γ.next a [pub k, mk W] m vs) (some φ) → claim vs = φ (Frm.Std.two k x))
  (j : Nat) :
  (Skel.Prog.out (Frm.Sum.wholeS Γ kind claim P mk a g W m j)
        (Frm.Sum.schemeS Γ kind P uY ((Frm.Sum.gbox B Q').on (Frm.Std.stdSrc gen pub D mk n))).sys).Eqv
    (gen.bind fun k =>
      (D k).bind fun x =>
        Skel.Dist.map (fun x => x.fst)
          (Skel.Prog.run (Skel.lazy uY) (Frm.Std.trace Γ a [pub k, mk W] m (Frm.Std.two k x) j []).prog []))
-/
#guard_msgs in #check Frm.Sum.gated_std_complete
/-- info: 'Frm.Sum.gated_std_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gated_std_complete

-- In the setting of gated_std_complete, with no premise on the claims: the run yields each list of values on which the claims
-- are true at least as often as the program gives it on a fresh key and record.
/--
info: Frm.Sum.gated_std_claims {Pt Pb In Sl X O HX HY : Type} {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n g : Nat} {W : List Pt} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {a : Sl} {m : In} {uY : List HY} {kind : Nat → Frm.Sum.Kind} {claim : List O → O}
  {Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop} (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B)
  (h : Frm.Sum.StdSlot Γ P B pub mk n a g W m) (hQ : ∀ (k : X), Frm.Sum.Admits Γ kind B Q' a [pub k, mk W] W m)
  (j : Nat) {F : List O → Rat} (hF : ∀ (vs : List O), 0 ≤ F vs) :
  ((gen.bind fun k =>
          (D k).bind fun x =>
            Skel.Dist.map (fun x => x.fst)
              (Skel.Prog.run (Skel.lazy uY) (Frm.Std.trace Γ a [pub k, mk W] m (Frm.Std.two k x) j []).prog [])).E
      fun vs => if Frm.Sum.Kept kind claim vs then F vs else 0) ≤
    (Skel.Prog.out (Frm.Sum.wholeS Γ kind claim P mk a g W m j)
          (Frm.Sum.schemeS Γ kind P uY ((Frm.Sum.gbox B Q').on (Frm.Std.stdSrc gen pub D mk n))).sys).E
      F
-/
#guard_msgs in #check Frm.Sum.gated_std_claims
/-- info: 'Frm.Sum.gated_std_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gated_std_claims

-- For a slot g<n and a duplicate-free allowed set W with an honest member, a scripted benign two-round Schnorr run, a sum round
-- then a conditional release with all honest members acting, outputs exactly [(φ(k),0),(0,k+c(h)·x)] with x←Gen and k, h
-- uniform.
/--
info: Frm.Sum.schnorr_runs {Pt In X HX HY : Type} {n g : Nat} {W : List Pt} {K Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X]
  [Frm.Mod K Y] (G : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (uY : List HY) (hg : g < n) (ok : P.ok W)
  (nd : W.Nodup) (one : ∃ i, i ∈ W ∧ P.cor i = false) (m : In) :
  (Skel.Prog.out (Frm.Sum.wholeS (Frm.Sig.late G) Frm.Sum.first (fun x => (0, 0)) P Frm.Sig.mkSlot g g W m 2)
        (Frm.Sum.schemeS (Frm.Sig.late G) Frm.Sum.first P uY
            ((Frm.Sum.gbox { cor := P.cor, Q := fun x => False, adm := Frm.Rd, x0 := 0 } fun x => P.ok x.r.W).on
              (Frm.Std.stdSrc G.gen G.alg.pub (fun x => Skel.Dist.unif G.uX) Frm.Sig.mkSlot n))).sys).Eqv
    (Frm.Sum.signed G uY)
-/
#guard_msgs in #check Frm.Sum.schnorr_runs
/-- info: 'Frm.Sum.schnorr_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.schnorr_runs

-- A program opens w(x) as a sum, has the accept value acc(k, x, c) for c = H(w(x), m) as a claimed step and opens z(k, x, c)
-- as a conditional sum. For any key and record laws, a slot g<n and a duplicate-free allowed set W with an honest member, a
-- scripted benign run that claims yes outputs [w(x), yes, z(k, x, c)] when acc(k, x, c) = yes and [w(x), yes] otherwise, with
-- c uniform.
/--
info: Frm.Sum.rejecting_runs {Pt In X O HX HY : Type} {gen : Skel.Dist X} {D : X → Skel.Dist X} {n g : Nat} {W : List Pt}
  {P : Frm.Pol Pt} {m : In} {uY : List HY} {Pk : Type} (pk : X → Pk) (enc : O → In → HX) (w : X → O)
  (acc z : X → X → HY → O) (o0 yes : O) (x0 : X) (hg : g < n) (ok : P.ok W) (nd : W.Nodup)
  (one : ∃ i, i ∈ W ∧ P.cor i = false) :
  (Skel.Prog.out
        (Frm.Sum.wholeS (Frm.Sum.rejecting Pt Pk enc w acc z o0) Frm.Sum.claimSecond (fun x => yes) P Sum.inr g g W m 3)
        (Frm.Sum.schemeS (Frm.Sum.rejecting Pt Pk enc w acc z o0) Frm.Sum.claimSecond P uY
            ((Frm.Sum.gbox { cor := P.cor, Q := fun x => False, adm := Frm.Rd, x0 := x0 } fun x => P.ok x.r.W).on
              (Frm.Std.stdSrc gen (fun k => Sum.inl (pk k)) D Sum.inr n))).sys).Eqv
    (gen.bind fun k =>
      (D k).bind fun x =>
        Skel.Dist.map (fun c => if acc k x c = yes then [w x, yes, z k x c] else [w x, yes]) (Skel.Dist.unif uY))
-/
#guard_msgs in #check Frm.Sum.rejecting_runs
/-- info: 'Frm.Sum.rejecting_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.rejecting_runs

-- Late signer sets and quorums are complete: if the resource's corruptions match the policy, the echo and maps are admissible,
-- source reads draw no coins, and every call the rule allows fits (usable signer set, quorum inside it, approvals, depth ≥ 1),
-- then whole sessions realize, with error 0, the parties over quorum-delivered openings, with Late.net as simulator.
/--
info: Frm.Late.late_complete {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hA : Frm.Late.Admits Γ B) (uY : List HY)
  (S : Frm.Src Pt Pb X A C) (hS : Frm.Arr.Still S) (ρ : Frm.Arr.Rule Pt Pb In Sl O)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Late.Fits Γ q P Z B l) :
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S) (Frm.Late.net Γ P.cor A C)
    (Frm.Late.scheme Γ P Z uY ((Frm.Arr.fair B Z.quo ρ.cap).on S))
-/
#guard_msgs in #check Frm.Late.late_complete
/-- info: 'Frm.Late.late_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.late_complete

-- Suppose an MPC layer E with the interface for openings does not stop on any honest request, nor on adversary calls allowed by
-- okA within budget n under costs c. Then the parties' protocol without the echo, over E and a random oracle, does not stop on
-- honest calls, free activations, oracle queries, or allowed calls to E within budget n.
/--
info: Frm.Dl.noEcho_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  {uY : List HY} (hY : uY ≠ []) {okA : A → Prop} {c : A → Nat} {n : Nat}
  {E : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C} (l : Comp.Live E Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.Ad.W.scheme Γ P uY E) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim okA Frm.any))
    (Sum.elim Frm.Lss.free (Sum.elim c Frm.Lss.free)) n
-/
#guard_msgs in #check Frm.Dl.noEcho_live
/-- info: 'Frm.Dl.noEcho_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.noEcho_live

-- Suppose an MPC layer E with the interface for sums and conditional sums does not stop on any honest request, nor on adversary
-- calls allowed by okA within budget n under costs c. Then the protocol acting on reported values (sum, claimed or conditional
-- rounds), over E and a random oracle, does not stop on honest calls, free activations, oracle queries, or allowed calls to E
-- within budget n.
/--
info: Frm.Dl.schemeS_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  {uY : List HY} (hY : uY ≠ []) {okA : A → Prop} {c : A → Nat} {n : Nat} (kind : Nat → Frm.Sum.Kind)
  {E : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C} (l : Comp.Live E Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.Sum.schemeS Γ kind P uY E) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim okA Frm.any))
    (Sum.elim Frm.Lss.free (Sum.elim c Frm.Lss.free)) n
-/
#guard_msgs in #check Frm.Dl.schemeS_live
/-- info: 'Frm.Dl.schemeS_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.schemeS_live

-- If F_open with delivery to whole sets under ρ's cap, over a source whose reads draw no coins, realizes R with error δ, then
-- the ideal machine for sessions realizes the echo-free protocol over R and H with error δ, given matching corrupt sets and
-- that each call ρ allows uses the slot's duplicate-free allowed set in Q, approved by its honest members, with admissible maps
-- and depth ≥ 1.
/--
info: Frm.Ad.W.Fair.complete_on {Pt Pb In Sl X O HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {ρ : Frm.Arr.Rule Pt Pb In Sl O} {uY : List HY} {S : Frm.Src Pt Pb X A C} {A' C' : Type}
  {δ : Rat} (hc : B.cor = P.cor) (hS : Frm.Arr.Still S)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Ad.W.Fair.May Γ P B q l)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {ν : Comp.Simu (Frm.Req Pt (Frm.Lab Sl In) X O × List Pt ⊕ A) (O ⊕ C) A' C'}
  (h : Comp.Realizes δ ((Frm.Arr.fair B Frm.Late.whole ρ.cap).on S) ν R) :
  Comp.Realizes δ (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S) (Frm.Ad.W.Fair.netOn Γ P.cor ν) (Frm.Ad.W.scheme Γ P uY R)
-/
#guard_msgs in #check Frm.Ad.W.Fair.complete_on
/-- info: 'Frm.Ad.W.Fair.complete_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.Fair.complete_on

-- With error 0, the configuration running each permitted call as a whole session realizes the protocol without echo over the
-- MPC layer for verified sums on the ordinary dealer (Shamir degree f, distinct points, linear maps, cap n), under a fixed
-- scheduler activating only honest members, for calls among sets of at least f + 1 parties that every honest member approved.
/--
info: Frm.Mac.Vs.noEcho_ordinary {Pt F Pb In Sl X O HX HY A C : Type} {lam N : Nat} [Lean.Grind.Field F] [Frm.Mod F X]
  {f : Nat} {pt inv : Pt → F} [Frm.Mod F O] {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt} {B : Frm.BoxPar Pt X O}
  {uY : List HY} (hc : B.cor = P.cor) (hu : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B) (U : Frm.Mac.Vs.Lists Pt F X O lam N)
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {ρ : Frm.Arr.Rule Pt Pb In Sl O} {n : Nat}
  (hn : ρ.cap = some n)
  (hρ : ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)), ρ.may q l → Frm.Ad.W.Fair.May Γ P B q l) :
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY Y) (Frm.Mac.Vs.vsNet Γ P.cor lam f pt inv A C)
    (Frm.Ad.W.scheme Γ P uY (Frm.Mac.Vs.ordinaryVs f pt inv B n U Z))
-/
#guard_msgs in #check Frm.Mac.Vs.noEcho_ordinary
/-- info: 'Frm.Mac.Vs.noEcho_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.noEcho_ordinary

-- On a finite ring K, one one-time session with set W opens two sums, 0 and then y·k + u for the reported y, where k is the
-- key, whose public data is the key itself, and u a uniform mask. Over the resource with sums, the protocol realizes the ideal
-- execution with error 0 if corrupt sets agree and admissible maps read only their records.
/--
info: Frm.Sum.mask_once {Pt K HX HY : Type} [Lean.Grind.CommRing K] {us : List K} (hn : us.Nodup) (hm : ∀ (x : K), x ∈ us)
  (ks : List K) (W : List Pt) (P : Frm.Pol Pt) (uY : List HY) (B : Frm.BoxPar Pt (K × K) K) (hc : B.cor = P.cor)
  (hB : Frm.Sum.Reads B) :
  Comp.Realizes 0
    (Frm.Sum.schemeS (Frm.Sum.shared W Unit HX HY 1) (fun x => Frm.Sum.Kind.sum) P uY
      ((Frm.Sum.gbox B fun x => True).on (Frm.Sum.vaultM Pt ks us)))
    (Frm.Sum.simAll (Frm.Sum.shared W Unit HX HY 1) (fun x => Frm.Sum.Kind.sum) P B (fun x => True) (Skel.Dist.unif us)
      (Comp.Simu.id ((Frm.BN Pt (Frm.Lab Unit Unit) (K × K) K ⊕ Frm.Sum.GN Pt (Frm.Lab Unit Unit) (K × K) K) ⊕ Empty)
        ((Frm.BD Pt (Frm.Lab Unit Unit) (K × K) K ⊕ Frm.Sum.GD Pt (Frm.Lab Unit Unit) (K × K) K) ⊕ Empty)))
    (Frm.ideal (Frm.Sum.shared W Unit HX HY 1) P B.x0 uY (Frm.Sum.vaultM Pt ks us))
-/
#guard_msgs in #check Frm.Sum.mask_once
/-- info: 'Frm.Sum.mask_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.mask_once

-- Over a finite commutative ring K, the program whose slot a names record 0 (key x) and record a+1 (r and pad w), with a set
-- only for a<n, opens r, then w + y·x for reported y, then (m−y)·x − w. It has standard shape, depth 3, is 0-simulatable from
-- m·x, and allows uniform masks beside each record, with sums at steps 1–2 and a conditional sum at step 3.
/--
info: Frm.Sum.masked_witness {Pt K P HX HY : Type} [Lean.Grind.CommRing K] {u : List K} (hn : u.Nodup) (hm : ∀ (x : K), x ∈ u)
  (gen : Skel.Dist K) (pub : K → P) (n : Nat) (uY : List HY) (x0 : K × (Fin 3 → K)) :
  Frm.Std.Shape (Frm.Sum.three Pt P HX HY n) some 3 ∧
    Frm.Std.OutSim (Frm.Sum.three Pt P HX HY n)
        (Frm.Sum.padAlg (Frm.Sum.times gen pub Pt HX HY) (Frm.Sum.row (Skel.Dist.unif u) 0 3))
        (fun x => Frm.Sum.both (Skel.Dist.unif u) (Frm.Sum.row (Skel.Dist.unif u) 0 3)) Sum.inr some 3 uY
        (fun x x_1 x_2 => Frm.Sum.threeSim u) 0 ∧
      Nonempty
        (Frm.Sum.Masked (Frm.Sum.three Pt P HX HY n) Frm.Sum.twoSums (Frm.Sum.masks (Skel.Dist.unif u) 0 (n + 1) 3)
          Frm.Sum.beside x0 (Skel.Dist.unif u))
-/
#guard_msgs in #check Frm.Sum.masked_witness
/-- info: 'Frm.Sum.masked_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.masked_witness

-- Schnorr is opened as φ(k), then μ + c·x with c hashed from the reported commitment, then k − μ released only if earlier
-- claims hold, with a shift-invariant mask μ ∼ w beside each record. On any resource realizing F_sum with error δ whose allowed
-- maps read only their records, forgery on an unaccepted input is at most an explicit reduction's EUF-CMA advantage plus δ.
/--
info: Frm.Sig.split_cma {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (n : Nat) {w : Skel.Dist X} (hw : Frm.Sum.Flat K w) {uY : List HY} (hY : uY ≠ [])
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt (X × X) (Y × X)) (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B)
  (Q' : Frm.Sum.GReq Pt (Frm.Lab Nat In) (X × X) (Y × X) → Prop) {δ : Rat}
  {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Nat In) (X × X) (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C
      ((Frm.BN Pt (Frm.Lab Nat In) (X × X) (Y × X) ⊕ Frm.Sum.GN Pt (Frm.Lab Nat In) (X × X) (Y × X)) ⊕ Frm.Std.SA Pt)
      ((Frm.BD Pt (Frm.Lab Nat In) (X × X) (Y × X) ⊕ Frm.Sum.GD Pt (Frm.Lab Nat In) (X × X) (Y × X)) ⊕
        Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h :
    Comp.Realizes δ R σ
      ((Frm.Sum.gbox B Q').on
        (Frm.Sum.withMask (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)
          (Frm.Sum.each w 0 (n + 1)) Frm.Sum.beside)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Sum.Act Nat In (Y × X) ⊕ A ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Y × X)) :
  Frm.forge P true S.vf (Frm.Sum.schemeS (Frm.Sig.split S n) Frm.Sum.twoSums P uY R) T ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          (((Frm.Sum.simAll (Frm.Sig.split S n) Frm.Sum.twoSums P B Q' (Skel.Dist.map (fun x => (0, x)) w) σ).comp
                (Frm.Std.simStd (Frm.Sig.split S n) P Frm.Sig.mkSlot some n (Frm.Sig.simSplit w))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.split_cma
/-- info: 'Frm.Sig.split_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.split_cma

-- Suppose masks for claims serve the three steps of this Schnorr program, whose first value lies in Y, and X has an element
-- other than 0. For each y ≠ 0 in Y there is a record where mask times gap is a linear map from Y to X, which is 0 at y for at
-- most half of the masks. If X is the field of scalars and Y a group of prime order, such a map gives discrete logarithms
-- (argued, not part of the statement), so this program needs another layer for F_sum.
/--
info: Frm.Sig.split_logs {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (n : Nat) {a : Frm.Arr.Arr} {pad : Skel.Dist (Y × X)}
  (G : Frm.Arr.Gate a K In Nat (X × X) (Y × X) pad) (hk : G.kind = Frm.Sum.twoSums)
  {q : Frm.Arr.Call (Fin a.N) (Frm.Sig.Pub (Fin a.N) Y) In Nat (Y × X)} (hd : q.d = 3)
  (h : Frm.Arr.Masks G (Frm.Sig.split S n) q) {y : Y} (hy : y ≠ 0) {δ : X} (hδ : δ ≠ 0) :
  ∃ g,
    have f := fun u y => (G.V.mul (G.V.cov u g) [(y, 0), (0, 0)]).snd;
    (∀ (u : G.U), Frm.Sum.Hom K (f u)) ∧ (G.D.Pr fun u => decide (f u y = 0)) ≤ 1 / 2
-/
#guard_msgs in #check Frm.Sig.split_logs
/-- info: 'Frm.Sig.split_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.split_logs

-- Let f < t < T ≤ n, parties below f be corrupt, and allowed sets have T distinct parties. If t-member quorums may deliver the
-- echo while the ideal execution keeps the T-threshold, every simulator has error at least 1 − 1/|K|, for the program opening
-- one half of a uniform key in K×K on a one-time slot, with named or unnamed approvals.
/--
info: Frm.Late.Twice.quorums_added {K : Type} [Arith.FinT K] (z : K) [Nonempty K] {n T t f : Nat} (e : Nat) (hf : f < t)
  (ht : t < T) (hT : T ≤ n) {δ : Rat} (named : Bool)
  (σ :
    Comp.Simu
      (Frm.Late.Ev Nat Unit Bool ⊕
        (Frm.Late.Dl Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕
            Frm.Late.QN Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕
          Empty)
      (Unit ⊕ (Unit ⊕ Frm.BD Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕ Empty)
      (Frm.EA Nat Bool Unit ⊕ Empty ⊕ Empty) (Frm.EC Nat (Option (Frm.Late.Twice.Key K)) Bool K ⊕ Empty ⊕ Empty))
  (hσ :
    Comp.Realizes δ
      (Frm.Late.Twice.real (List.range n) z (Frm.Late.Twice.pol T f)
        (Frm.Late.Twice.place f e (Frm.Quo.atLeast t) named))
      σ
      (Frm.ideal (Frm.Late.Twice.prg (List.range n) z) (Frm.Late.Twice.pol T f) (fun x => z) []
        (Frm.Late.Twice.src Nat K))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Late.Twice.quorums_added
/-- info: 'Frm.Late.Twice.quorums_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.quorums_added

-- Let f < t < T ≤ n, parties below f be corrupt, and allowed sets have T distinct parties, with the ideal execution also
-- allowing quorums of t members of an allowed set having an honest member. If parties act on approvals naming a set, every
-- simulator has error at least 1 − 1/|K|, for the program opening one half of a uniform key in K×K on a one-time slot.
/--
info: Frm.Late.Twice.named_fails {K : Type} [Arith.FinT K] (z : K) [Nonempty K] {n T t f : Nat} (e : Nat) (hf : f < t)
  (ht : t < T) (hT : T ≤ n) {δ : Rat}
  (σ :
    Comp.Simu
      (Frm.Late.Ev Nat Unit Bool ⊕
        (Frm.Late.Dl Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕
            Frm.Late.QN Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕
          Empty)
      (Unit ⊕ (Unit ⊕ Frm.BD Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕ Empty)
      (Frm.EA Nat Bool Unit ⊕ Empty ⊕ Empty) (Frm.EC Nat (Option (Frm.Late.Twice.Key K)) Bool K ⊕ Empty ⊕ Empty))
  (hσ :
    Comp.Realizes δ
      (Frm.Late.Twice.real (List.range n) z (Frm.Late.Twice.pol T f)
        (Frm.Late.Twice.place f e (Frm.Quo.atLeast t) true))
      σ
      (Frm.ideal (Frm.Late.Twice.prg (List.range n) z)
        (Frm.Late.quorumPol (Frm.Late.Twice.pol T f) (Frm.Late.Twice.place f e (Frm.Quo.atLeast t) true)) (fun x => z)
        [] (Frm.Late.Twice.src Nat K))) :
  1 - 1 / ↑(Arith.card K) ≤ δ
-/
#guard_msgs in #check Frm.Late.Twice.named_fails
/-- info: 'Frm.Late.Twice.named_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.named_fails

-- Run the online variant without echo over F_open instead of the resource for verified sums, with one one-time slot of allowed
-- set W whose single map opens a key uniform over distinct values ks, also given by the source as public data. If i ∈ W is
-- honest and every allowed set has another honest member, every simulator for Exec errs by at least 1 − 1/|ks|.
/--
info: Frm.Ad.W.sums_needed {Pt K HX HY : Type} {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} {P : Frm.Pol Pt}
  (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false) (uY : List HY) (o0 : K) (B : Frm.BoxPar Pt K K)
  (hc : B.cor = P.cor) (hQ : B.Q W) (ha : B.adm [1] fun v => v 1) {δ : Rat}
  (two : ∀ (W' : List Pt), P.ok W' → ∃ j, j ∈ W' ∧ j ≠ i ∧ P.cor j = false)
  {σ :
    Comp.Simu (Pt × Frm.Act Unit Unit ⊕ (Frm.BN Pt (Frm.Lab Unit Unit) K K ⊕ Empty) ⊕ HX)
      (Unit ⊕ (Frm.BD Pt (Frm.Lab Unit Unit) K K ⊕ Empty) ⊕ HY) (Frm.EA Pt Unit Unit ⊕ Empty ⊕ HX)
      (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ (Frm.Ad.W.scheme (Frm.Ad.W.bare W Unit HX HY o0) P uY ((Frm.box B).on (Frm.Sum.vault Pt ks))) σ
      (Frm.ideal (Frm.Ad.W.bare W Unit HX HY o0) P B.x0 uY (Frm.Sum.vault Pt ks))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Ad.W.sums_needed
/-- info: 'Frm.Ad.W.sums_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.sums_needed

-- Run the online variant without echo, with Boolean inputs, over the resource for verified sums whose release test ignores the
-- input in the label, with one one-time slot of allowed set W whose map opens a key uniform over distinct values ks. If W has
-- exactly two honest members i ≠ j and every allowed set contains both, every simulator for Exec errs by at least 1 − 1/|ks|.
/--
info: Frm.Ad.W.input_needed {Pt K HX HY : Type} {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} {P : Frm.Pol Pt}
  (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false) (uY : List HY) (o0 : K) (B : Frm.BoxPar Pt K K)
  (hc : B.cor = P.cor) (hQ : B.Q W) (ha : B.adm [1] fun v => v 1) {δ : Rat} {j : Pt} (hj : j ∈ W) (cj : P.cor j = false)
  (ne : i ≠ j) (only : ∀ (k : Pt), k ∈ W → P.cor k = false → k = i ∨ k = j)
  (both : ∀ (W' : List Pt), P.ok W' → i ∈ W' ∧ j ∈ W')
  {σ :
    Comp.Simu (Pt × Frm.Act Unit Bool ⊕ (Frm.Ad.VN Pt (Frm.Lab Unit Bool) K K ⊕ Empty) ⊕ HX)
      (Unit ⊕ (Frm.Ad.VD Pt (Frm.Lab Unit Bool) K K ⊕ Empty) ⊕ HY) (Frm.EA Pt Bool Unit ⊕ Empty ⊕ HX)
      (Frm.EC Pt (Option K) Bool K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ (Frm.Ad.W.scheme (Frm.Ad.W.bare W Bool HX HY o0) P uY ((Frm.Ad.W.blind B).on (Frm.Sum.vault Pt ks)))
      σ (Frm.ideal (Frm.Ad.W.bare W Bool HX HY o0) P B.x0 uY (Frm.Sum.vault Pt ks))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Ad.W.input_needed
/-- info: 'Frm.Ad.W.input_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.input_needed

-- Take a source with key k uniform over |ks| distinct values, whose record 0's public data reveal k once, and the program
-- opening 0·k, then v·k for the reported first value v. Run as plain sums over F_sum with an allowed set containing an honest
-- member and admissible maps c·ξ, every simulator for the ideal execution errs by at least 1 − 1/|ks|.
/--
info: Frm.Sum.mask_needed_real {Pt K HX HY : Type} [Lean.Grind.CommRing K] {ks : List K} (hn : ks.Nodup) (hk : ks ≠ [])
  {W : List Pt} (nd : W.Nodup) {P : Frm.Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false)
  (uY : List HY) {δ : Rat} (B : Frm.BoxPar Pt K K) (hc : B.cor = P.cor) (ha : ∀ (c : K), B.adm [1] fun v => c * v 1)
  {σ :
    Comp.Simu
      (Pt × Frm.Sum.Act Unit Unit K ⊕
        ((Frm.BN Pt (Frm.Lab Unit Unit) K K ⊕ Frm.Sum.GN Pt (Frm.Lab Unit Unit) K K) ⊕ Empty) ⊕ HX)
      (Unit ⊕ ((Frm.BD Pt (Frm.Lab Unit Unit) K K ⊕ Frm.Sum.GD Pt (Frm.Lab Unit Unit) K K) ⊕ Empty) ⊕ HY)
      (Frm.EA Pt Unit Unit ⊕ Empty ⊕ HX) (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ
      (Frm.Sum.schemeS (Frm.Sum.leak W HX HY 0 1) (fun x => Frm.Sum.Kind.sum) P uY
        ((Frm.Sum.gbox B fun x => True).on (Frm.Sum.vault Pt ks)))
      σ (Frm.ideal (Frm.Sum.leak W HX HY 0 1) P B.x0 uY (Frm.Sum.vault Pt ks))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Sum.mask_needed_real
/-- info: 'Frm.Sum.mask_needed_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.mask_needed_real

-- Take j < n, a key k uniform over |ks| distinct values revealed once by record 0, and the program opening 0·k n times, then
-- vⱼ₊₁·k for the (j+1)-th reported value. If its last step is a plain sum, or a conditional sum whose test checks only claims
-- other than claim j+1, every simulator errs by at least 1 − 1/|ks|.
/--
info: Frm.Sum.claim_needed {Pt K HX HY : Type} [Lean.Grind.CommRing K] {ks : List K} (hn : ks.Nodup) (hk : ks ≠ [])
  {W : List Pt} (nd : W.Nodup) {P : Frm.Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false)
  (uY : List HY) {δ : Rat} {j n : Nat} (hj : j < n) (kind : Nat → Frm.Sum.Kind)
  (keep : List (Frm.Sum.Claim K K) → List (Frm.Sum.Claim K K)) (k1 : kind (n + 1) ≠ Frm.Sum.Kind.silent)
  (k2 : kind (n + 1) = Frm.Sum.Kind.gated → ∀ (cl : List (Frm.Sum.Claim K K)), cl.length = n → keep cl ⊆ cl.eraseIdx j)
  (B : Frm.BoxPar Pt K K) (hc : B.cor = P.cor) (ha : ∀ (c : K), B.adm [1] fun v => c * v 1)
  {σ :
    Comp.Simu
      (Pt × Frm.Sum.Act Unit Unit K ⊕
        ((Frm.BN Pt (Frm.Lab Unit Unit) K K ⊕ Frm.Sum.GN Pt (Frm.Lab Unit Unit) K K) ⊕ Empty) ⊕ HX)
      (Unit ⊕ ((Frm.BD Pt (Frm.Lab Unit Unit) K K ⊕ Frm.Sum.GD Pt (Frm.Lab Unit Unit) K K) ⊕ Empty) ⊕ HY)
      (Frm.EA Pt Unit Unit ⊕ Empty ⊕ HX) (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ
      (Frm.Sum.schemeS (Frm.Sum.leak W HX HY j n) kind P uY
        ((Frm.Sum.cbox B (fun x => True) keep).on (Frm.Sum.vault Pt ks)))
      σ (Frm.ideal (Frm.Sum.leak W HX HY j n) P B.x0 uY (Frm.Sum.vault Pt ks))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Sum.claim_needed
/-- info: 'Frm.Sum.claim_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.claim_needed

-- Let a key k be uniform over |ks| distinct values, revealed once by record 0, and let an independent mask u be uniform over a
-- nonempty list. The program opens 0, then v₁·k + u with v₁ reported, then u, all as plain sums over F_sum. If an allowed set
-- has an honest member, every simulator errs by at least 1 − 1/|ks|.
/--
info: Frm.Sum.mask_two_steps {Pt K HX HY : Type} [Lean.Grind.CommRing K] {ks : List K} (hn : ks.Nodup) (hk : ks ≠ [])
  {W : List Pt} (nd : W.Nodup) {P : Frm.Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false)
  (uY : List HY) {δ : Rat} {us : List K} (hu : us ≠ []) (B : Frm.BoxPar Pt (K × K) K) (hc : B.cor = P.cor)
  (ha : ∀ (c d : K), B.adm [1] fun v => c * (v 1).fst + d * (v 1).snd)
  {σ :
    Comp.Simu
      (Pt × Frm.Sum.Act Unit Unit K ⊕
        ((Frm.BN Pt (Frm.Lab Unit Unit) (K × K) K ⊕ Frm.Sum.GN Pt (Frm.Lab Unit Unit) (K × K) K) ⊕ Empty) ⊕ HX)
      (Unit ⊕ ((Frm.BD Pt (Frm.Lab Unit Unit) (K × K) K ⊕ Frm.Sum.GD Pt (Frm.Lab Unit Unit) (K × K) K) ⊕ Empty) ⊕ HY)
      (Frm.EA Pt Unit Unit ⊕ Empty ⊕ HX) (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ
      (Frm.Sum.schemeS (Frm.Sum.shared W Unit HX HY 2) (fun x => Frm.Sum.Kind.sum) P uY
        ((Frm.Sum.gbox B fun x => True).on (Frm.Sum.vaultM Pt ks us)))
      σ (Frm.ideal (Frm.Sum.shared W Unit HX HY 2) P B.x0 uY (Frm.Sum.vaultM Pt ks us))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Sum.mask_two_steps
/-- info: 'Frm.Sum.mask_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.mask_two_steps

-- This is a counterexample. Two one-time slots share one record, with a uniform key k from distinct ks and a uniform mask u.
-- Each opens 0, then v·k + u with v the reported, unchecked previous value, as plain sums over F_sum. If an allowed set W has
-- an honest member, every simulator realizing the ideal execution errs by at least 1 − 1/|ks|.
/--
info: Frm.Sum.mask_two_slots {Pt K HX HY : Type} [Lean.Grind.CommRing K] {ks : List K} (hn : ks.Nodup) (hk : ks ≠ [])
  {W : List Pt} (nd : W.Nodup) {P : Frm.Pol Pt} (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false)
  (uY : List HY) {δ : Rat} {us : List K} (hu : us ≠ []) (B : Frm.BoxPar Pt (K × K) K) (hc : B.cor = P.cor)
  (ha : ∀ (c d : K), B.adm [1] fun v => c * (v 1).fst + d * (v 1).snd)
  {σ :
    Comp.Simu
      (Pt × Frm.Sum.Act Bool Unit K ⊕
        ((Frm.BN Pt (Frm.Lab Bool Unit) (K × K) K ⊕ Frm.Sum.GN Pt (Frm.Lab Bool Unit) (K × K) K) ⊕ Empty) ⊕ HX)
      (Unit ⊕ ((Frm.BD Pt (Frm.Lab Bool Unit) (K × K) K ⊕ Frm.Sum.GD Pt (Frm.Lab Bool Unit) (K × K) K) ⊕ Empty) ⊕ HY)
      (Frm.EA Pt Unit Bool ⊕ Empty ⊕ HX) (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ
      (Frm.Sum.schemeS (Frm.Sum.shared W Bool HX HY 1) (fun x => Frm.Sum.Kind.sum) P uY
        ((Frm.Sum.gbox B fun x => True).on (Frm.Sum.vaultM Pt ks us)))
      σ (Frm.ideal (Frm.Sum.shared W Bool HX HY 1) P B.x0 uY (Frm.Sum.vaultM Pt ks us))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Sum.mask_two_slots
/-- info: 'Frm.Sum.mask_two_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.mask_two_slots

-- Take the online variant without echo, where a party begins on its own approval. The one-time program opens a key k drawn
-- uniformly from distinct ks over the resource that reveals an unsummed opening after one honest request. If an honest i ∈ W
-- approves and every allowed set has another honest member, every simulator for the ideal execution errs by at least 1 −
-- 1/|ks|.
/--
info: Frm.Ad.W.first_needed {Pt K HX HY : Type} {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} {P : Frm.Pol Pt}
  (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false) (uY : List HY) (o0 : K) (B : Frm.BoxPar Pt K K)
  (hc : B.cor = P.cor) (hQ : B.Q W) (ha : B.adm [1] fun v => v 1) {δ : Rat} {sum : Frm.Lab Unit Unit → Bool}
  (h1 : sum ((), (), 1) = false) (two : ∀ (W' : List Pt), P.ok W' → ∃ j, j ∈ W' ∧ j ≠ i ∧ P.cor j = false)
  {σ :
    Comp.Simu (Pt × Frm.Act Unit Unit ⊕ (Frm.Ad.VN Pt (Frm.Lab Unit Unit) K K ⊕ Empty) ⊕ HX)
      (Unit ⊕ (Frm.Ad.VD Pt (Frm.Lab Unit Unit) K K ⊕ Empty) ⊕ HY) (Frm.EA Pt Unit Unit ⊕ Empty ⊕ HX)
      (Frm.EC Pt (Option K) Unit K ⊕ Empty ⊕ HY)}
  (h :
    Comp.Realizes δ
      (Frm.Ad.W.scheme (Frm.Ad.W.bare W Unit HX HY o0) P uY ((Frm.Ad.W.mbox sum B).on (Frm.Sum.vault Pt ks))) σ
      (Frm.ideal (Frm.Ad.W.bare W Unit HX HY o0) P B.x0 uY (Frm.Sum.vault Pt ks))) :
  1 - (↑ks.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Ad.W.first_needed
/-- info: 'Frm.Ad.W.first_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.first_needed

/-! ## The condition on sets and quorums (Section 6) -/

-- Take Shamir shares of degree d with at most f corrupt parties, T ≥ d+f+1, pairwise invertible point differences, linear
-- allowed maps that include the echo and the maps of the program, and a source whose reads draw no coins. The honest network
-- runs with error 0 every session of positive depth on an allowed, duplicate-free W of at least T+f parties among which the
-- layer opens, that passes the parties' test on the holders of the slot and is approved by its honest members for all sets.
-- Those members form the quorum, and the outputs match the ideal sessions.
/--
info: Frm.Late.shamir_complete {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) {K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (use : List Pt → List Pt → Prop) (res : Pt → Bool) {bad : List Pt} {pt inv : Pt → K} {T d f : Nat}
  (hc : B.cor = P.cor) (hL : Frm.Lss.Linear K B) (hA : Frm.Late.Admits Γ B)
  (hd : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hb : ∀ (j : Pt), P.cor j = true → j ∈ bad)
  (h2 : bad.length ≤ f) (hT : d + f + 1 ≤ T) (uY : List HY) (S : Frm.Src Pt Pb X A C) (hS : Frm.Arr.Still S) :
  have Sh := Frm.Lss.shamir (fun x => 0) (fun x => d) pt inv fun x => bad;
  have Z := { use := use, quo := Frm.Quo.atLeast T, res := res, named := false };
  have ρ :=
    {
      may := fun q l =>
        (∃ H, Γ.W q.a q.p = some H ∧ use H q.W) ∧
          B.Q q.W ∧
            q.W.Nodup ∧
              P.ok q.W ∧
                T + f ≤ q.W.length ∧ q.V = Frm.honest P.cor q.W ∧ (∀ (i : Pt), i ∈ q.V → (i, q.m, none) ∈ l) ∧ 0 < q.d,
      ends := fun x x_1 => True, cap := none };
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S)
    (Frm.Late.netOn Γ P
      ((Frm.Lss.relay Sh B.cor (fun i r V e => (i, r, V, e)) A C).comp
        (((Frm.Lss.reading Pt Pt X A C).left Unit (List (Pt × Frm.Lss.Msg Pt Pt (Frm.Lab Sl In) X O))).right
          (Pt × Frm.Req Pt (Frm.Lab Sl In) X O × List Pt × (Pt → Pt → O)) Bool)))
    (Frm.Late.scheme Γ P Z uY (Frm.Quo.engine Sh B (Frm.Quo.atLeast T) ((Frm.Lss.deal Sh B.cor B.x0).on S)))
-/
#guard_msgs in #check Frm.Late.shamir_complete
/-- info: 'Frm.Late.shamir_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.shamir_complete

-- Schnorr on Shamir shares of degree 1 among five parties, one of them corrupt, with quorums of three and the test for at most
-- four holders: one system realizes the ideal execution with error 0, and the honest members of a set of four obtain a valid
-- signature with probability 1 while a corrupt member stays silent.
/--
info: Frm.Late.schnorr_quorum {F X Y In HX HY : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F Y]
  (G : Frm.Sig.Sigma F X Y In HX HY) {m g : Nat} {uY : List HY} {pt inv : Fin 5 → F}
  (h : Frm.Dl.Few 1 pt inv [0] Frm.Late.five.cor) (hY : uY ≠ []) (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (lt : g < m)
  {H W : List (Fin 5)} (use : Frm.Late.Among 4 H W) (a : In) (ok : Frm.Dl.Big 4 W) :
  have B := Frm.Late.Forge.lin F Frm.Late.five;
  have Sh := Frm.Dl.sham 1 pt inv [0];
  have Z := Frm.Late.under (Frm.Late.Among 4) (Frm.Quo.atLeast 3) false;
  have R :=
    Frm.Late.scheme (Frm.Sig.late G) Frm.Late.five Z uY
      (Frm.Quo.engine Sh B (Frm.Quo.atLeast 3) ((Frm.Lss.deal Sh B.cor 0).on (Frm.Late.Forge.src G m)));
  Comp.Realizes 0 R
      (Frm.Late.simOn (Frm.Sig.late G) Frm.Late.five Z B
        (Frm.Quo.sim Sh B.cor (Frm.Quo.atLeast 3) (Frm.Std.SA (Fin 5)) (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)))
      (Frm.ideal (Frm.Sig.late G) (Frm.Late.quorumPol Frm.Late.five Z) 0 uY (Frm.Late.Forge.src G m)) ∧
    (((Frm.Late.netOn (Frm.Sig.late G) Frm.Late.five
                    ((Frm.Lss.relay Sh B.cor (fun i r V e => (i, r, V, e)) (Frm.Std.SA (Fin 5))
                          (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)).comp
                      (((Frm.Lss.reading (Fin 5) (Fin 5) X (Frm.Std.SA (Fin 5)) (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)).left
                            Unit (List (Fin 5 × Frm.Lss.Msg (Fin 5) (Fin 5) (Frm.Lab Nat In) X (Y × X)))).right
                        (Fin 5 × Frm.Req (Fin 5) (Frm.Lab Nat In) X (Y × X) × List (Fin 5) × (Fin 5 → Fin 5 → Y × X))
                        Bool))).absorb
                (Frm.Late.signLate G Frm.Late.five.cor g H W (Frm.honest Frm.Late.five.cor W) a)).out
            R.sys).E
        Skel.ind =
      1
-/
#guard_msgs in #check Frm.Late.schnorr_quorum
/-- info: 'Frm.Late.schnorr_quorum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.schnorr_quorum

-- Assume the ordinary dealer, with coefficients from a U of total probability 1 and all parties in committee 0, linear allowed
-- maps, a dealable source, and quorums whose honest rows recover values. Then for any cap, the relay adapter serves the
-- resource for openings with delivery by quorums from the MPC layer with quorum delivery with error 0. Each allowed delivery is
-- achieved; this concerns delivery, not secrecy.
/--
info: Frm.Quo.quorum_serves_dealer {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Lss.Par Pt R K} {B : Frm.BoxPar Pt X O} {quo : List Pt → List Pt → Prop} (hQ : Frm.Quo.Enough S B quo)
  (hL : Frm.Lss.Linear K B) (cap : Option Nat) (Z : Frm.Src Pt Pb X A C) (N : Frm.Dl.Born Z.init Z.hon Z.adv)
  (hc : ∀ (i : Pt), S.com i = 0) {U : Skel.Dist (Nat → X)} (hU : U.mass = 1) :
  Comp.Realizes 0 ((Frm.Arr.fair B quo cap).on Z) (Frm.Lss.relay S B.cor (fun i r V e => (i, r, V, e)) A C)
    (Frm.Quo.engine S B quo (Frm.Dl.dealerG S B.cor U N))
-/
#guard_msgs in #check Frm.Quo.quorum_serves_dealer
/-- info: 'Frm.Quo.quorum_serves_dealer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Quo.quorum_serves_dealer

-- For natural numbers m, f and e, there exist a quorum size T and a set size w ≤ m with T + f ≤ w and m + f + e < 2T if and
-- only if m > 3f + e.
/--
info: Frm.Late.quorum_size_resets (m f e : Nat) : (∃ T w, w ≤ m ∧ T + f ≤ w ∧ m + f + e < 2 * T) ↔ 3 * f + e < m
-/
#guard_msgs in #check Frm.Late.quorum_size_resets
/-- info: 'Frm.Late.quorum_size_resets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.quorum_size_resets

-- Take the small example one-time program opening one of two uniform key halves in K, with any parties, holders, corrupt set,
-- resettable set and quorum rule. The ideal corrupt set is the same, and its allowed sets accept every input honest quorums
-- could echo. For 0 ≤ δ < 1 − 1/|K|, a simulator with error δ exists iff any two usable quorums share an honest, non-resettable
-- party.
/--
info: Frm.Late.Twice.meets_iff {K : Type} [Arith.FinT K] [Nonempty K] (z : K) {δ : Rat} {Pt : Type} (H : List Pt)
  (P P' : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (hP : Frm.Late.Counts true Bool P P' Z) (h0 : 0 ≤ δ)
  (h1 : δ < 1 - 1 / ↑(Arith.card K)) :
  (∃ σ,
      Comp.Realizes δ (Frm.Late.Twice.real H z P Z) σ
        (Frm.ideal (Frm.Late.Twice.prg H z) P' (fun x => z) [] (Frm.Late.Twice.src Pt K))) ↔
    Frm.Late.Meets (Frm.Late.Twice.prg H z) P Z
-/
#guard_msgs in #check Frm.Late.Twice.meets_iff
/-- info: 'Frm.Late.Twice.meets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.meets_iff

-- For the one-time program opening half a or b of a uniform key (a,b) ∈ K² on a one-bit input: n ≥ f+1 parties, f corrupt, e
-- honest resettable, allowed sets of at least f+1 distinct parties (threshold f+1), named approvals, delivery once all of W
-- asked. For 0 ≤ δ < 1 − 1/|K|, the protocol over the quorum resource realizes Exec within δ iff n = f+1 and e = 0.
/--
info: Frm.Late.Twice.all_but_one {K : Type} [Arith.FinT K] [Nonempty K] (z : K) {δ : Rat} {n f : Nat} (e : Nat)
  (hT : f + 1 ≤ n) (h0 : 0 ≤ δ) (h1 : δ < 1 - 1 / ↑(Arith.card K)) :
  (∃ σ,
      Comp.Realizes δ
        (Frm.Late.Twice.real (List.range n) z (Frm.Late.Twice.pol (f + 1) f)
          (Frm.Late.Twice.place f e Frm.Late.whole true))
        σ
        (Frm.ideal (Frm.Late.Twice.prg (List.range n) z) (Frm.Late.Twice.pol (f + 1) f) (fun x => z) []
          (Frm.Late.Twice.src Nat K))) ↔
    n = f + 1 ∧ e = 0
-/
#guard_msgs in #check Frm.Late.Twice.all_but_one
/-- info: 'Frm.Late.Twice.all_but_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.all_but_one

-- Consider threshold Schnorr over a linear φ with openings delivered to whole signer sets, parties that begin only if the
-- holders of the nonce are the first n parties, allowed sets of at least T distinct parties, f < T ≤ n, and f corrupt and e
-- resettable parties. If n+f+e < 2T, the forgery probability is at most the EUF-CMA advantage of an explicit reduction.
-- Otherwise, a nonce-reusing forger wins with probability at least 1−pr, where each challenge value has probability at most
-- pr.
/--
info: Frm.Late.Forge.forge_exact {K X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] {g N : Nat}
  {uY : List HY} {G : Frm.Sig.Sigma K X Y In HX HY} {n T f : Nat} (e : Nat) (hf : f < T) (hT : T ≤ n) {m₀ m₁ m₂ : In}
  {pr : Rat} (hg : g < N) (h1 : G.gen.mass = 1) (hX : G.uX ≠ []) (hY : uY ≠ [])
  (hp : ∀ (c : K), ((Skel.Dist.unif uY).Pr fun h => decide (G.chal h = c)) ≤ pr)
  (he : ∀ (y r : Y), G.enc y r m₀ ≠ G.enc y r m₁) (n0 : m₂ ≠ m₀) (n1 : m₂ ≠ m₁) :
  have P := Frm.Late.Twice.pol T f;
  have Z := Frm.Late.Forge.among n f e;
  (n + f + e < 2 * T →
      ∀
        (A :
          Skel.Prog
            (Frm.SH Nat In HX ⊕
              Frm.Late.Ev Nat Nat In ⊕
                (Frm.Late.Dl Nat (Frm.Lab Nat In) X (Y × X) ⊕
                    Frm.Late.QN Nat (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA Nat) ⊕
                  HX)
            (Frm.SB (Frm.Sig.Pub Nat Y) HY ⊕
              Unit ⊕ (Unit ⊕ Frm.BD Nat (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub Nat Y ⊕ Bool) ⊕ HY)
            (Nat × In × Y × X)),
        Frm.forge P true G.vf (Frm.Late.Forge.real G P Z N uY) A ≤
          Frm.cma G.alg G.vf uY
            (Frm.Ev.toCma
              (((Frm.Late.sim (Frm.Sig.late G) P Z (Frm.Late.Forge.lin K P) (Frm.Std.SA Nat)
                        (Frm.Sig.Pub Nat Y ⊕ Bool)).comp
                    (Frm.Std.simStd (Frm.Sig.late G) P Frm.Sig.mkSlot some N Frm.Sig.simLate)).absorb
                A))) ∧
    (2 * T ≤ n + f + e →
      1 - pr ≤
        Frm.forge P true G.vf (Frm.Late.Forge.real G P Z N uY)
          (Frm.Late.Forge.forger G P Z g (List.range n) (List.range T) (List.range T) (Frm.Late.Twice.other n T)
            (Frm.Late.Twice.other n T) f (if T < n then T else f) m₀ m₁ m₂))
-/
#guard_msgs in #check Frm.Late.Forge.forge_exact
/-- info: 'Frm.Late.Forge.forge_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Forge.forge_exact

-- Schnorr among five parties, sets of three or more, one corrupt party, no resets, on the standard source. If parties test for at most
-- four distinct holders, the forgery probability is at most the EUF-CMA advantage of an explicit reduction. If they test only
-- that the set lies among the holders, a forger that names all five wins with probability at least 1−pr, where each
-- challenge value has probability at most pr.
/--
info: Frm.Late.size_needed {F X Y In HX HY : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F Y]
  (G : Frm.Sig.Sigma F X Y In HX HY) {m g : Nat} {uY : List HY} {m₀ m₁ m₂ : In} {pr : Rat} (lt : g < m)
  (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (hY : uY ≠ [])
  (hp : ∀ (c : F), ((Skel.Dist.unif uY).Pr fun h => decide (G.chal h = c)) ≤ pr)
  (he : ∀ (y r : Y), G.enc y r m₀ ≠ G.enc y r m₁) (n0 : m₂ ≠ m₀) (n1 : m₂ ≠ m₁) :
  have Z := Frm.Late.under (Frm.Late.Among 4) Frm.Late.whole true;
  have Z' := Frm.Late.under (fun H W => W ⊆ H) Frm.Late.whole true;
  (∀
      (T :
        Skel.Prog
          (Frm.SH (Fin 5) In HX ⊕
            Frm.Late.Ev (Fin 5) Nat In ⊕
              (Frm.Late.Dl (Fin 5) (Frm.Lab Nat In) X (Y × X) ⊕
                  Frm.Late.QN (Fin 5) (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA (Fin 5)) ⊕
                HX)
          (Frm.SB (Frm.Sig.Pub (Fin 5) Y) HY ⊕
            Unit ⊕ (Unit ⊕ Frm.BD (Fin 5) (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub (Fin 5) Y ⊕ Bool) ⊕ HY)
          (Fin 5 × In × Y × X)),
      Frm.forge Frm.Late.five true G.vf (Frm.Late.Forge.real G Frm.Late.five Z m uY) T ≤
        Frm.cma G.alg G.vf uY
          (Frm.Ev.toCma
            (((Frm.Late.sim (Frm.Sig.late G) Frm.Late.five Z (Frm.Late.Forge.lin F Frm.Late.five) (Frm.Std.SA (Fin 5))
                      (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)).comp
                  (Frm.Std.simStd (Frm.Sig.late G) Frm.Late.five Frm.Sig.mkSlot some m Frm.Sig.simLate)).absorb
              T))) ∧
    1 - pr ≤
      Frm.forge Frm.Late.five true G.vf (Frm.Late.Forge.real G Frm.Late.five Z' m uY)
        (Frm.Late.Forge.forger G Frm.Late.five Z' g [0, 1, 2, 3, 4] [0, 1, 2] [0, 1, 2] [0, 3, 4] [0, 3, 4] 1 3 m₀ m₁
          m₂)
-/
#guard_msgs in #check Frm.Late.size_needed
/-- info: 'Frm.Late.size_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.size_needed

-- This counterexample drops the condition that quorums have more than deg c honest members. Over a field with distinct nonzero
-- points, let an allowed quorum V of committee c within W have at least deg c+1 distinct members, 1 to deg c of them honest. If
-- the request is allowed and linear and v ≠ 0, the Shamir MPC layer with quorum delivery realizes F_open with quorums over the
-- all-zero source only with error at least 1.
/--
info: Frm.Quo.shamir_few {Pt L X O : Type} {B : Frm.BoxPar Pt X O} {quo : List Pt → List Pt → Prop} {F : Type}
  [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F}
  {bad : Nat → List Pt} {δ : Rat} (h0 : B.x0 = 0) (hu : ∀ (i : Pt), inv i * pt i = 1)
  (hd : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {r : Frm.Req Pt L X O} {V : List Pt} {c : Nat}
  (hn : V.Nodup) (hW : ∀ (j : Pt), j ∈ V → com j = c) (hl : deg c + 1 ≤ V.length) (hs : V ⊆ r.W) (hV : quo r.W V)
  (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Frm.Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ V)
  (hc : B.cor i = false) (few : (List.filter (fun j => !B.cor j) V).length ≤ deg c)
  {τ :
    Comp.Simu (Frm.Quo.QA Pt Pt L X O (Frm.Lss.DN Pt X ⊕ Empty)) (Frm.Lss.EC Pt Pt L X O (Option (Pt → X) ⊕ Empty))
      (Frm.Late.QN Pt L X O ⊕ Empty) (Frm.BD Pt L X O ⊕ Empty)}
  (h :
    Comp.Realizes δ
      (Frm.Quo.engine (Frm.Lss.shamir com deg pt inv bad) B quo
        ((Frm.Lss.deal (Frm.Lss.shamir com deg pt inv bad) B.cor B.x0).on (Frm.Lss.const Pt B.x0)))
      τ ((Frm.Late.qbox B quo).on (Frm.Lss.const Pt B.x0))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Quo.shamir_few
/-- info: 'Frm.Quo.shamir_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Quo.shamir_few

/-! ## Protocols with sums (Section 6) -/

-- If each step of the program makes at most L calls of H, the simulator for late signer sets with sums makes, per call, at most
-- L calls of H for a party event, one bind and one opn for an allow or look, one call for a source or H call, and none for a
-- delivery list.
/--
info: Frm.Late.Sum.sim_cost {Pt Pb In Sl X O HX HY A C : Type} (sum : Frm.Lab Sl In → Bool)
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt)
  (B : Frm.BoxPar Pt X O) (h b o : Nat) (c : A → Nat) :
  (Frm.Late.Sum.sim sum Γ P Z B A C).Cost
    (Sum.elim (fun x => h * L) (Sum.elim (Sum.elim (fun x => 0) (Sum.elim (fun x => b + o) c)) fun x => h))
    (Frm.iCost h b o c)
-/
#guard_msgs in #check Frm.Late.Sum.sim_cost
/-- info: 'Frm.Late.Sum.sim_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.sim_cost

-- The same count for late signer sets with sums, over a whole run and for any simulator σ of the layer: a distinguisher that
-- costs at most n, at hL+b+o per event of a process, h per call of H and nothing per call to the layer, costs at most n with
-- the simulators inside, at h per call of H, b per Bind and o per Open. Calls at the honest interface keep their price, and
-- calls at the source are free.
/--
info: Frm.Late.Sum.sum_budget {Pt Pb In Sl X O HX HY A C A' C' H B' α : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (h b o : Nat) (sum : Frm.Lab Sl In → Bool) (hL : Γ.Calls L) (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt)
  (B : Frm.BoxPar Pt X O)
  (σ : Comp.Simu A' C' (Frm.Ad.VN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.Ad.VD Pt (Frm.Lab Sl In) X O ⊕ C)) (cH : H → Nat)
  {T :
    Skel.Prog (H ⊕ Frm.Late.Ev Pt Sl In ⊕ (Frm.Late.Dl Pt (Frm.Lab Sl In) X O ⊕ A') ⊕ HX) (B' ⊕ Unit ⊕ (Unit ⊕ C') ⊕ HY)
      α}
  {n : Nat}
  (hT : Skel.Prog.Budget (Sum.elim cH (Sum.elim (fun x => h * L + (b + o)) (Sum.elim (fun x => 0) fun x => h))) T n) :
  Skel.Prog.Budget (Sum.elim cH (Frm.iCost h b o fun x => 0))
    (((((σ.right (Frm.Late.Dl Pt (Frm.Lab Sl In) X O) Unit).left HX HY).right (Frm.Late.Ev Pt Sl In) Unit).comp
          (Frm.Late.Sum.sim sum Γ P Z B A C)).absorb
      T)
    n
-/
#guard_msgs in #check Frm.Late.Sum.sum_budget
/-- info: 'Frm.Late.Sum.sum_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.sum_budget

-- If the fair resource delivering openings to quorums within ρ's cap, over a source with pure honest reads, realizes MPC layer
-- R with error δ, the corrupt sets agree, and every call ρ permits fits and opens only allowed maps, then the session
-- resource realizes late signer sets with sums over R, error δ, through the honest network.
/--
info: Frm.Late.Sum.complete_on {Pt Pb In Sl X O HX HY A C A' C' : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (uY : List HY) (S : Frm.Src Pt Pb X A C)
  (hS : Frm.Arr.Still S) (ρ : Frm.Arr.Rule Pt Pb In Sl O)
  (hρ :
    ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)),
      ρ.may q l → Frm.Late.Fits Γ q P Z B l ∧ Frm.Late.Sum.Opens Γ B q)
  {δ : Rat} {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {ν : Comp.Simu (Frm.Req Pt (Frm.Lab Sl In) X O × List Pt ⊕ A) (O ⊕ C) A' C'}
  (h : Comp.Realizes δ ((Frm.Arr.fair B Z.quo ρ.cap).on S) ν R) :
  Comp.Realizes δ (Frm.Arr.sessions Γ P.cor ρ B.x0 uY S) (Frm.Late.Sum.netOn Γ P.cor ν) (Frm.Late.Sum.scheme Γ P Z uY R)
-/
#guard_msgs in #check Frm.Late.Sum.complete_on
/-- info: 'Frm.Late.Sum.complete_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.complete_on

-- Suppose the resource for openings R does not stop on honest calls, nor on adversary calls allowed by okA at cost c within
-- budget n. Then the protocol with sums over R and a random oracle does not stop on honest calls or on adversary calls within
-- budget n. Network events, deliveries and hash calls cost nothing; answers are unconstrained.
/--
info: Frm.Late.Sum.scheme_live {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) {uY : List HY} (h : uY ≠ []) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Comp.Live R Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.Late.Sum.scheme Γ P Z uY R) Frm.any Frm.anyA
    (Sum.elim Frm.any (Sum.elim (Sum.elim Frm.any okA) Frm.any))
    (Sum.elim (fun x => 0) (Sum.elim (Sum.elim (fun x => 0) c) fun x => 0)) n
-/
#guard_msgs in #check Frm.Late.Sum.scheme_live
/-- info: 'Frm.Late.Sum.scheme_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.scheme_live

-- Assume at most f corrupt parties, invertible points and differences, opening sets of ≥ f+1 distinct parties, linear allowed
-- maps, delivery to whole sets, and ρ permitting, with cap n, only fitting calls that open allowed maps. Then
-- sessions over a dealable source realize, error 0, via the network simulator, the sum protocol over the degree-f Shamir MPC
-- layer with MACs, pads, n checks.
/--
info: Frm.Late.Sum.ordinary_complete {Pt F Pb In Sl X O HX HY A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O]
  {lam N f : Nat} {pt inv : Pt → F} {bad : List Pt} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hq : Z.quo = Frm.Late.whole)
  (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B)
  (n : Nat) (U : Frm.Mac.Vs.Lists Pt F X O lam N) (uY : List HY) {Y : Frm.Src Pt Pb X A C}
  (D : Frm.Dl.Born Y.init Y.hon Y.adv) (ρ : Frm.Arr.Rule Pt Pb In Sl O) (hn : ρ.cap = some n)
  (hρ :
    ∀ (q : Frm.Arr.Call Pt Pb In Sl O) (l : List (Frm.Appr Pt In)),
      ρ.may q l → Frm.Late.Fits Γ q P Z B l ∧ Frm.Late.Sum.Opens Γ B q) :
  Comp.Realizes 0 (Frm.Arr.sessions Γ P.cor ρ B.x0 uY Y)
    (Frm.Late.Sum.netOn Γ P.cor
      ((Frm.Mac.Vs.relay B.cor).comp
        (((Frm.Mac.Vs.auAdder (Frm.Lab Sl In) O lam (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv []))
                  B.cor A C).left
              Unit (List (Pt × Frm.Req Pt (Frm.Lab Sl In) X O))).right
          (Frm.Mac.Vs.VQ Pt (Frm.Lab Sl In) X O lam) (Frm.Mac.Vs.VA F X lam))))
    (Frm.Late.Sum.scheme Γ P Z uY (Frm.Mac.Vs.ordinaryVs f pt inv B n U D))
-/
#guard_msgs in #check Frm.Late.Sum.ordinary_complete
/-- info: 'Frm.Late.Sum.ordinary_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.ordinary_complete

-- Schnorr with m nonces on verified sums from the ordinary dealer among five parties, one of them corrupt, with sets of three or
-- more and the test for at most four holders: one system realizes the ideal execution with error n·|F|^(−λ), and each such set
-- among at most four named holders obtains a valid signature with probability 1 if the cap n allows three deliveries to each
-- honest member.
/--
info: Frm.Late.Sum.schnorr_sum {F X Y In HX HY : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F Y]
  (G : Frm.Sig.Sigma F X Y In HX HY) {m g : Nat} {uY : List HY} {pt inv : Fin 5 → F}
  (h : Frm.Dl.Few 1 pt inv [0] Frm.Late.five.cor) (hY : uY ≠ []) (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (lt : g < m)
  {H W : List (Fin 5)} (use : Frm.Late.Among 4 H W) (a : In) {lam n : Nat}
  (U : Frm.Mac.Vs.Lists (Fin 5) F X (Y × X) lam (m + 1)) (ok : Frm.Dl.Big 3 W)
  (hn : (Frm.honest Frm.Late.five.cor W).length * 3 ≤ n) :
  have B := Frm.Mac.Vs.capBox F Frm.Late.five.cor Frm.Late.five.ok (m + 1);
  have Z := Frm.Late.under (Frm.Late.Among 4) Frm.Late.whole true;
  have D := Frm.Dl.stdBorn G.gen G.alg.pub (fun x => Skel.Dist.unif G.uX) Frm.Sig.mkSlot m;
  have R := Frm.Late.Sum.scheme (Frm.Sig.late G) Frm.Late.five Z uY (Frm.Mac.Vs.ordinaryVs 1 pt inv B n U D);
  Comp.Realizes (↑n * (↑U.fld.length)⁻¹ ^ lam) R
      (((((Frm.Mac.Vs.simVs (Frm.Lab Nat In) 1 pt inv [0] B.cor n U D.born).right
                    (Frm.Late.Dl (Fin 5) (Frm.Lab Nat In) X (Y × X)) Unit).left
                HX HY).right
            (Frm.Late.Ev (Fin 5) Nat In) Unit).comp
        (Frm.Late.Sum.sim (fun x => true) (Frm.Sig.late G) Frm.Late.five Z B (Frm.Std.SA (Fin 5))
          (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)))
      (Frm.ideal (Frm.Sig.late G) Frm.Late.five 0 uY (Frm.Late.Forge.src G m)) ∧
    (((Frm.Late.Sum.netOn (Frm.Sig.late G) Frm.Late.five.cor
                    ((Frm.Mac.Vs.relay B.cor).comp
                      (((Frm.Mac.Vs.auAdder (Frm.Lab Nat In) (Y × X) lam (Frm.Dl.sham 1 pt inv [])
                                (Frm.Sum.coOf (Frm.Dl.sham 1 pt inv [])) B.cor (Frm.Std.SA (Fin 5))
                                (Frm.Sig.Pub (Fin 5) Y ⊕ Bool)).left
                            Unit (List (Fin 5 × Frm.Req (Fin 5) (Frm.Lab Nat In) X (Y × X)))).right
                        (Frm.Mac.Vs.VQ (Fin 5) (Frm.Lab Nat In) X (Y × X) lam) (Frm.Mac.Vs.VA F X lam)))).absorb
                (Frm.Late.signLate G Frm.Late.five.cor g H W W a)).out
            R.sys).E
        Skel.ind =
      1
-/
#guard_msgs in #check Frm.Late.Sum.schnorr_sum
/-- info: 'Frm.Late.Sum.schnorr_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.schnorr_sum

-- Small example: n parties, the first f corrupt, the next e resettable, f<T≤n. Inputs 0 and 1 of one slot open the halves of a
-- uniform key in K², whose public data is the whole key, readable once. The protocol with sums realizes Exec with error 0 if
-- n+f+e<2T; otherwise every simulator has error at least 1−1/|K|.
/--
info: Frm.Late.Sum.sum_exact {K : Type} [Arith.FinT K] (z : K) [Nonempty K] {n T f : Nat} (e : Nat) (hf : f < T)
  (hT : T ≤ n) :
  have Γ := Frm.Late.Twice.prg (List.range n) z;
  have P := Frm.Late.Twice.pol T f;
  have Z := Frm.Late.Twice.place f e Frm.Late.whole true;
  have I := Frm.ideal Γ P (fun x => z) [] (Frm.Late.Twice.src Nat K);
  (n + f + e < 2 * T →
      Comp.Realizes 0 (Frm.Late.Sum.halves (List.range n) z P Z)
        (Frm.Late.Sum.sim (fun x => true) Γ P Z (Frm.Late.Twice.par z P) Empty Empty) I) ∧
    (2 * T ≤ n + f + e →
      ∀ (δ : Rat)
        (σ :
          Comp.Simu
            (Frm.Late.Ev Nat Unit Bool ⊕
              (Frm.Late.Dl Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕
                  Frm.Ad.VN Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕
                Empty)
            (Unit ⊕ (Unit ⊕ Frm.Ad.VD Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕ Empty)
            (Frm.EA Nat Bool Unit ⊕ Empty ⊕ Empty) (Frm.EC Nat (Option (Frm.Late.Twice.Key K)) Bool K ⊕ Empty ⊕ Empty)),
        Comp.Realizes δ (Frm.Late.Sum.halves (List.range n) z P Z) σ I → 1 - 1 / ↑(Arith.card K) ≤ δ)
-/
#guard_msgs in #check Frm.Late.Sum.sum_exact
/-- info: 'Frm.Late.Sum.sum_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.sum_exact

/-! ## Input-free openings (Section 7) -/

-- If an MPC layer does not stop on honest queries, nor on allowed adversary queries within a budget, then input-free openings
-- over it do not stop on any honest query, any network query (at cost 0), or the same adversary queries within the same budget.
-- Nothing is said about the outputs.
/--
info: Frm.Pub.publish_live {Pt Pb L X O A C : Type} (Z : Frm.Pub.Par X O) (B : Frm.BoxPar Pt X O)
  {R : Comp.Res (Frm.BH Pt (L ⊕ Nat) X O) (Frm.BB Pb O) A C} {okA : A → Prop} {c : A → Nat} {n : Nat}
  (l : Comp.Live R Frm.any Frm.anyA okA c n) :
  Comp.Live ((Frm.Pub.publish Z B).on R) Frm.any Frm.anyA (Sum.elim Frm.any okA) (Sum.elim (fun x => 0) c) n
-/
#guard_msgs in #check Frm.Pub.publish_live
/-- info: 'Frm.Pub.publish_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.publish_live

-- Suppose the fair-release resource with cap on the standard source realizes R with error δ. Publishing over R, where W's
-- honest members ask for and take record g+1's value φ (g<n) and then open an allowed r on records 0 and g+1 released to quorum
-- W with cap ≥ 2·|honest W|, gives honest i (pub k, φ(k,x), r(k,x)) with probability ≥ ideal − δ.
/--
info: Frm.Pub.publish_opens {Pt Pb L X O A' C' : Type} {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n g : Nat} {quo : List Pt → List Pt → Prop} {cap : Option Nat} {δ : Rat} (Z : Frm.Pub.Par X O)
  (B : Frm.BoxPar Pt X O) (hB : B.Reads) (hg : g < n) {φ : (Nat → X) → O} (h0 : Z.ψ 0 = none)
  (hφ : Z.ψ (g + 1) = some φ) (hG : ∀ (d : Nat), d ∈ Z.D (g + 1) → d = 0 ∨ d = g + 1) (ha : B.adm (Z.D (g + 1)) φ)
  {r : Frm.Req Pt L X O} (hr : ∀ (d : Nat), d ∈ r.G → d = 0 ∨ d = g + 1) (ar : B.adm r.G r.fn) (hQ : B.Q r.W)
  (hq : quo r.W r.W) {i : Pt} (hi : i ∈ Frm.honest B.cor r.W)
  (hc : Frm.Arr.Within cap ((Frm.honest B.cor r.W).length + (Frm.honest B.cor r.W).length))
  {R : Comp.Res (Frm.BH Pt (L ⊕ Nat) X O) (Frm.BB Pb O) A' C'}
  {ν : Comp.Simu (Frm.Req Pt (L ⊕ Nat) X O × List Pt ⊕ Frm.Std.SA Pt) (O ⊕ Pb ⊕ Bool) A' C'}
  (h : Comp.Realizes δ ((Frm.Arr.fair B quo cap).on (Frm.Std.stdSrc gen pub D mk n)) ν R) :
  Skel.Close δ
    (gen.bind fun k =>
      Skel.Dist.map
        (fun x =>
          (Sum.inl (pub k),
            [Sum.inl (Frm.BB.pub (some (mk r.W, some (φ (Frm.Std.two k x))))),
              Sum.inl (Frm.BB.val (some (r.fn (Frm.Std.two k x))))]))
        (D k))
    (((ν.right (Pt × Frm.Pub.Act Pt) Unit).absorb (Frm.Pub.pubOpen Z g φ r i)).out ((Frm.Pub.publish Z B).on R).sys)
-/
#guard_msgs in #check Frm.Pub.publish_opens
/-- info: 'Frm.Pub.publish_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.publish_opens

-- Over a field K, three kinds of map are K-linear and read only the key record and the slot's record, for every hash answer:
-- the published map sending a slot's first component k to k·g, the map s = h·a + r·b of the ECDSA program with public R, and
-- both maps (R = k·g, then s) of the ECDSA program with late R.
/--
info: Frm.Pub.ecdsa_admitted {K In HX HY Pt G : Type} [Lean.Grind.Field K] [Frm.Mod K G] (g : G) (conv : G → K) (pt : In → HX)
  (hs : HY → K) :
  (∀ (j : Nat) (φ : (Nat → K × K × K) → G × K),
      (Frm.Pub.ecdsaZ g).ψ j = some φ → Frm.Lin K ((Frm.Pub.ecdsaZ g).D j) φ) ∧
    Frm.Key.Maps (Frm.Inv.ecdsaP conv pt hs) (Frm.Lin K) ∧ Frm.Key.Maps (Frm.Key.Ecdsa.prg g conv pt hs) (Frm.Lin K)
-/
#guard_msgs in #check Frm.Pub.ecdsa_admitted
/-- info: 'Frm.Pub.ecdsa_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.ecdsa_admitted

-- Over a commutative ring K with a linear Σ-map, two kinds of map are K-linear and read only their listed records, for every
-- hash answer: the published map sending a slot's nonce pair (d,e) to ((the Σ-map of d, the Σ-map of e),0), reading that slot
-- alone, and the two-nonce program's signing map z = d + ρe + h·x, reading the key and the slot.
/--
info: Frm.Pub.pair_admitted {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) :
  (∀ (g : Nat) (φ : (Nat → X × X) → (Y × Y) × X),
      (Frm.Pub.pairZ S).ψ g = some φ → Frm.Lin K ((Frm.Pub.pairZ S).D g) φ) ∧
    Frm.Key.Maps (Frm.Sig.pair S enc₂) (Frm.Lin K)
-/
#guard_msgs in #check Frm.Pub.pair_admitted
/-- info: 'Frm.Pub.pair_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.pair_admitted

-- For a Σ-structure with a K-linear map X → Y, every map the public openings publish, v ↦ (the Σ-map of r, 0) on an odd record
-- holding a nonce r, and every map of the seeded Schnorr program, v ↦ (0, s) and then v ↦ (0, r + s + c·x), is K-linear and
-- reads only its own records. This is a side condition and claims no security.
/--
info: Frm.Pub.seeded_admitted {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) :
  (∀ (g : Nat) (φ : (Nat → X) → Y × X), (Frm.Pub.nonces S).ψ g = some φ → Frm.Lin K ((Frm.Pub.nonces S).D g) φ) ∧
    Frm.Key.Maps (Frm.Sig.seeded S) (Frm.Lin K)
-/
#guard_msgs in #check Frm.Pub.seeded_admitted
/-- info: 'Frm.Pub.seeded_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.seeded_admitted

-- Suppose parties take the published value set by the adversary instead of opening it through the resource for openings on the
-- standard source. Assume g < n, key and slot draws of total probability 1, two distinct parties and two distinct values. Then
-- realizing the resource for openings over any source, with any simulator, has error at least 1.
/--
info: Frm.Pub.unchecked_fails {Pt Pb L X O A C : Type} {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n g : Nat} {δ : Rat} (Z : Frm.Pub.Par X O) (B : Frm.BoxPar Pt X O) (hg : g < n)
  (h1 : gen.mass = 1) (hD : ∀ (k : X), gen.Supp k → (D k).mass = 1) {i j : Pt} (ij : i ≠ j) {v v' : O} (hv : v ≠ v')
  (S : Frm.Src Pt (Pb × Option O) X A C)
  (σ :
    Comp.Simu (Pt × Nat × O ⊕ Frm.BN Pt (L ⊕ Nat) X O ⊕ Frm.Std.SA Pt) (Unit ⊕ Frm.BD Pt (L ⊕ Nat) X O ⊕ Pb ⊕ Bool)
      (Frm.BN Pt L X O ⊕ A) (Frm.BD Pt L X O ⊕ C))
  (h :
    Comp.Realizes δ ((Frm.Pub.trusting Z B).on ((Frm.box B).on (Frm.Std.stdSrc gen pub D mk n))) σ ((Frm.box B).on S)) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Pub.unchecked_fails
/-- info: 'Frm.Pub.unchecked_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.unchecked_fails

/-! ## Resharing (Section 7) -/

-- For any target O, run resharing with its tag resource over a resource that realizes with error δ the resource for openings
-- of linear maps into X′ × O over a masked source. Take a request reading record 0, the key, among a set containing an honest
-- old and an honest new party. After any interaction, a party's request for its output returns a value with probability at
-- most δ.
/--
info: Frm.Key.mixed_silent {Pt Pb L X X' O A C A' C' K α : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K X']
  [Frm.Mod K O] {δ : Rat} {pr : X' → X} {D : Skel.Dist X'} (p : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop}
  {S : Frm.Src Pt Pb X' A C} {r : Frm.Req Pt L X O}
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O)) (Frm.BB Pb (X' × O)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O) ⊕ Pt ⊕ A)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O) ⊕ Unit ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K cor Q)).on ((Frm.Key.masked D p).on S))) (hG : 0 ∈ r.G)
  {a b : Pt} (ha : a ∈ r.W ∧ cor a = false ∧ nw a = false) (hb : b ∈ r.W ∧ cor b = false ∧ nw b = true)
  (T :
    Skel.Prog (Frm.BH Pt L X O ⊕ Empty ⊕ Pt × Frm.Key.RAct Pt Pb X' ⊕ A' ⊕ Unit)
      (Frm.BB Pb O ⊕ Empty ⊕ Bool ⊕ C' ⊕ List (Pt × Frm.Key.Tg Pt Pb X')) α)
  (i : Pt) : Frm.Ev.pr (Frm.Key.reshWide K pr cor nw Q R) (Frm.Key.thenGet T i r) ≤ δ
-/
#guard_msgs in #check Frm.Key.mixed_silent
/-- info: 'Frm.Key.mixed_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.mixed_silent

-- Let the target O hold a copy of X through e, as a product with X does. Let key reads be deterministic, let give create the
-- key holders, let the mask have mass 1, and let ν over R be δ-close to the fair configuration. Let W and r.W be allowed whole
-- quorums, whose honest members are old and new, with one in W. Let the cap cover both honest counts and the linear map read
-- only the key. Then handover gives an honest i ∈ r.W the key's public part and the map's value, except with probability δ.
/--
info: Frm.Key.reshare_done {Pt Pb L X O A C K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (e : Frm.Key.Code K X O) {D : Skel.Dist X} (hD : D.mass = 1) (p : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop}
  {W : List Pt} {r : Frm.Req Pt L X O} {i : Pt} {quo : List Pt → List Pt → Prop} {cap : Option Nat}
  {S : Frm.Src Pt Pb X A C} {give : Pt → A} {key : S.σ → Pb × X} {has : S.σ → Pt → Prop}
  (hS : Frm.Key.Keyed S give key has) (h : Frm.Key.Move K cor nw Q quo cap W r i) {A' C' : Type} {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt L X O) X O) (Frm.BB Pb O) A' C'}
  {ν : Comp.Simu (Frm.Req Pt (Frm.Key.RL Pt L X O) X O × List Pt ⊕ Pt ⊕ A) (O ⊕ Unit ⊕ C) A' C'}
  (hν : Comp.Le δ ((Frm.Arr.fair (Frm.Key.linBox K cor Q) quo cap).on ((Frm.Key.masked D p).on S)) (ν.on R)) :
  Skel.Close δ (Skel.Dist.map (fun s => some ((key s).fst, r.fn fun x => (key s).snd)) S.init)
    ((((ν.left Unit (List (Pt × Frm.Key.Tg Pt Pb X))).right (Pt × Frm.Key.RAct Pt Pb X) Bool).absorb
          (Frm.Key.handover give e W r i)).out
      (Frm.Key.withResh e cor nw Q R).sys)
-/
#guard_msgs in #check Frm.Key.reshare_done
/-- info: 'Frm.Key.reshare_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_done

-- The same for any target O, over a layer that opens into X′ × O, with records read through a linear map pr: the schedule
-- handoverWide gives an honest i ∈ r.W the key's public part and the map's value on pr(key), except with probability δ.
/--
info: Frm.Key.wide_done {Pt Pb L X X' O A C A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K X'] [Frm.Mod K O]
  {δ : Rat} {pr : X' → X} {D : Skel.Dist X'} (p : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop}
  {S : Frm.Src Pt Pb X' A C} {r : Frm.Req Pt L X O}
  (hp : ∀ (a b : X') (r : K), pr (a + Frm.Mod.smul r b) = pr a + Frm.Mod.smul r (pr b)) (hD : D.mass = 1)
  {give : Pt → A} {key : S.σ → Pb × X'} {has : S.σ → Pt → Prop} (hS : Frm.Key.Keyed S give key has)
  {quo : List Pt → List Pt → Prop} {cap : Option Nat} {W : List Pt} {i : Pt} (h : Frm.Key.Move K cor nw Q quo cap W r i)
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O)) (Frm.BB Pb (X' × O)) A' C'}
  {ν :
    Comp.Simu (Frm.Req Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O) × List Pt ⊕ Pt ⊕ A)
      (X' × O ⊕ Unit ⊕ C) A' C'}
  (hν : Comp.Le δ ((Frm.Arr.fair (Frm.Key.linBox K cor Q) quo cap).on ((Frm.Key.masked D p).on S)) (ν.on R)) :
  Skel.Close δ (Skel.Dist.map (fun s => some ((key s).fst, r.fn fun x => pr (key s).snd)) S.init)
    (((((ν.left Unit (List (Pt × Frm.Key.Tg Pt Pb X'))).right (Pt × Frm.Key.RAct Pt Pb X') Bool).right Empty
              Empty).absorb
          (Frm.Key.handoverWide K pr give W r i)).out
      (Frm.Key.reshWide K pr cor nw Q R).sys)
-/
#guard_msgs in #check Frm.Key.wide_done
/-- info: 'Frm.Key.wide_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.wide_done

-- Let the target O hold a copy of X through e, and let R be a resource for openings on resharing labels that does not stop on
-- honest calls and, within budget n, on adversary calls allowed by okA at cost c. Then resharing over R in parallel with the
-- tag board does not stop on these calls, with its deal, tell and take commands and tag reads free. It does not say that
-- resharing succeeds.
/--
info: Frm.Key.reshare_live {Pt Pb L X O A C K : Type} {okA : A → Prop} {c : A → Nat} {n : Nat} [Lean.Grind.CommRing K]
  [Frm.Mod K X] [Frm.Mod K O] (e : Frm.Key.Code K X O) (cor nw : Pt → Bool) (Q : List Pt → Prop)
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt L X O) X O) (Frm.BB Pb O) A C} (l : Comp.Live R Frm.any Frm.anyA okA c n) :
  Comp.Live (Frm.Key.withResh e cor nw Q R) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim okA Frm.any))
    (Sum.elim (fun x => 0) (Sum.elim c fun x => 0)) n
-/
#guard_msgs in #check Frm.Key.reshare_live
/-- info: 'Frm.Key.reshare_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_live

-- Resharing for any target O over Shamir openings into X × O, with a mask of total probability 1 and uniform coins: in the
-- fixed-schedule handover, whose relay delivers corrupt members' true shares, honest new member i outputs (pub k, r.fn(k)) for
-- k ← gen with error 0, given points with invertible differences within a committee, allowed sets without repeats within one
-- committee c with over deg c honest members, W with an honest member, and r.fn linear on the key alone.
/--
info: Frm.Dl.two_committees_done {Pt K Pb L X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {M : Skel.Dist X}
  (hM : M.mass = 1) (p : Pb) {cor nw : Pt → Bool} (deg : Nat → Nat) (pt inv : Pt → K)
  (ap : ∀ (i j : Pt), i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1) {Q : List Pt → Prop}
  (hQ :
    ∀ (W : List Pt),
      Q W →
        W.Nodup ∧ ∃ c, (∀ (j : Pt), j ∈ W → (nw j).toNat = c) ∧ deg c + 1 ≤ (List.filter (fun j => !cor j) W).length)
  {u : List X} (hm : ∀ (x : X), x ∈ u) (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb)
  (n : Nat) {W : List Pt} {r : Frm.Req Pt L X O} {i : Pt} (h : Frm.Key.Move K cor nw Q Frm.Late.whole none W r i) :
  have S := Frm.Lss.shamir (fun i => (nw i).toNat) deg pt inv fun x => [];
  Skel.Close 0 (Skel.Dist.map (fun k => some (pub k, r.fn fun x => k)) gen)
    ((((((Frm.Lss.relay S cor (fun i r x e => (i, r, e)) (Pt ⊕ Frm.Std.SA Pt) (Unit ⊕ Pb ⊕ Bool)).left Unit
                      (List (Pt × Frm.Key.Tg Pt Pb X))).right
                  (Pt × Frm.Key.RAct Pt Pb X) Bool).right
              Empty Empty).absorb
          (Frm.Key.handoverWide K id Frm.Std.SA.give W r i)).out
      (Frm.Key.reshWide K id cor nw Q
          (Frm.Lss.engine S (Frm.Key.linBox K cor Q)
            (Frm.Dl.dealerN S cor (Frm.Dl.coinsN S u 2) (Frm.Dl.eagerBorn M p (Frm.Dl.stdBorn gen pub D mk n))))).sys)
-/
#guard_msgs in #check Frm.Dl.two_committees_done
/-- info: 'Frm.Dl.two_committees_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.two_committees_done

-- Suppose a resource does not stop on honest calls, or on adversary calls within budget n. Then it still does not stop, within
-- the same budget and with network actions free, in three cases: under resharing with tags and linear requests only, under
-- input-free openings with a change of modules, and as a source beside a mask of total probability 1. Nothing about answers is
-- claimed.
/--
info: Frm.Key.wide_live {Pt Pb L X O A C K X' O' Pb' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K X']
  [Frm.Mod K O] {okA : A → Prop} {c : A → Nat} {n : Nat} :
  (∀ (pr : X' → X) (cor nw : Pt → Bool) (Q : List Pt → Prop)
      (R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O)) (Frm.BB Pb (X' × O)) A C),
      Comp.Live R Frm.any Frm.anyA okA c n →
        Comp.Live (Frm.Key.reshWide K pr cor nw Q R) Frm.any Frm.anyA
          (Sum.elim Frm.any (Sum.elim Frm.any (Sum.elim okA Frm.any)))
          (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) (Sum.elim c fun x => 0))) n) ∧
    (∀ (Z : Frm.Pub.Par X' O') (V : Frm.Pub.View (Pb' × Option O') X' O' Pb X O) (B' : Frm.BoxPar Pt X' O')
        (B : Frm.BoxPar Pt X O) (R : Comp.Res (Frm.BH Pt (Frm.Req Pt L X O ⊕ Nat) X' O') (Frm.BB Pb' O') A C),
        Comp.Live R Frm.any Frm.anyA okA c n →
          Comp.Live (Frm.Pub.published Z V B' B R) Frm.any Frm.anyA (Sum.elim Frm.any (Sum.elim Frm.any okA))
            (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) c)) n) ∧
      ∀ (D : Skel.Dist X) (p : Pb) (S : Frm.Src Pt Pb X A C),
        D.mass = 1 →
          Comp.Live S Frm.any Frm.anyA okA c n →
            Comp.Live ((Frm.Key.masked D p).on S) Frm.any Frm.anyA (Sum.elim Frm.any okA) (Sum.elim (fun x => 0) c) n
-/
#guard_msgs in #check Frm.Key.wide_live
/-- info: 'Frm.Key.wide_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.wide_live

-- On a finite module, the uniform distribution has total probability 1 and is invariant under x ↦ a − x for every a. Any
-- distribution with this invariance gives every value the same probability, which may be 0.
/--
info: Frm.Key.flip_uniform {X K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] :
  (∀ (u : List X), u.Nodup → (∀ (x : X), x ∈ u) → Frm.Key.Flip K (Skel.Dist.unif u) ∧ (Skel.Dist.unif u).mass = 1) ∧
    ∀ (D : Skel.Dist X), Frm.Key.Flip K D → ∀ (y z : X), (D.Pr fun x => decide (x = y)) = D.Pr fun x => decide (x = z)
-/
#guard_msgs in #check Frm.Key.flip_uniform
/-- info: 'Frm.Key.flip_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.flip_uniform

-- Over ℤ/7 with six parties at points 1,…,6, corrupt parties 0 and 3, and allowed committees {0,1,2} (old) and {3,4,5} (new),
-- the points are units, their differences are invertible, and each committee has at most one corrupt and at least two honest members.
-- The resharing step to honest receiver 4 holds for any linear map reading only record 0, with whole committees as allowed sets
-- and no cap.
/--
info: Frm.Dl.two_example {X O : Type} [Frm.Mod (Fin 7) X] [Frm.Mod (Fin 7) O] (φ : (Nat → X) → O)
  (hφ : Frm.Lin (Fin 7) [0] φ) :
  have cor := fun j => decide (j = 0 ∨ j = 3);
  have nw := fun j => decide (3 ≤ ↑j);
  have pt := Fin.succ;
  have bad := fun c => if c = 0 then [0] else [3];
  have Q := fun W => W = [0, 1, 2] ∨ W = [3, 4, 5];
  (∀ (i : Fin 6), pt i ^ 5 * pt i = 1) ∧
    (∀ (c : Nat), (bad c).length ≤ 1) ∧
      (∀ (j : Fin 6), cor j = true → j ∈ bad (nw j).toNat) ∧
        (∀ (i j : Fin 6), i ≠ j → ∃ u, u * (pt i - pt j) = 1) ∧
          (∀ (W : List (Fin 6)),
              Q W →
                W.Nodup ∧
                  ∃ c, (∀ (j : Fin 6), j ∈ W → (nw j).toNat = c) ∧ 1 + 1 ≤ (List.filter (fun j => !cor j) W).length) ∧
            Frm.Key.Move (Fin 7) cor nw Q Frm.Late.whole none [0, 1, 2] { lab := (), W := [3, 4, 5], G := [0], fn := φ }
              4
-/
#guard_msgs in #check Frm.Dl.two_example
/-- info: 'Frm.Dl.two_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.two_example

-- Degree-f Shamir openings among sets of at least 2f+1 parties, on the ordinary dealer over a finite module, realize F_open for
-- linear maps with error 0 on a dealable source headed by a mask record. This needs at most f corrupt parties and invertible
-- points and point differences. With target X × O, this is the layer that the theorems on resharing assume.
/--
info: Frm.Dl.masked_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Frm.Dl.Few f pt inv bad cor) {u : List X}
  (hu : Frm.Arr.Lists u) (M : Skel.Dist X) (p : Pb) {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  have Z' := Frm.Dl.eagerBorn M p Z;
  Comp.Realizes 0
    (Frm.Lss.engine (Frm.Dl.sham f pt inv []) (Frm.Key.linBox K cor (Frm.Dl.Big (2 * f + 1)))
      (Frm.Dl.ordinary f pt inv cor u Z'))
    ((((Frm.Dl.simO K f cor u Z'.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).right (Frm.Lss.Dlv Pt Pt L X O)
          Bool).comp
      (Frm.Lss.sim (Frm.Dl.sham f pt inv bad) cor (Pt ⊕ A) (Unit ⊕ C)))
    ((Frm.box (Frm.Key.linBox K cor (Frm.Dl.Big (2 * f + 1)))).on ((Frm.Key.masked M p).on Y))
-/
#guard_msgs in #check Frm.Dl.masked_ordinary
/-- info: 'Frm.Dl.masked_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.masked_ordinary

-- For LWE decryption at the parameters of rows_numbers, q = 2^127 − 1 makes ℤ/q a field, a list holds all records, the uniform
-- mask on it is invariant under x ↦ a − x and has mass 1, fewer than q parties have invertible points and point differences,
-- and the lists for verified sums and for tags from dealt keys exist.
/--
info: Frm.Dl.rows_draws {Pb HX HY : Type} {q k : Nat} (hq : q = 2 ^ 127 - 1) (hk : k = 2 ^ 10) {l e n : Nat} {Pr : Type}
  {gen : Skel.Dist (Fin (l + e) → Fin q)} {pub : (Fin (l + e) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool}
  (who : Pb → Option (List (Fin (n + 1)))) [NeZero q] :
  ∃ x,
    have N :=
      Frm.Ev.Lat.gev (Fin q) (Frm.Ev.rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
    have Γ := N.prg who fun x => 0;
    ∃ u, Frm.Dl.Draws (Arith.Zp q) Γ (2 ^ 127 - 1) u
-/
#guard_msgs in #check Frm.Dl.rows_draws
/-- info: 'Frm.Dl.rows_draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rows_draws

-- At the same parameters the maps of all 2^20 slots are admitted, and with a sound guard LWE decryption by late signer sets
-- on verified sums from the ordinary dealer realizes the algorithm with error c·q^(−λ) + 2^(−50) for c deliveries. This needs at
-- most f corrupt parties, invertible points and point differences, opening sets of at least f+1, delivery to whole sets, Meets
-- and a nonempty hash range.
/--
info: Frm.Dl.rows_sums {Pb HX HY : Type} {q k : Nat} (hq : q = 2 ^ 127 - 1) (hk : k = 2 ^ 10) {l e n : Nat} {Pr : Type}
  {gen : Skel.Dist (Fin (l + e) → Fin q)} {pub : (Fin (l + e) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool}
  (who : Pb → Option (List (Fin (n + 1)))) (mk : List (Fin (n + 1)) → Pb) (P : Frm.Pol (Fin (n + 1))) {uY : List HY}
  (hY : uY ≠ []) [Arith.FermatPrime q] (f : Nat) :
  have N :=
    Frm.Ev.Lat.gev (Fin q) (Frm.Ev.rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
  have Γ := N.prg who fun x => 0;
  have B := Frm.Dl.upTo (Arith.Zp q) P.cor f (2 ^ 20 + 1);
  have D := Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk (2 ^ 20);
  (∀ (a : Nat),
      a < 2 ^ 20 →
        ∀ (p : List Pb) (m : (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr) (vs : List (Fin k → Arith.Zp q)),
          Frm.Std.All
            (fun o =>
              ∀ (φ : (Nat → (Fin (l + e) → Arith.Zp q) × (Fin k → Arith.Zp q)) → Fin k → Arith.Zp q),
                o = some φ → B.adm (Γ.G a) φ)
            (Γ.next a p m vs)) ∧
    ∀ (pt inv : Fin (n + 1) → Arith.Zp q) (bad : List (Fin (n + 1))) (Z : Frm.Late.Par (Fin (n + 1))) (c lam : Nat)
      (U :
        Frm.Mac.Vs.Lists (Fin (n + 1)) (Arith.Zp q) ((Fin (l + e) → Arith.Zp q) × (Fin k → Arith.Zp q))
          (Fin k → Arith.Zp q) lam (2 ^ 20 + 1)),
      Frm.Dl.Few f pt inv bad P.cor →
        Z.quo = Frm.Late.whole →
          Frm.Late.Meets Γ P Z →
            N.Sound →
              Comp.Realizes (↑c * (1 / (2 ^ 127 - 1)) ^ lam + 1 / 2 ^ 50)
                (Frm.Late.Sum.scheme Γ P Z uY (Frm.Mac.Vs.ordinaryVs f pt inv B c U D))
                ((((((Frm.Mac.Vs.simVs (Frm.Lab Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr)) f pt inv bad P.cor
                                      c U D.born).right
                                  (Frm.Late.Dl (Fin (n + 1))
                                    (Frm.Lab Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr))
                                    ((Fin (l + e) → Arith.Zp q) × (Fin k → Arith.Zp q)) (Fin k → Arith.Zp q))
                                  Unit).left
                              HX HY).right
                          (Frm.Late.Ev (Fin (n + 1)) Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr)) Unit).comp
                      (Frm.Late.Sum.sim (fun x => true) Γ P Z B (Frm.Std.SA (Fin (n + 1))) (Pb ⊕ Bool))).comp
                  (Frm.Std.simStd Γ P mk some (2 ^ 20) N.sim))
                (N.alg.res P true uY)
-/
#guard_msgs in #check Frm.Dl.rows_sums
/-- info: 'Frm.Dl.rows_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rows_sums

-- With the other parameters of rows_numbers and any modulus q, a list holds all records, and with a sound guard LWE decryption
-- after a resharing between two committees, on the ordinary dealer with the uniform mask, realizes the algorithm with error
-- 2^(−50), under the conditions of two_committees on points, degrees and sets, for a nonempty hash range.
/--
info: Frm.Dl.rows_reshared {Pb HX HY : Type} {q k : Nat} (hk : k = 2 ^ 10) {l e n : Nat} {Pr : Type}
  {gen : Skel.Dist (Fin (l + e) → Fin q)} {pub : (Fin (l + e) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool}
  (who : Pb → Option (List (Fin (n + 1)))) (mk : List (Fin (n + 1)) → Pb) (P : Frm.Pol (Fin (n + 1))) {uY : List HY}
  (hY : uY ≠ []) [NeZero q] (p : Pb) (nw : Fin (n + 1) → Bool) (deg : Nat → Nat) (pt inv : Fin (n + 1) → Fin q)
  (bad : Nat → List (Fin (n + 1))) (hu : ∀ (i : Fin (n + 1)), inv i * pt i = 1)
  (few : ∀ (c : Nat), (bad c).length ≤ deg c) (hc : ∀ (j : Fin (n + 1)), P.cor j = true → j ∈ bad (nw j).toNat)
  (ap : ∀ (i j : Fin (n + 1)), i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1)
  (Q : List (Fin (n + 1)) → Prop)
  (hQ :
    ∀ (W : List (Fin (n + 1))),
      Q W →
        W.Nodup ∧
          ∃ c,
            (∀ (j : Fin (n + 1)), j ∈ W → (nw j).toNat = c) ∧ deg c + 1 ≤ (List.filter (fun j => !P.cor j) W).length) :
  have N :=
    Frm.Ev.Lat.gev (Fin q) (Frm.Ev.rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard);
  have Γ := N.prg who fun x => 0;
  have S := fun bad => Frm.Lss.shamir (fun i => (nw i).toNat) deg pt inv bad;
  ∃ u,
    Frm.Arr.Lists u ∧
      (Skel.Dist.unif u).mass = 1 ∧
        have Z := Frm.Dl.eagerBorn (Skel.Dist.unif u) p (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk (2 ^ 20));
        N.Sound →
          Comp.Realizes (1 / 2 ^ 50)
            (Frm.scheme Γ P uY
              (Frm.Key.reshWide (Fin q) id P.cor nw Q
                (Frm.Lss.engine (S fun x => []) (Frm.Key.linBox (Fin q) P.cor Q)
                  (Frm.Dl.dealerN (S fun x => []) P.cor (Frm.Dl.coinsN (S fun x => []) u 2) Z))))
            ((((((((((((((Frm.Dl.simN (Fin (n + 1)) P.cor 2 (Frm.Dl.coinsN (S fun x => []) u 2) Z.born).left Unit
                                                              (List
                                                                (Fin (n + 1) ×
                                                                  Frm.Lss.Msg (Fin (n + 1)) (Fin (n + 1))
                                                                    (Frm.Key.RL (Fin (n + 1))
                                                                      (Frm.Req (Fin (n + 1))
                                                                        (Frm.Lab Nat
                                                                          ((Fin k → Fin l → Fin q) ×
                                                                            (Fin k → Fin q) × Pr))
                                                                        ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                                        (Fin k → Fin q))
                                                                      ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                                      (((Fin (l + e) → Fin q) × (Fin k → Fin q)) ×
                                                                        (Fin k → Fin q)))
                                                                    ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                                    (((Fin (l + e) → Fin q) × (Fin k → Fin q)) ×
                                                                      (Fin k → Fin q))))).right
                                                          (Frm.Lss.Dlv (Fin (n + 1)) (Fin (n + 1))
                                                            (Frm.Key.RL (Fin (n + 1))
                                                              (Frm.Req (Fin (n + 1))
                                                                (Frm.Lab Nat
                                                                  ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr))
                                                                ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                                (Fin k → Fin q))
                                                              ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                              (((Fin (l + e) → Fin q) × (Fin k → Fin q)) ×
                                                                (Fin k → Fin q)))
                                                            ((Fin (l + e) → Fin q) × (Fin k → Fin q))
                                                            (((Fin (l + e) → Fin q) × (Fin k → Fin q)) ×
                                                              (Fin k → Fin q)))
                                                          Bool).comp
                                                      (Frm.Lss.sim (S bad) P.cor
                                                        (Fin (n + 1) ⊕ Frm.Std.SA (Fin (n + 1)))
                                                        (Unit ⊕ Pb ⊕ Bool))).left
                                                  Unit
                                                  (List
                                                    (Fin (n + 1) ×
                                                      Frm.Key.Tg (Fin (n + 1)) Pb
                                                        ((Fin (l + e) → Fin q) × (Fin k → Fin q))))).right
                                              (Fin (n + 1) ×
                                                Frm.Key.RAct (Fin (n + 1)) Pb ((Fin (l + e) → Fin q) × (Fin k → Fin q)))
                                              Bool).comp
                                          (Frm.Key.simResh Frm.Key.Code.inl (Skel.Dist.unif u) P.cor nw Q
                                            (Frm.Std.SA (Fin (n + 1))) (Pb ⊕ Bool))).right
                                      Empty Empty).comp
                                  (Frm.Pub.simNarrow (Frm.Key.wide (Fin q) Pb (Fin k → Fin q) id)
                                    (Frm.Key.MvA (Fin (n + 1)) ⊕ Frm.Std.SA (Fin (n + 1)))
                                    (Option Pb ⊕ Pb ⊕ Bool))).comp
                              ((Frm.Key.simStdMoved Pb nw).right
                                (Frm.BN (Fin (n + 1)) (Frm.Lab Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr))
                                  ((Fin (l + e) → Fin q) × (Fin k → Fin q)) (Fin k → Fin q))
                                (Frm.BD (Fin (n + 1)) (Frm.Lab Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr))
                                  ((Fin (l + e) → Fin q) × (Fin k → Fin q)) (Fin k → Fin q)))).left
                          HX HY).right
                      (Fin (n + 1) × Frm.Act Nat ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr)) Unit).comp
                  (Frm.simRun Γ P (Frm.Key.linBox (Fin q) P.cor Q) (Frm.Std.SA (Fin (n + 1))) (Pb ⊕ Bool))).comp
              (Frm.Std.simStd Γ P mk some (2 ^ 20) N.sim))
            (N.alg.res P true uY)
-/
#guard_msgs in #check Frm.Dl.rows_reshared
/-- info: 'Frm.Dl.rows_reshared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rows_reshared

-- For LMS_SHA256_M32_H5 with values in pairs of scalars of P-256, the maps are linear, the same lists, mask and points exist,
-- and a forgery after a resharing, on degree-f Shamir openings among 2f+1 parties from the ordinary dealer with at most f
-- corrupt and invertible points and point differences, is at most the success of an explicit forger against the stateful
-- scheme, for a nonempty hash range. Old and new parties share one degree, and the maps read slots only, so new parties use no
-- more of the moved record than its public key.
/--
info: Frm.Dl.lms_reshared (I : Frm.Vec.Bytes) (n : Nat) :
  have L := Frm.Vec.lmsFin I;
  (∀ (g : Nat) (p : List (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half) (Frm.Vec.Half × Frm.Vec.Half)))
      (m : Frm.Vec.Msg) (vs : List (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)),
      Frm.Std.All
        (fun o =>
          ∀
            (φ :
              (Nat → Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) →
                Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half),
            o = some φ → Frm.Lin Frm.Vec.Half [0, g + 1] φ)
        ((L.sel.prg (Fin (n + 1))).next g p m vs)) ∧
    ∃ u,
      Frm.Dl.Draws Frm.Vec.Half (L.sel.prg (Fin (n + 1))) Standards.Sp800186.P256.n u ∧
        ∀ (f : Nat) (pt inv : Fin (n + 1) → Frm.Vec.Half) (bad : List (Fin (n + 1))) (P : Frm.Pol (Fin (n + 1)))
          (nw : Fin (n + 1) → Bool)
          (p : Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half) (Frm.Vec.Half × Frm.Vec.Half)) (m : Nat)
          (uY : List Nat),
          Frm.Dl.Few f pt inv bad P.cor →
            uY ≠ [] →
              have Z := Frm.Dl.eagerBorn (Skel.Dist.unif u) p (Frm.Dl.preBorn (L.sel.two (Fin (n + 1))) Frm.Pre.mkS m);
              have Q := Frm.Dl.Big (2 * f + 1);
              have σ :=
                (((Frm.Dl.simO Frm.Vec.Half f P.cor u Z.born).left Unit
                          (List
                            (Fin (n + 1) ×
                              Frm.Lss.Msg (Fin (n + 1)) (Fin (n + 1))
                                (Frm.Key.RL (Fin (n + 1))
                                  (Frm.Req (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                  ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))
                                (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))))).right
                      (Frm.Lss.Dlv (Fin (n + 1)) (Fin (n + 1))
                        (Frm.Key.RL (Fin (n + 1))
                          (Frm.Req (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                            (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                            (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                          (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                          ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                            (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))
                        (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                        ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                          (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))
                      Bool).comp
                  (Frm.Lss.sim (Frm.Dl.sham f pt inv bad) P.cor (Fin (n + 1) ⊕ Frm.Std.SA (Fin (n + 1)))
                    (Unit ⊕
                      Frm.Pre.SC (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half) (Frm.Vec.Half × Frm.Vec.Half))
                        (Frm.Vec.Half × Frm.Vec.Half)));
              ∀
                (T :
                  Skel.Prog
                    (Frm.SH (Fin (n + 1)) Frm.Vec.Msg Frm.Vec.Bytes ⊕
                      Fin (n + 1) × Frm.Act Nat Frm.Vec.Msg ⊕
                        (Empty ⊕
                            Fin (n + 1) ×
                                Frm.Key.RAct (Fin (n + 1))
                                  (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                    (Frm.Vec.Half × Frm.Vec.Half))
                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ⊕
                              Frm.Lss.EA (Fin (n + 1)) (Fin (n + 1))
                                  (Frm.Key.RL (Fin (n + 1))
                                    (Frm.Req (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                    ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))
                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                  ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                  (Nat × Fin (n + 1) ⊕ Fin (n + 1) ⊕ Frm.Std.SA (Fin (n + 1))) ⊕
                                Unit) ⊕
                          Frm.Vec.Bytes)
                    (Frm.SB (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half) (Frm.Vec.Half × Frm.Vec.Half))
                        Nat ⊕
                      Unit ⊕
                        (Empty ⊕
                            Bool ⊕
                              Frm.Lss.EC (Fin (n + 1)) (Fin (n + 1))
                                  (Frm.Key.RL (Fin (n + 1))
                                    (Frm.Req (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                    ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))
                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                  ((Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ×
                                    (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                  (Option (Fin (n + 1) → Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) ⊕
                                    Unit ⊕
                                      Frm.Pre.SC
                                        (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                          (Frm.Vec.Half × Frm.Vec.Half))
                                        (Frm.Vec.Half × Frm.Vec.Half)) ⊕
                                List
                                  (Fin (n + 1) ×
                                    Frm.Key.Tg (Fin (n + 1))
                                      (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                        (Frm.Vec.Half × Frm.Vec.Half))
                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))) ⊕
                          Nat)
                    (Fin (n + 1) × Frm.Vec.Msg × Frm.Pre.LSig 5 133 (Frm.Vec.Half × Frm.Vec.Half))),
                Frm.forge P true (Frm.Pre.Lms.vf L.verify)
                    (Frm.scheme (L.sel.prg (Fin (n + 1))) P uY
                      (Frm.Key.reshWide Frm.Vec.Half id P.cor nw Q
                        (Frm.Lss.engine (Frm.Dl.sham f pt inv []) (Frm.Key.linBox Frm.Vec.Half P.cor Q)
                          (Frm.Dl.ordinary f pt inv P.cor u Z))))
                    T ≤
                  L.euf L.verify uY
                    (L.toEuf
                      (Frm.Pre.toPre
                        (((((((((((σ.left Unit
                                                                  (List
                                                                    (Fin (n + 1) ×
                                                                      Frm.Key.Tg (Fin (n + 1))
                                                                        (Frm.Pre.SPb (Fin (n + 1))
                                                                          (Frm.Vec.Half × Frm.Vec.Half)
                                                                          (Frm.Vec.Half × Frm.Vec.Half))
                                                                        (Frm.Pre.Pl 5 133 3 →
                                                                          Frm.Vec.Half × Frm.Vec.Half)))).right
                                                              (Fin (n + 1) ×
                                                                Frm.Key.RAct (Fin (n + 1))
                                                                  (Frm.Pre.SPb (Fin (n + 1))
                                                                    (Frm.Vec.Half × Frm.Vec.Half)
                                                                    (Frm.Vec.Half × Frm.Vec.Half))
                                                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                                              Bool).comp
                                                          (Frm.Key.simResh Frm.Key.Code.inl (Skel.Dist.unif u) P.cor nw
                                                            Q (Frm.Std.SA (Fin (n + 1)))
                                                            (Frm.Pre.SC
                                                              (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                                                (Frm.Vec.Half × Frm.Vec.Half))
                                                              (Frm.Vec.Half × Frm.Vec.Half)))).right
                                                      Empty Empty).comp
                                                  (Frm.Pub.simNarrow
                                                    (Frm.Key.wide Frm.Vec.Half
                                                      (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                                        (Frm.Vec.Half × Frm.Vec.Half))
                                                      (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half) id)
                                                    (Frm.Key.MvA (Fin (n + 1)) ⊕ Frm.Std.SA (Fin (n + 1)))
                                                    (Option
                                                        (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                                          (Frm.Vec.Half × Frm.Vec.Half)) ⊕
                                                      Frm.Pre.SC
                                                        (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                                          (Frm.Vec.Half × Frm.Vec.Half))
                                                        (Frm.Vec.Half × Frm.Vec.Half)))).comp
                                              ((Frm.Key.simPreMoved
                                                    (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                                      (Frm.Vec.Half × Frm.Vec.Half))
                                                    (Frm.Vec.Half × Frm.Vec.Half) nw).right
                                                (Frm.BN (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half))
                                                (Frm.BD (Fin (n + 1)) (Frm.Lab Nat Frm.Vec.Msg)
                                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)
                                                  (Frm.Pre.Pl 5 133 3 → Frm.Vec.Half × Frm.Vec.Half)))).left
                                          Frm.Vec.Bytes Nat).right
                                      (Fin (n + 1) × Frm.Act Nat Frm.Vec.Msg) Unit).comp
                                  (Frm.simRun (L.sel.prg (Fin (n + 1))) P (Frm.Key.linBox Frm.Vec.Half P.cor Q)
                                    (Frm.Key.SAP (Fin (n + 1)))
                                    (Frm.Pre.SC
                                      (Frm.Pre.SPb (Fin (n + 1)) (Frm.Vec.Half × Frm.Vec.Half)
                                        (Frm.Vec.Half × Frm.Vec.Half))
                                      (Frm.Vec.Half × Frm.Vec.Half)))).comp
                              (Frm.Pre.simPre (L.sel.prg (Fin (n + 1))) P Frm.Pre.mkS m Frm.Pre.selSim)).absorb
                          T)))
-/
#guard_msgs in #check Frm.Dl.lms_reshared
/-- info: 'Frm.Dl.lms_reshared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.lms_reshared

-- The resharing between two committees under threshold ECDSA, with records in K⁴ and openings in K × K × G, which cannot hold
-- a record if G has |K| elements. Dealing and mask are uniform. Under the conditions on points, degrees and allowed sets of
-- two_committees, forgery on an unaccepted input is at most n·t/|nonzero nonces| plus an explicit reduction's EUF-CMA
-- advantage, where t bounds the nonces sharing one conv(k·g). The program reads the slot and the public key, not the value of
-- the key.
/--
info: Frm.Key.Ecdsa.two_committees {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t)
  (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) (p : Frm.Key.Ecdsa.PK Pt G) (nw : Pt → Bool)
  (deg : Nat → Nat) (x inv : Pt → K) (bad : Nat → List Pt) (hu : ∀ (i : Pt), inv i * x i = 1)
  (few : ∀ (c : Nat), (bad c).length ≤ deg c) (hc : ∀ (j : Pt), P.cor j = true → j ∈ bad (nw j).toNat)
  (ap : ∀ (i j : Pt), i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (x i - x j) = 1) (Q : List Pt → Prop)
  (hQ :
    ∀ (W : List Pt),
      Q W →
        W.Nodup ∧ ∃ c, (∀ (j : Pt), j ∈ W → (nw j).toNat = c) ∧ deg c + 1 ≤ (List.filter (fun j => !P.cor j) W).length)
  {v : List (Frm.Inv.V K)} (hn : v.Nodup) (hm : ∀ (y : Frm.Inv.V K), y ∈ v)
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act Nat In ⊕
          (Empty ⊕
              Pt × Frm.Key.RAct Pt (Frm.Inv.Pub Pt G Unit) (Frm.Inv.V K) ⊕
                Frm.Lss.EA Pt Pt
                    (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
                      (Frm.Inv.V K × Frm.Inv.W K G))
                    (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G) (Nat × Pt ⊕ Pt ⊕ Frm.Std.SA Pt) ⊕
                  Unit) ⊕
            HX)
      (Frm.SB (Frm.Inv.Pub Pt G Unit) HY ⊕
        Unit ⊕
          (Empty ⊕
              Bool ⊕
                Frm.Lss.EC Pt Pt
                    (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
                      (Frm.Inv.V K × Frm.Inv.W K G))
                    (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G)
                    (Option (Pt → Frm.Inv.V K) ⊕ Unit ⊕ Frm.Key.Ecdsa.PK Pt G ⊕ Bool) ⊕
                  List (Pt × Frm.Key.Tg Pt (Frm.Inv.Pub Pt G Unit) (Frm.Inv.V K))) ⊕
            HY)
      (Pt × In × K × K)) :
  have S := fun bad => Frm.Lss.shamir (fun i => (nw i).toNat) deg x inv bad;
  have F := Frm.Key.Ecdsa.alg u g conv pt hs;
  have Z := Frm.Dl.eagerBorn (Skel.Dist.unif v) p (Frm.Dl.stdBorn F.gen F.pub (Frm.Key.Ecdsa.slot u) Frm.Inv.mkSlot n);
  have σ :=
    (((Frm.Dl.simN Pt P.cor 2 (Frm.Dl.coinsN (S fun x => []) v 2) Z.born).left Unit
              (List
                (Pt ×
                  Frm.Lss.Msg Pt Pt
                    (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
                      (Frm.Inv.V K × Frm.Inv.W K G))
                    (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G)))).right
          (Frm.Lss.Dlv Pt Pt
            (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
              (Frm.Inv.V K × Frm.Inv.W K G))
            (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G))
          Bool).comp
      (Frm.Lss.sim (S bad) P.cor (Pt ⊕ Frm.Std.SA Pt) (Unit ⊕ Frm.Key.Ecdsa.PK Pt G ⊕ Bool));
  Frm.forge P true (Frm.Inv.ecdsaVf g conv pt hs)
      (Frm.scheme (Frm.Key.Ecdsa.prg g conv pt hs) P uY
        (Frm.Key.reshWide K id P.cor nw Q
          (Frm.Lss.engine (S fun x => []) (Frm.Key.linBox K P.cor Q)
            (Frm.Dl.dealerN (S fun x => []) P.cor (Frm.Dl.coinsN (S fun x => []) v 2) Z))))
      T ≤
    Frm.cma F (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Ev.toCma
          (((((((((((σ.left Unit (List (Pt × Frm.Key.Tg Pt (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.V K)))).right
                                                (Pt × Frm.Key.RAct Pt (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.V K)) Bool).comp
                                            (Frm.Key.simResh Frm.Key.Code.inl (Skel.Dist.unif v) P.cor nw Q
                                              (Frm.Std.SA Pt) (Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).right
                                        Empty Empty).comp
                                    (Frm.Pub.simNarrow (Frm.Key.wide K (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.W K G) id)
                                      (Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt)
                                      (Option (Frm.Key.Ecdsa.PK Pt G) ⊕ Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).comp
                                ((Frm.Key.simStdMoved (Frm.Key.Ecdsa.PK Pt G) nw).right
                                  (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G))
                                  (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)))).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Key.Ecdsa.prg g conv pt hs) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      (Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Key.Ecdsa.prg g conv pt hs) P Frm.Inv.mkSlot some n
                  (Frm.Key.Ecdsa.sim g pt hs))).absorb
            T)) +
      ↑n * Frm.Inv.slotErr u t
-/
#guard_msgs in #check Frm.Key.Ecdsa.two_committees
/-- info: 'Frm.Key.Ecdsa.two_committees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.two_committees

-- Take a source with a constant public key whose records are independent of the key, and mask D and key generation of total
-- probability 1. Let a K-linear f into any target O vanish on D's support, with each value of f(key) having probability at most
-- β. If some allowed set has an honest member and no honest new member, any simulator for resharing has error δ ≥ 1 − β.
/--
info: Frm.Key.mask_needed {Pt Pb L X O K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ β : Rat}
  {D gen E : Skel.Dist X} {p p' : Pb} {cor nw : Pt → Bool} {Q : List Pt → Prop} {mk : List Pt → Pb} {n : Nat}
  {W : List Pt} {i : Pt} (hQ : Q W) (hi : i ∈ W) (hc : cor i = false)
  (ho : ∀ (j : Pt), j ∈ W → cor j = false → nw j = false) (l : L) (hg : gen.mass = 1) (hD : D.mass = 1) {f : X → O}
  (hf : ∀ (a b : X) (r : K), f (a + Frm.Mod.smul r b) = f a + Frm.Mod.smul r (f b)) (h0 : ∀ (x : X), D.Supp x → f x = 0)
  (hβ : ∀ (y : O), (gen.Pr fun k => decide (f k = y)) ≤ β)
  (σ :
    Comp.Simu
      (Empty ⊕
        Pt × Frm.Key.RAct Pt Pb X ⊕
          (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Pt ⊕ Frm.Std.SA Pt) ⊕ Unit)
      (Empty ⊕
        Bool ⊕
          (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Unit ⊕ Pb ⊕ Bool) ⊕
            List (Pt × Frm.Key.Tg Pt Pb X))
      (Frm.BN Pt L X O ⊕ Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt) (Frm.BD Pt L X O ⊕ Option Pb ⊕ Pb ⊕ Bool))
  (h :
    Comp.Realizes δ (Frm.Key.reshOn K O L D p' cor nw Q (Frm.Key.hidden gen p E mk n)) σ
      ((Frm.box (Frm.Key.linBox K cor Q)).on (Frm.Key.movedT nw (Frm.Key.hidden gen p E mk n)))) :
  1 - β ≤ δ
-/
#guard_msgs in #check Frm.Key.mask_needed
/-- info: 'Frm.Key.mask_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.mask_needed

-- Take resharing for any target with tags over F_open for linear maps, a mask of total probability 1 and a standard source with
-- a key of total probability 1. Suppose some allowed set has only corrupt members, there is an old party and an honest new
-- party, and some map on public data has no fixed point. Then realizing F_open with any parameters on any source has error at
-- least 1, for every simulator.
/--
info: Frm.Key.corrupt_set {Pt Pb L X O A C K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ : Rat}
  {D : Skel.Dist X} (hD : D.mass = 1) (p' : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop} {gen : Skel.Dist X}
  (hg : gen.mass = 1) (pub : X → Pb) (E : X → Skel.Dist X) (mk : List Pt → Pb) (n : Nat) {W : List Pt} (hQ : Q W)
  (hW : ∀ (j : Pt), j ∈ W → cor j = true) {j i : Pt} (hj : nw j = false) (hi : nw i = true) (hc : cor i = false)
  {other : Pb → Pb} (ho : ∀ (p : Pb), other p ≠ p) (B : Frm.BoxPar Pt X O) (S : Frm.Src Pt Pb X A C)
  (σ :
    Comp.Simu
      (Empty ⊕
        Pt × Frm.Key.RAct Pt Pb X ⊕
          (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Pt ⊕ Frm.Std.SA Pt) ⊕ Unit)
      (Empty ⊕
        Bool ⊕
          (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Unit ⊕ Pb ⊕ Bool) ⊕
            List (Pt × Frm.Key.Tg Pt Pb X))
      (Frm.BN Pt L X O ⊕ A) (Frm.BD Pt L X O ⊕ C))
  (h : Comp.Realizes δ (Frm.Key.reshOn K O L D p' cor nw Q (Frm.Std.stdSrc gen pub E mk n)) σ ((Frm.box B).on S)) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Key.corrupt_set
/-- info: 'Frm.Key.corrupt_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.corrupt_set

-- Take a key pair uniform on u×u, with u nonempty and without repeats, constant public data, and a linear map φ into the target
-- that is injective on u. Resharing reuses one mask m, of any distribution with total probability 1, as (m, m) for both
-- components. Suppose some allowed set has an honest member and all its honest members are old. Then every simulator for
-- F_open on the moved source has error at least 1 − 1/|u|.
/--
info: Frm.Key.mask_twice {Pt Pb L X O K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ : Rat} {p p' : Pb}
  {cor nw : Pt → Bool} {Q : List Pt → Prop} {mk : List Pt → Pb} {n : Nat} {W : List Pt} {i : Pt} (hQ : Q W) (hi : i ∈ W)
  (hc : cor i = false) (ho : ∀ (j : Pt), j ∈ W → cor j = false → nw j = false) (l : L) {M : Skel.Dist X}
  (hM : M.mass = 1) {φ : X → O} (hφ : ∀ (a b : X) (r : K), φ (a + Frm.Mod.smul r b) = φ a + Frm.Mod.smul r (φ b))
  {u : List X} (hn : u.Nodup) (hu : u ≠ []) (inj : ∀ (a : X), a ∈ u → ∀ (b : X), b ∈ u → φ a = φ b → a = b)
  (E : Skel.Dist (X × X))
  (σ :
    Comp.Simu
      (Empty ⊕
        Pt × Frm.Key.RAct Pt Pb (X × X) ⊕
          (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L (X × X) O) (X × X) ((X × X) × O)) (X × X) ((X × X) × O) ⊕
              Pt ⊕ Frm.Std.SA Pt) ⊕
            Unit)
      (Empty ⊕
        Bool ⊕
          (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L (X × X) O) (X × X) ((X × X) × O)) (X × X) ((X × X) × O) ⊕
              Unit ⊕ Pb ⊕ Bool) ⊕
            List (Pt × Frm.Key.Tg Pt Pb (X × X)))
      (Frm.BN Pt L (X × X) O ⊕ Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt) (Frm.BD Pt L (X × X) O ⊕ Option Pb ⊕ Pb ⊕ Bool))
  (h :
    Comp.Realizes δ
      (Frm.Key.reshOn K O L (Skel.Dist.map (fun m => (m, m)) M) p' cor nw Q
        (Frm.Key.hidden ((Skel.Dist.unif u).bind fun a => Skel.Dist.map (fun b => (a, b)) (Skel.Dist.unif u)) p E mk n))
      σ
      ((Frm.box (Frm.Key.linBox K cor Q)).on
        (Frm.Key.movedT nw
          (Frm.Key.hidden ((Skel.Dist.unif u).bind fun a => Skel.Dist.map (fun b => (a, b)) (Skel.Dist.unif u)) p E mk
            n)))) :
  1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Key.mask_twice
/-- info: 'Frm.Key.mask_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.mask_twice

/-! ## Derived keys (Section 7) -/

-- On every source, F_open for affine maps realizes, with error 0 and an explicit simulator, a protocol over F_open for linear
-- maps. Affine maps are those whose part φ−φ(0) is linear and reads only the named records. The protocol opens that linear part
-- and adds φ(0) to each delivered value.
/--
info: Frm.Key.affine_delivers {Pt Pb L X O A C : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (cor : Pt → Bool) (Q : List Pt → Prop) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 ((Frm.box (Frm.Key.affBox K cor Q)).on S) (Frm.Key.netAff K A C)
    ((Frm.Key.affine K).on ((Frm.box (Frm.Key.linBox K cor Q)).on S))
-/
#guard_msgs in #check Frm.Key.affine_delivers
/-- info: 'Frm.Key.affine_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.affine_delivers

-- Suppose every map an online program may open is K-linear and reads only its slot's records. Then in the program under derived
-- keys, where input (w,m) adds τ(w) to key record 0 and replaces the key's public data by dp(w), every opened map is affine:
-- its difference from its value at 0 is linear and reads the same records.
/--
info: Frm.Key.derive_aff {Pt Pb In Sl X O HX HY Tw : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} (h : Frm.Key.Maps Γ (Frm.Lin K)) (τ : Tw → X) (dp : Tw → Pb → Pb) :
  Frm.Key.Maps (Frm.Key.derive K Γ τ dp) (Frm.Key.Aff K)
-/
#guard_msgs in #check Frm.Key.derive_aff
/-- info: 'Frm.Key.derive_aff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_aff

-- If a program is ε-simulatable from the output and the tweaks keep the support of Gen, then it is ε-simulatable under each
-- derived key.
/--
info: Frm.Key.derived_of_closed {Pt Pb In Sl X O Out HX HY Tw : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X]
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat}
  (h : Frm.Std.OutSim Γ F (fun x => D) mk idx d uY sim ε) {τ : Tw → X}
  (hk : ∀ (k : X) (w : Tw), F.gen.Supp k → F.gen.Supp (k + τ w)) (k : X) (w : Tw) (s : F.gen.Supp k) :
  Frm.Std.OutSim Γ (F.at (k + τ w)) (fun x => D) mk idx d uY sim ε
-/
#guard_msgs in #check Frm.Key.derived_of_closed
/-- info: 'Frm.Key.derived_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derived_of_closed

-- For Schnorr signatures with keys uniform on the nonzero elements of a field, each nonzero tweak leads out of the support of
-- Gen, and the program with late R is simulatable with error 0 under each derived key.
/--
info: Frm.Key.nonzero_derived {Pt In HX HY K Y : Type} [Lean.Grind.Field K] [Frm.Mod K Y] {u : List K} (hu : ∀ (x : K), x ∈ u)
  (chal : HY → K) (g : Y) (enc : Y → Y → In → HX) (uY : List HY) :
  have S := Frm.Sig.schnorr (Skel.Dist.unif (Frm.Inv.nz u)) u chal g enc;
  (∀ (t : K), t ≠ 0 → ∃ k, S.gen.Supp k ∧ ¬S.gen.Supp (k + t)) ∧
    ∀ (k w : K),
      S.gen.Supp k →
        Frm.Std.OutSim (Frm.Sig.late S) (S.alg.at (k + id w)) (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot some 2 uY
          Frm.Sig.simLate 0
-/
#guard_msgs in #check Frm.Key.nonzero_derived
/-- info: 'Frm.Key.nonzero_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.nonzero_derived

-- For Schnorr signatures with keys uniform on the nonzero elements of a field, additive tweaks with the test that the derived
-- public key is not 0 fit the scheme, and the related-key game with this test is at most an explicit adversary's EUF-CMA
-- advantage against the scheme that hashes the derived key, on pairs of tweak and message.
/--
info: Frm.Key.schnorr_tested {Pt In HX HY K Y : Type} [Lean.Grind.Field K] [Frm.Mod K Y] (g : Y) {u : List K}
  (hu : ∀ (x : K), x ∈ u) (chal : HY → K) (enc : Y → Y → In → HX) (uY : List HY)
  (B : Frm.Sig.Pub Pt Y → Skel.Prog (HX ⊕ K × In) (HY ⊕ Option (Y × K)) ((K × In) × Option (Y × K))) :
  have S := Frm.Sig.schnorr (Skel.Dist.unif (Frm.Inv.nz u)) u chal g enc;
  have Z := Frm.Key.schnorrTweak S;
  (Frm.Key.Tweak.Fits K Z S.alg fun x => Skel.Dist.unif S.uX) ∧
    Frm.cma (Frm.Key.Tweak.alg K Z S.alg) (Frm.Key.someVf (Frm.Key.relVf S.vf Z.dp)) uY B ≤
      Frm.cma (S.tweaked id).alg (S.tweaked id).vf uY
        (Frm.Key.convert (Frm.Key.sigShift S id 1) (Frm.Key.sigShift S id (-1)) (Frm.Key.screen Z B))
-/
#guard_msgs in #check Frm.Key.schnorr_tested
/-- info: 'Frm.Key.schnorr_tested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.schnorr_tested

-- Suppose every map an online program may open is K-linear and reads only its slot's records, and each sh_w is K-linear. Then
-- under a tweak that adds τ(w) to the key record, applies sh_w to every other record and opens nothing when the check ok fails,
-- every opened map is affine and reads the same records.
/--
info: Frm.Key.tweak_maps {Pt Pb In Sl X O HX HY Tw : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {Z : Frm.Key.Tweak Tw X Pb} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} (h : Frm.Key.Maps Γ (Frm.Lin K))
  (hl : ∀ (w : Tw) (a b : X) (r : K), Z.sh w (a + Frm.Mod.smul r b) = Z.sh w a + Frm.Mod.smul r (Z.sh w b)) :
  Frm.Key.Maps (Frm.Key.Tweak.prg K Z Γ) (Frm.Key.Aff K)
-/
#guard_msgs in #check Frm.Key.tweak_maps
/-- info: 'Frm.Key.tweak_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.tweak_maps

-- In the ECDSA online program with additive key tweaks, input (w,m) shifts the key by w, the public key y to y + w·g, and a
-- presignature's third value by w times its second. Every map it opens on slot a, for any public data, earlier values and hash
-- answers, is linear and reads only records 0 and a+1. No correctness or security claim is made.
/--
info: Frm.Key.Ecdsa.tweak_linear {Pt In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) :
  Frm.Key.Maps (Frm.Key.Tweak.prg K (Frm.Key.Ecdsa.tweak g) (Frm.Key.Ecdsa.prg g conv pt hs)) (Frm.Lin K)
-/
#guard_msgs in #check Frm.Key.Ecdsa.tweak_linear
/-- info: 'Frm.Key.Ecdsa.tweak_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.tweak_linear

-- For Schnorr-type signing with R opened late and the key shifted by the tweak w, the honest run on key x, nonce k and input m,
-- the tweak w paired with a message, opens R = φ(k) and then s = k + c(x + τ(w)). With H a lazily sampled random oracle, (R, s)
-- passes the verifier under φ(x) + φ(τ(w)) with probability 1.
/--
info: Frm.Key.derive_valid {Pt In HX HY X Tw K : Type} [Lean.Grind.CommRing K] {Y : Type} [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) {uY : List HY} (hY : uY ≠ []) (a : Nat) (W : List Pt) (m : Tw × In)
  (x k : X) :
  ((Skel.Prog.run (Skel.lazy uY)
          ((Frm.Std.trace (Frm.Key.derive K (Frm.Sig.late S) τ fun w => Frm.Key.shiftKey S (τ w)) a
                  [Frm.Sig.Pub.key (S.φ x), Frm.Sig.mkSlot W] m (Frm.Std.two x k) 2 []).prog.bind
            fun vs => S.vfD τ (Frm.Sig.Pub.key (S.φ x)) m (Frm.Key.sigOf vs))
          []).Pr
      fun x => x.fst) =
    1
-/
#guard_msgs in #check Frm.Key.derive_valid
/-- info: 'Frm.Key.derive_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_valid

-- Consider one scripted run where i is W's only honest member, with the seeded Schnorr protocol for the tweaked scheme over
-- F_open for linear maps, a two-record source and H; it opens z = k₀+k₁+c·x. The adversary's signature (R, z+c·τ(w)) verifies
-- under φ(x)+φ(τ(w)) with probability 1. We assume key generation of total probability 1, nonempty nonce range, and W allowed
-- and in Q.
/--
info: Frm.Sig.tweaked_signs {K X Y In HX HY Pt Tw : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY} (hY : uY ≠ [])
  (w : Tw) (m : In) (P : Frm.Pol Pt) (Q : List Pt → Prop) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W)
  (one : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (ok : P.ok W) (hQ : Q W) :
  (((Frm.Sig.seedRun S τ i W w w m).bind (Frm.Sig.thenVf S τ)).out
          (Frm.scheme (Frm.Sig.seeded (S.tweaked τ)) P uY
              ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Sig.src (S.tweaked τ) Frm.Sig.even 2))).sys).Pr
      id =
    1
-/
#guard_msgs in #check Frm.Sig.tweaked_signs
/-- info: 'Frm.Sig.tweaked_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.tweaked_signs

-- Take Schnorr over a finite ring K with a generator g for which a·g determines a, key and nonces uniform on a list containing
-- each element of K exactly once, and hash input (y, r, m). This instance meets the fit conditions with p = 1/|K|, φ is
-- injective, so witnesses are unique, and the hash input determines y. Nothing is stated about hardness.
/--
info: Frm.Sig.tweaked_witness {K Y In HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K Y] {u : List K} (hn : u.Nodup)
  (hu : ∀ (x : K), x ∈ u) (chal : HY → K) (g : Y) (i : ∀ (a b : K), Frm.Mod.smul a g = Frm.Mod.smul b g → a = b) :
  have S := Frm.Sig.schnorr (Skel.Dist.unif u) u chal g fun y r m => (y, r, m);
  S.Fit (↑u.length)⁻¹ ∧
    (∀ (w w' : K), S.φ (id w) = S.φ (id w') → w = w') ∧
      ∀ (y y' r r' : Y) (m m' : In), S.enc y r m = S.enc y' r' m' → y = y'
-/
#guard_msgs in #check Frm.Sig.tweaked_witness
/-- info: 'Frm.Sig.tweaked_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.tweaked_witness

-- The scripted one-session run with a seed fits a budget of 5 but not 4 when each hash call and each party activation costs 1.
-- It fits 4 but not 3 when only activations are charged. Approvals, source calls and calls to F_open cost nothing, and the
-- final verification is not counted.
/--
info: Frm.Sig.seedRun_budget {K X Y In HX HY Pt Tw : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) (i : Pt) (W : List Pt) (w w' : Tw) (m : In) :
  Skel.Prog.Budget Frm.Sig.tH (Frm.Sig.seedRun S τ i W w w' m) 5 ∧
    Skel.Prog.Budget Frm.Sig.tA (Frm.Sig.seedRun S τ i W w w' m) 4 ∧
      ¬Skel.Prog.Budget Frm.Sig.tH (Frm.Sig.seedRun S τ i W w w' m) 4 ∧
        ¬Skel.Prog.Budget Frm.Sig.tA (Frm.Sig.seedRun S τ i W w w' m) 3
-/
#guard_msgs in #check Frm.Sig.seedRun_budget
/-- info: 'Frm.Sig.seedRun_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.seedRun_budget

-- In the chosen-message forgery game, take any scheme, any verifier and a lazily sampled random oracle. Suppose an adversary
-- asks the signer once on m, transforms the answer by any oracle program and outputs the result as a signature on m. It then
-- wins with probability exactly 0, because a forgery on an input already asked never counts.
/--
info: Frm.Key.mover_asked {Pb In X Out HX HY : Type} (F : Frm.Alg X Pb In Out HX HY)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) (uY : List HY) (m : In) (cv : Pb → Out → Skel.Prog HX HY Out) :
  Frm.cma F vf uY (Frm.Key.mover m m cv) = 0
-/
#guard_msgs in #check Frm.Key.mover_asked
/-- info: 'Frm.Key.mover_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.mover_asked

-- Take two requests with the same label and set, no records, and constant maps with values c′ ≠ c. They differ, and each map is
-- affine. Replacing each map by its linear part φ(v) − φ(0) makes the two requests equal, so keeping only the linear part
-- merges distinct affine requests.
/--
info: Frm.Key.label_example {Pt L X O : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] (l : L)
  (W : List Pt) {c c' : O} (h : c' ≠ c) :
  have r := fun c => { lab := l, W := W, G := [], fn := fun x => c };
  r c' ≠ r c ∧ Frm.Key.lowBare K (r c') = Frm.Key.lowBare K (r c) ∧ Frm.Key.Aff K [] (r c).fn
-/
#guard_msgs in #check Frm.Key.label_example
/-- info: 'Frm.Key.label_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.label_example

-- If affine requests reach F_open as linear maps under their own label rather than the whole request, two requests differing
-- only in the constant break realization. Take the standard source whose draws have total probability 1, a record g+1 (g<n),
-- reads of records 0 and g+1 only, and an allowed W with exactly two honest members. Every simulator errs by at least 1.
/--
info: Frm.Key.label_needed {Pt Pb L X O A C : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ : Rat}
  {cor : Pt → Bool} {Q : List Pt → Prop} {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {n g : Nat} (hg : g < n) (h1 : gen.mass = 1) (hD : ∀ (k : X), gen.Supp k → (D k).mass = 1) {r r' : Frm.Req Pt L X O}
  (ne : r' ≠ r) (e : Frm.Key.lowBare K r' = Frm.Key.lowBare K r) (hG : ∀ (d : Nat), d ∈ r.G → d = 0 ∨ d = g + 1)
  (ha : Frm.Key.Aff K r.G r.fn) (hQ : Q r.W) {i j : Pt} (ij : i ≠ j) (hi : i ∈ r.W) (hj : j ∈ r.W) (ci : cor i = false)
  (cj : cor j = false) (two : ∀ (k : Pt), k ∈ r.W → cor k = false → k = i ∨ k = j) (S : Frm.Src Pt Pb X A C)
  (σ :
    Comp.Simu (Empty ⊕ Frm.BN Pt L X O ⊕ Frm.Std.SA Pt) (Empty ⊕ Frm.BD Pt L X O ⊕ Pb ⊕ Bool) (Frm.BN Pt L X O ⊕ A)
      (Frm.BD Pt L X O ⊕ C))
  (h :
    Comp.Realizes δ ((Frm.Key.affineBare K).on ((Frm.box (Frm.Key.linBox K cor Q)).on (Frm.Std.stdSrc gen pub D mk n)))
      σ ((Frm.box (Frm.Key.affBox K cor Q)).on S)) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Key.label_needed
/-- info: 'Frm.Key.label_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.label_needed

-- Consider BLS with derived keys x+τ(w) and hash e(m) ignoring key and tweak, run by the parties' protocol with reusable slots
-- over affine maps on linear F_open and a key-only standard source. Assume pair(ah,g)=pair(h,ag), w′≠w, and honest i in an
-- allowed set. After i approves (w,m) once, an adversary corrupting nobody forges on (w′,m) with probability 1.
/--
info: Frm.Key.bls_forged {Pt In HX Tw Nm K G Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (gen : Skel.Dist K)
  (hg : gen.mass = 1) (g : G) (e : In → HX) (pair : G → G → Gt)
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) {uY : List G} (hY : uY ≠ [])
  (τ : Tw → K) {w w' : Tw} (hw : w' ≠ w) (m : In) (P : Frm.Pol Pt) (Q : List Pt → Prop) (mk : List Pt → G) {i : Pt}
  {a : Nm × List Pt} (hi : P.cor i = false) (hW : i ∈ a.snd) (ok : P.ok a.snd) (hQ : Q a.snd) :
  Frm.forge P false (Frm.Key.relVf (Frm.Ev.blsVf g (fun x => e) pair) fun w y => y + Frm.Mod.smul (τ w) g)
      (Frm.scheme (Frm.Key.derive K ((Frm.Ev.bls gen g fun x => e).prg false 0) τ fun w y => y + Frm.Mod.smul (τ w) g) P
        uY
        ((Frm.Key.affine K).on
          ((Frm.box (Frm.Key.linBox K P.cor Q)).on
            (Frm.Std.stdSrc gen (fun x => Frm.Mod.smul x g) (fun x => Skel.Dist.pure 0) mk 0))))
      (Frm.Key.blsRun e τ i a w w' m) =
    1
-/
#guard_msgs in #check Frm.Key.bls_forged
/-- info: 'Frm.Key.bls_forged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_forged

-- Let a Schnorr-type scheme verify input (w,m) under the derived key y+φ(τ(w)), and let the hash input for m be the same under
-- the derived keys of two tweaks w′≠w. Then an adversary forges on (w′,m) with probability 1. The attack targets the seeded
-- two-nonce protocol over F_open with linear maps and H, in an allowed set whose only honest member approved only (w,m).
/--
info: Frm.Sig.tweaked_forged {K X Y In HX HY Pt Tw : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY} (hY : uY ≠ [])
  {w w' : Tw} (hw : w' ≠ w) (m : In) (he : ∀ (y r : Y), S.enc (y + S.φ (τ w')) r m = S.enc (y + S.φ (τ w)) r m)
  (P : Frm.Pol Pt) (hP : ∀ (W : List Pt), P.ok W → ∃ j, j ∈ W ∧ P.cor j = false) (Q : List Pt → Prop) {i : Pt}
  {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W) (one : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (ok : P.ok W)
  (hQ : Q W) :
  Frm.forge P true (S.vfD τ)
      (Frm.scheme (Frm.Sig.seeded (S.tweaked τ)) P uY
        ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Sig.src (S.tweaked τ) Frm.Sig.even 2)))
      (Frm.Sig.seedRun S τ i W w w' m) =
    1
-/
#guard_msgs in #check Frm.Sig.tweaked_forged
/-- info: 'Frm.Sig.tweaked_forged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.tweaked_forged

-- In the ECDSA unforgeability game with free additive key tweaks, an adversary that calls H on m and m′ and obtains one
-- signature on (0,m) forges on (δ,m′) with probability at least 1 − 3t/(|K|−1). This requires m ≠ m′, g ≠ 0, u listing each
-- element of K once, and conv(k g) taking each value on at most t nonzero nonces.
/--
info: Frm.Key.Ecdsa.related_won {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t)
  (hu : Frm.Inv.All u) (hg : g ≠ 0) {uY : List HY} (hY : uY ≠ []) {m m' : In} (hm : m ≠ m') :
  1 - 3 * Frm.Inv.slotErr u t ≤
    Frm.cma (Frm.Key.Tweak.alg K (Frm.Key.Ecdsa.tweak g) (Frm.Key.Ecdsa.alg u g conv pt hs))
      (Frm.Key.Ecdsa.vfT g conv pt hs) uY (Frm.Key.Ecdsa.mover pt hs m m')
-/
#guard_msgs in #check Frm.Key.Ecdsa.related_won
/-- info: 'Frm.Key.Ecdsa.related_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.related_won

-- Without key prefixing, consider Fiat–Shamir signatures with R opened late and additively derived keys y+φ(τ(w)), over
-- openings of linear maps, where the hash input ignores the public key. After one session on (w,m) in a set with one honest
-- member, an adversary forges on the unaccepted (w′,m), w′≠w, with probability 1.
/--
info: Frm.Key.sigma_forged {Pt In HX Tw K : Type} [Lean.Grind.CommRing K] {X Y HY : Type} [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hg : S.gen.mass = 1) (hu : S.uX ≠ [])
  (he : ∀ (y y' r : Y) (m : In), S.enc y r m = S.enc y' r m) {uY : List HY} (hY : uY ≠ []) (τ : Tw → X) {w w' : Tw}
  (hw : w' ≠ w) (m : In) (P : Frm.Pol Pt) (hP : ∀ (W : List Pt), P.ok W → ∃ j, j ∈ W ∧ P.cor j = false)
  (Q : List Pt → Prop) (n : Nat) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W)
  (one : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (ok : P.ok W) (hQ : Q W) :
  Frm.forge P true (Frm.Key.relVf S.vf fun w => Frm.Key.shiftKey S (τ w))
      (Frm.scheme (Frm.Key.derive K (Frm.Sig.late S) τ fun w => Frm.Key.shiftKey S (τ w)) P uY
        ((Frm.Key.affine K).on
          ((Frm.box (Frm.Key.linBox K P.cor Q)).on
            (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot (n + 1)))))
      (Frm.Key.sigRun S τ i W w w' m) =
    1
-/
#guard_msgs in #check Frm.Key.sigma_forged
/-- info: 'Frm.Key.sigma_forged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_forged

-- In the related-key game, BLS has public key x·g, signs under tweak w with key x+τ(w), hashes e(m) by a random oracle
-- independent of the key, and checks pair(σ,g)=pair(e(m), pk+τ(w)·g). If key generation has total probability 1,
-- pair(a·h,g)=pair(h,a·g), and w′ ≠ w, one signing call on (w,m) yields a forgery on (w′,m) with probability 1.
/--
info: Frm.Key.bls_related {In HX Tw K : Type} [Lean.Grind.CommRing K] {G Gt : Type} [Frm.Mod K G] (gen : Skel.Dist K)
  (hg : gen.mass = 1) (g : G) (e : In → HX) (pair : G → G → Gt)
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) {uY : List G} (hY : uY ≠ [])
  (τ : Tw → K) {w w' : Tw} (hw : w' ≠ w) (m : In) :
  Frm.cma (Frm.Key.related K (Frm.Ev.bls gen g fun x => e).alg τ)
      (Frm.Key.relVf (Frm.Ev.blsVf g (fun x => e) pair) fun w y => y + Frm.Mod.smul (τ w) g) uY
      (Frm.Key.mover (w, m) (w', m) (Frm.Key.blsMove e (τ w' - τ w) m)) =
    1
-/
#guard_msgs in #check Frm.Key.bls_related
/-- info: 'Frm.Key.bls_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_related

-- When the challenge hash of a Fiat–Shamir Σ-signature omits the public key, the related-key EUF-CMA game with derived keys
-- x+τ(w), verified under the shifted key, is won with probability exactly 1. One signing query on (w,m) and one hash call yield
-- a forgery on (w′,m) for any τ and w′≠w, even when τ(w′)=τ(w).
/--
info: Frm.Key.sigma_related {Pt In X HX HY Tw K : Type} [Lean.Grind.CommRing K] {Y : Type} [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hg : S.gen.mass = 1) (hu : S.uX ≠ [])
  (he : ∀ (y y' r : Y) (m : In), S.enc y r m = S.enc y' r m) {uY : List HY} (hY : uY ≠ []) (τ : Tw → X) {w w' : Tw}
  (hw : w' ≠ w) (m : In) :
  Frm.cma (Frm.Key.related K S.alg τ) (Frm.Key.relVf S.vf fun w => Frm.Key.shiftKey S (τ w)) uY
      (Frm.Key.mover (w, m) (w', m) (Frm.Key.sigMove S (Frm.Key.sub K (τ w') (τ w)) m)) =
    1
-/
#guard_msgs in #check Frm.Key.sigma_related
/-- info: 'Frm.Key.sigma_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_related

-- In the related-key game of BLS whose hash input is a function of the public key of x, the tweak and the message: if the input
-- is the same for (w,m) and (w′,m) with w′ ≠ w, one signing call on (w,m) yields a forgery on (w′,m) with probability 1.
/--
info: Frm.Key.bls_named_won {In HX Tw K G Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (g : G) (enc : G → Tw × In → HX)
  (τ : Tw → K) (gen : Skel.Dist K) (hg : gen.mass = 1) (pair : G → G → Gt)
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) {uY : List G} (hY : uY ≠ [])
  {w w' : Tw} (hw : w' ≠ w) (m : In) (he : ∀ (y : G), enc y (w, m) = enc y (w', m)) :
  Frm.cma
      (have __src := (Frm.Ev.bls gen g enc).alg;
      { gen := __src.gen, pub := __src.pub, eval := Frm.Key.blsNamed g enc τ })
      (Frm.Key.blsNamedVf g enc τ pair) uY
      (Frm.Key.mover (w, m) (w', m) fun y => Frm.Key.blsMove (enc y) (τ w' - τ w) (w, m) y) =
    1
-/
#guard_msgs in #check Frm.Key.bls_named_won
/-- info: 'Frm.Key.bls_named_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_named_won

-- The same for Fiat–Shamir signatures whose challenge input is a function of the public key of x, R, the tweak and the message,
-- if this input is the same for (w,m) and (w′,m).
/--
info: Frm.Key.sigma_named_won {Pt In X HX HY Tw K Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y (Tw × In) HX HY) (τ : Tw → X) (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY}
  (hY : uY ≠ []) {w w' : Tw} (hw : w' ≠ w) (m : In) (he : ∀ (y r : Y), S.enc y r (w, m) = S.enc y r (w', m)) :
  Frm.cma
      (have __src := S.alg;
      { gen := __src.gen, pub := __src.pub, eval := Frm.Key.sigNamed S τ })
      (Frm.Key.sigNamedVf S τ) uY
      (Frm.Key.mover (w, m) (w', m) (Frm.Key.sigMove S (Frm.Key.sub K (τ w') (τ w)) (w, m))) =
    1
-/
#guard_msgs in #check Frm.Key.sigma_named_won
/-- info: 'Frm.Key.sigma_named_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_named_won

/-! ## Shared preprocessing (Section 7) -/

-- Take a pooled standard program with linear maps, o₀ = 0 and a nonempty oracle range; W allowed and in Q; V its distinct,
-- nonempty honest members; a one-time slot on record g < n that names W. If V approves (j,m), record g is dealt to V and every
-- verified-sum opening is delivered, the rows read are distributed exactly as the single-key trace on key j, repeated per
-- party.
/--
info: Frm.Key.pool_completes {Pt Pb In Sl X O HX HY J K α : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {idx : Sl → Option Nat} {d : Nat} (hs : Frm.Std.Shape Γ idx d)
  (hl : Frm.Key.Maps Γ (Frm.Lin K)) (h0 : Γ.o0 = 0) {mk : List Pt → Pb} {n : Nat} {uY : List HY} (hY : uY ≠ [])
  {P : Frm.Pol Pt} {Q : List Pt → Prop} {W V : List Pt} (ok : P.ok W) (hQ : Q W)
  (hV : ∀ (i : Pt), i ∈ V ↔ i ∈ W ∧ P.cor i = false) (hn : V.Nodup) (ne : V ≠ []) {g : Nat} {a : Sl} (hg : g < n)
  (ha : idx a = some g) (hw : ∀ (p : Pb), Γ.W a [p, mk W] = some W) {F : Frm.Alg X Pb In α HX HY} {D : Skel.Dist X}
  (x0 : X) (u : List J) (j0 j : J) (m : In) (G : List (List (Option O)) → Rat) :
  (Skel.Prog.out (Frm.Key.wholeRun Γ.once W V g a (j, m) d)
          (Frm.scheme (Frm.Key.pool Γ j0) P uY
              ((Frm.Ad.vbox (Frm.Key.linBox K P.cor Q)).on (Frm.Key.poolSrc F x0 u D mk n))).sys).E
      G =
    (Frm.Key.many F x0 u).gen.E fun k =>
      D.E fun x =>
        (Skel.Prog.run (Skel.lazy uY) (Frm.Std.trace Γ a [F.pub (k j), mk W] m (Frm.Std.two (k j) x) d []).prog []).E
          fun r => G (Frm.Live.delivered Γ V d r.fst)
-/
#guard_msgs in #check Frm.Key.pool_completes
/-- info: 'Frm.Key.pool_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_completes

-- Assume key generation and the record distribution have total probability 1. Then the protocol of a pooled program over the
-- resource for openings on the pooled standard source answers every honest and adversarial call with total probability 1, and
-- the pool's ideal execution gives total probability 1 to any adversary whose coins do. This shows termination only.
/--
info: Frm.Key.pool_live {Pt Pb In Sl X O Out HX HY J α : Type} {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X}
  (hg : F.gen.mass = 1) (hD : D.mass = 1) (x0 : X) (u : List J) (mk : List Pt → Pb) (n : Nat)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (j0 : J) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt (J → X) O) {uY : List HY}
  (hY : uY ≠ []) :
  Comp.Live (Frm.scheme (Frm.Key.pool Γ j0) P uY ((Frm.box B).on (Frm.Key.poolSrc F x0 u D mk n))) Frm.any Frm.anyA
      (Sum.elim Frm.any (Sum.elim (Sum.elim Frm.any Frm.any) Frm.any))
      (Sum.elim (fun x => 0) (Sum.elim (Sum.elim (fun x => 0) fun x => 0) fun x => 0)) 0 ∧
    ∀
      (T :
        Skel.Prog (Frm.SH Pt (J × In) HX ⊕ Frm.EA Pt (J × In) Sl ⊕ Frm.Std.SA Pt ⊕ HX)
          (Frm.SB (J → Pb) HY ⊕ Frm.EC Pt (J → Pb) (J × In) O ⊕ ((J → Pb) ⊕ Bool) ⊕ HY) α),
      Frm.Std.Full T → (T.out (Frm.ideal (Frm.Key.pool Γ j0) P B.x0 uY (Frm.Key.poolSrc F x0 u D mk n)).sys).mass = 1
-/
#guard_msgs in #check Frm.Key.pool_live
/-- info: 'Frm.Key.pool_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_live

-- Small example: Schnorr over a finite field K with any g ∈ Y, three parties, party 0 corrupt, signer sets of two distinct
-- parties, two keys and two shared nonce slots. The pooled program is 0-simulatable from the output, and an honest session in
-- the ideal execution verifies with probability 1. Forgery has probability 1 if approvals cover every key, and at least 1 −
-- 2/|K| if sessions are named by slot and key.
/--
info: Frm.Key.pool_example {K Y : Type} [Lean.Grind.Field K] [Frm.Mod K Y] {u : List K} (hn : u.Nodup) (hu : ∀ (x : K), x ∈ u)
  (g : Y) :
  have S := Frm.Key.sigEx u g;
  have src := Frm.Key.poolSrc S.alg 0 [false, true] (Skel.Dist.unif u) Frm.Sig.mkSlot 2;
  Frm.Std.OutSim (Frm.Key.pool (Frm.Sig.late S) false) (Frm.Key.many S.alg 0 [false, true])
      (fun x => Skel.Dist.map (fun x x_1 => x) (Skel.Dist.unif u)) (fun W x => Frm.Sig.mkSlot W) some 2 u
      (Frm.Key.poolSim Frm.Sig.simLate) 0 ∧
    (Skel.Prog.out
              (Frm.Key.approveAll (true, 7)
                ((Comp.inR (Frm.Key.session 1 [0, 1] 0 0 (true, 7) 2)).bind
                  (Frm.Key.thenKey 1 fun p vs => S.vf (p true) 7 (Frm.Key.sigOf vs)))
                [0, 1])
              (Frm.ideal (Frm.Key.pool (Frm.Sig.late S) false) Frm.Key.polEx (fun x => 0) u src).sys).Pr
          id =
        1 ∧
      Frm.forge Frm.Key.polEx true (fun p m o => S.vf (p m.fst) m.snd o)
            (Frm.Key.anyKey [false, true]
              (Frm.ideal (Frm.Key.pool (Frm.Sig.late S) false) Frm.Key.polEx (fun x => 0) u src))
            (Frm.Key.otherKey Frm.Key.sigOf false true 7 1 [0, 1] 0 0 2) =
          1 ∧
        1 - 2 * (↑u.length)⁻¹ ≤
          Frm.forge Frm.Key.polEx true (fun p m o => S.vf (p m.fst) m.snd o)
            (Frm.ideal (Frm.Key.perKey (Frm.Sig.late S) false) Frm.Key.polEx (fun x => 0) u src)
            (Frm.Key.shareAttack S 1 [0, 1] false true Fin.val)
-/
#guard_msgs in #check Frm.Key.pool_example
/-- info: 'Frm.Key.pool_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_example

-- For the coins that the dealer of a pool draws for a slot, the share of each party is one share of the value of the slot, the
-- same under all keys.
/--
info: Frm.Key.pool_once {Pt X J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (f : Nat) (pt inv : Pt → K)
  (us : List (J → X)) (xs : List X) (g : Nat) (ρ : Nat → J → X) (h : (Frm.Key.poolCoins K us xs f (g + 1)).Supp ρ) :
  ∃ ρ',
    (Frm.Lss.coins K (Skel.Dist.unif xs) f).Supp ρ' ∧
      ∀ (x : X) (i k : Pt),
        Frm.Dl.plain (Frm.Dl.sham f pt inv []) (fun x_1 => x) ρ i k = fun x_1 =>
          Frm.Dl.plain (Frm.Dl.sham f pt inv []) x ρ' i k
-/
#guard_msgs in #check Frm.Key.pool_once
/-- info: 'Frm.Key.pool_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_once

-- In the standard source of a pool, each slot is created as a constant vector.
/--
info: Frm.Key.std_common {Pt Pb X J : Type} (gen : Skel.Dist (J → X)) (pub : (J → X) → Pb) (D : Skel.Dist X)
  (mk : List Pt → Pb) (n : Nat) :
  Frm.Key.Common (Frm.Dl.stdBorn gen pub (fun x => Skel.Dist.map (fun x x_1 => x) D) mk n)
-/
#guard_msgs in #check Frm.Key.std_common
/-- info: 'Frm.Key.std_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.std_common

-- In the source of a pool with public presignatures, each slot is created as a constant vector.
/--
info: Frm.Key.pre_common {Pt Pb Pp In X Out HX HY J : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (D : Skel.Dist (Pp × X))
  (x0 : X) (u : List J) (mk : List Pt → Pp → J → Pb) (n : Nat) :
  Frm.Key.Common (Frm.Dl.preBorn (Frm.Key.manyPre F D x0 u) mk n)
-/
#guard_msgs in #check Frm.Key.pre_common
/-- info: 'Frm.Key.pre_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pre_common

-- Shamir openings among 2f+1 parties on the dealer of a pool serve: behind a network that delivers, honest members get the
-- values.
/--
info: Frm.Key.pool_dealt_serves {Pt Pb X O A C L J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {us : List (J → X)} {xs : List X} {Y : Frm.Src Pt Pb (J → X) A C}
  (um : ∀ (x : J → X), x ∈ us) (xm : ∀ (x : X), x ∈ xs) (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (B : Frm.BoxPar Pt (J → X) O) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear K B) (cap : Option Nat) :
  Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole cap).on Y)
    (Frm.Lss.relay (Frm.Dl.sham f pt inv []) B.cor (fun i r x e => (i, r, e)) A C)
    (Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Key.poolDealer f pt inv B.cor us xs Z))
-/
#guard_msgs in #check Frm.Key.pool_dealt_serves
/-- info: 'Frm.Key.pool_dealt_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_dealt_serves

-- A list of all vectors of keys exists for finite types, and three parties at the points 1, 2, 3 of Z_7, one of them corrupt,
-- meet the conditions on points and sets for degree 1.
/--
info: Frm.Key.pool_dealt_met (J X : Type) [Arith.FinT J] [Arith.FinT X] :
  (∃ us, us.Nodup ∧ ∀ (x : J → X), x ∈ us) ∧
    (Frm.Dl.Few 1 (fun i => [1, 2, 3].getD (↑i) 0) (fun i => [1, 4, 5].getD (↑i) 0) [0] fun i => decide (i = 0)) ∧
      Frm.Dl.Big (2 * 1 + 1) [0, 1, 2]
-/
#guard_msgs in #check Frm.Key.pool_dealt_met
/-- info: 'Frm.Key.pool_dealt_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_dealt_met

-- For two-nonce Schnorr with public nonces (φ(d), φ(e)), pooled over keys indexed by J with at most n presignatures shared by
-- all keys, the ideal execution realizes with error 0 the many-key game with presignatures. An explicit simulator replays the
-- signature s as the single opened value.
/--
info: Frm.Key.pool_pair {Pt In HX HY X J K : Type} [Lean.Grind.CommRing K] {Y : Type} [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) {u : List J} (hu : ∀ (j : J), j ∈ u) (j0 : J)
  (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
  have F := Frm.Key.manyPre (S.two enc₂) ((S.two enc₂).pre (0, 0)) (0, 0) u;
  Comp.Realizes 0
    (Frm.ideal (Frm.Key.pool (Frm.Sig.pair S enc₂) j0) P (fun x => (0, 0)) uY
      (Frm.Pre.preSrc F (fun W p x => Sum.inr (W, p)) n))
    (Frm.Pre.simPre (Frm.Key.pool (Frm.Sig.pair S enc₂) j0) P (fun W p x => Sum.inr (W, p)) n fun a p m =>
      Frm.Sig.simOne id a (List.map (fun x => x m.fst) p) m.snd)
    (Frm.Pre.preRes F P uY)
-/
#guard_msgs in #check Frm.Key.pool_pair
/-- info: 'Frm.Key.pool_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_pair

-- In pooled threshold BLS over F_open with linear maps, inputs are pairs of key index and message, and slots are reusable. A
-- fixed adversary has an honest party approve (j, m), gives it the key, and asks it to begin a session on (j′, m) with j′ ≠ j.
-- It forges with probability 0, since an approval for key j starts no session under j′.
/--
info: Frm.Key.key_named_bls {Pt In HX J Nm K G Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] {P : Frm.Pol Pt} (u : List J)
  (j0 : J) {j j' : J} (hj : j' ≠ j) (m : In) (i : Pt) (W : List Pt) (mk : List Pt → G) (uY : List G) (gen : Skel.Dist K)
  (g : G) (enc : G → In → HX) (e : G → G → Gt) (Q : List Pt → Prop) (a : Nm) :
  Frm.forge P false (fun p m o => Frm.Ev.blsVf g enc e (p m.fst) m.snd o)
      (Frm.scheme (Frm.Key.pool ((Frm.Ev.bls gen g enc).prg false 0) j0) P uY
        ((Frm.box (Frm.Key.linBox K P.cor Q)).on
          (Frm.Key.poolSrc (Frm.Ev.bls gen g enc).alg 0 u (Skel.Dist.pure 0) mk 0)))
      (Frm.Key.beginOther a j j' m i W) =
    0
-/
#guard_msgs in #check Frm.Key.key_named_bls
/-- info: 'Frm.Key.key_named_bls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.key_named_bls

-- For pooled BLS keys where each approval of (j, m) counts for every key, an adversary approving only (j, m) forges on (j′, m),
-- j′ ≠ j, with probability 1 against the parties over F_open. This assumes e(xh, g) = e(h, xg), allowed sets contain an honest
-- member, and some honest party lies in an allowed set accepted by F_open.
/--
info: Frm.Key.key_needed_bls {Pt In HX J : Type} {P : Frm.Pol Pt}
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) {u : List J} (hu : ∀ (j : J), j ∈ u) (j0 : J) {j j' : J}
  (hj : j' ≠ j) (m : In) {i : Pt} {W : List Pt} (ok : P.ok W) (hi : P.cor i = false) (hW : i ∈ W) {Nm K G Gt : Type}
  [Lean.Grind.CommRing K] [Frm.Mod K G] {mk : List Pt → G} {uY : List G} (gen : Skel.Dist K) (g : G) (enc : G → In → HX)
  (e : G → G → Gt) (he : ∀ (x : K) (h : G), e (Frm.Mod.smul x h) g = e h (Frm.Mod.smul x g)) (hg : gen.mass = 1)
  (hY : uY ≠ []) {Q : List Pt → Prop} (hQ : Q W) (a : Nm) :
  Frm.forge P false (fun p m o => Frm.Ev.blsVf g enc e (p m.fst) m.snd o)
      (Frm.Key.anyKey u
        (Frm.scheme (Frm.Key.pool ((Frm.Ev.bls gen g enc).prg false 0) j0) P uY
          ((Frm.box (Frm.Key.linBox K P.cor Q)).on
            (Frm.Key.poolSrc (Frm.Ev.bls gen g enc).alg 0 u (Skel.Dist.pure 0) mk 0))))
      (Frm.Key.beginOther a j j' m i W) =
    1
-/
#guard_msgs in #check Frm.Key.key_needed_bls
/-- info: 'Frm.Key.key_needed_bls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.key_needed_bls

-- In a pooled Σ-protocol signature with sessions named per slot and key, one nonce serves all keys. Against the parties over
-- F_open, an adversary forges with probability at least 1 − 2β, where β bounds each challenge's probability. Four signatures
-- from the sole honest member of an allowed W, on two nonces under keys j ≠ j′, reveal x_j.
/--
info: Frm.Key.slot_once_run {Pt In X HX HY J K Y : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {P : Frm.Pol Pt} (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  (Q : List Pt → Prop) (u : List J) (j0 : J) {j j' : J} (hj : j' ≠ j) {m : Fin 5 → In}
  (hm : ∀ (a b : Fin 5), m a = m b → a = b) (he : ∀ (y y' r r' : Y) (a b : In), S.enc y r a = S.enc y' r' b → a = b)
  {i : Pt} {W : List Pt} (ok : P.ok W) (hQ : Q W) (hi : P.cor i = false) (hW : i ∈ W)
  (one : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {uY : List HY}
  (hY : uY ≠ []) {β : Rat} (hβ : ∀ (c : K), ((Skel.Dist.unif uY).Pr fun h => decide (S.chal h = c)) ≤ β) :
  1 - 2 * β ≤
    Frm.forge P true (fun p m o => S.vf (p m.fst) m.snd o)
      (Frm.scheme (Frm.Key.perKey (Frm.Sig.late S) j0) P uY
        ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Key.poolSrc S.alg 0 u (Skel.Dist.unif S.uX) Frm.Sig.mkSlot 2)))
      (Frm.Key.shareRun S i W j j' m)
-/
#guard_msgs in #check Frm.Key.slot_once_run
/-- info: 'Frm.Key.slot_once_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.slot_once_run

-- Counterexample: pooled threshold ECDSA over F_open (finite field K, g ≠ 0) whose presignature records store k⁻¹x_{j₀} for a
-- fixed key j₀, not the key in use. Signing only (j₁,m), j₁ ≠ j₀, in an allowed set whose only honest member approved it, an
-- adversary forges on (j₀,m) with probability ≥ 1 − 2t/(|K|−1), where t bounds the nonzero k sharing one value conv(kg).
/--
info: Frm.Key.Ecdsa.tied_run {Pt K G In HX HY J : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t)
  (hu : Frm.Inv.All u) (hg : g ≠ 0) {uY : List HY} (hY : uY ≠ []) {js : List J} (hj : ∀ (j : J), j ∈ js) {j0 j1 : J}
  (hne : j0 ≠ j1) (j : J) (P : Frm.Pol Pt) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  (Q : List Pt → Prop) {W : List Pt} (ok : P.ok W) (hQ : Q W) {i : Pt} (hW : i ∈ W) (hi : P.cor i = false)
  (one : ∀ (j : Pt), j ∈ W → P.cor j = false → j = i) (n : Nat) (m : In) :
  1 - 2 * Frm.Inv.slotErr u t ≤
    Frm.forge P true (fun p m σ => Frm.Inv.ecdsaVf g conv pt hs (p m.fst) m.snd σ)
      (Frm.scheme (Frm.Key.pool (Frm.Key.Ecdsa.prg g conv pt hs) j) P uY
        ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Key.Ecdsa.tied u g conv pt hs js j0 (n + 1))))
      (Frm.Key.Ecdsa.swapRun conv W i j0 j1 m)
-/
#guard_msgs in #check Frm.Key.Ecdsa.tied_run
/-- info: 'Frm.Key.Ecdsa.tied_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.tied_run

/-! ## Compositions (Section 7) -/

-- Suppose every map an online program may open, for every slot, public data, input, earlier values and oracle answers, is
-- affine over K and reads only the slot's records. Then every map of its pooled program, which holds J-indexed vectors, takes
-- inputs (j, m) and opens each map on component j, is affine and reads only those records, for any j₀.
/--
info: Frm.Key.pool_aff {Pt Pb In Sl X O HX HY J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} (h : Frm.Key.Maps Γ (Frm.Key.Aff K)) (j0 : J) :
  Frm.Key.Maps (Frm.Key.pool Γ j0) (Frm.Key.Aff K)
-/
#guard_msgs in #check Frm.Key.pool_aff
/-- info: 'Frm.Key.pool_aff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_aff

/-! ## Adaptive corruption: model and transfer (Section 7) -/

-- Under adaptive corruptions, let each program step make at most L calls of H, and take any simulator for the MPC layer. If a
-- distinguisher costs at most n on every path, at h per call of H and hL+o per party activation, then the reduction running it
-- with the simulators costs at most n, at h per call of H, o per Open and nothing else.
/--
info: Frm.Ad.reduction_budget {Pt Pb In Sl X O HX HY A C A' C' α : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O)
  (σ : Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ Unit) ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ List Pt))
  (h o : Nat)
  {T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕ C' ⊕ HY) α}
  {n : Nat} (hT : Skel.Prog.Budget (Frm.Ad.tCost h (h * L + o)) T n) :
  Skel.Prog.Budget (Frm.Ad.sCost h o)
    (Frm.Ad.toStill Γ ok fit
      ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
            (Frm.Ad.simA Γ ok B A C)).absorb
        T))
    n
-/
#guard_msgs in #check Frm.Ad.reduction_budget
/-- info: 'Frm.Ad.reduction_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.reduction_budget

-- In the cost measure for the adversary against the real system, each call of H at either interface costs h and each
-- activation, begin or next of a session, costs a. Approvals, key requests, corruptions, adversary-side party queries and calls
-- to the adversary's own resource cost 0.
/--
info: Frm.Ad.tCost_counts {Pt In Sl HX A : Type} (h a : Nat) (x : HX) (y : Pt × Frm.Act Sl In) (i : Pt) (p : Frm.Appr Pt In)
  (q : A) :
  have c := Frm.Ad.tCost h a;
  c (Sum.inl (Sum.inl (Frm.SH.hash x))) = h ∧
    c (Sum.inr (Sum.inr (Sum.inr x))) = h ∧
      c (Sum.inr (Sum.inl (Sum.inl y))) = a ∧
        c (Sum.inl (Sum.inr i)) = 0 ∧
          c (Sum.inl (Sum.inl (Frm.SH.approve p))) = 0 ∧
            c (Sum.inl (Sum.inl (Frm.SH.key i))) = 0 ∧
              c (Sum.inr (Sum.inl (Sum.inr i))) = 0 ∧ c (Sum.inr (Sum.inr (Sum.inl q))) = 0
-/
#guard_msgs in #check Frm.Ad.tCost_counts
/-- info: 'Frm.Ad.tCost_counts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Ad.tCost_counts

-- In the cost measure for the reduction, each call of H at the honest interface or the adversary's interface costs h, and each
-- Open of a session costs o.
/--
info: Frm.Ad.sCost_counts {Pt In Sl HX A : Type} (h o : Nat) (x : HX) (a : Sl) (m : In) :
  have c := Frm.Ad.sCost h o;
  c (Sum.inl (Frm.SH.hash x)) = h ∧ c (Sum.inr (Sum.inr (Sum.inr x))) = h ∧ c (Sum.inr (Sum.inl (Frm.EA.opn a m))) = o
-/
#guard_msgs in #check Frm.Ad.sCost_counts
/-- info: 'Frm.Ad.sCost_counts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Ad.sCost_counts

-- Under adaptive corruptions and with no echo, let each program step make at most L calls of H, and take any simulator of the
-- layer for sums. If a distinguisher costs at most n on every path, at h per call of H and hL+o per party activation, then the
-- reduction running it with the simulators costs at most n, at h per call of H, o per Open and nothing else.
/--
info: Frm.Ad.W.reduction_budget {Pt Pb In Sl X O HX HY A C A' C' α : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (h o : Nat) (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O)
  (σ :
    Comp.Simu A' C' ((Frm.Ad.W.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ Unit)
      ((Frm.Ad.W.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕ C' ⊕ HY) α}
  {n : Nat} (hT : Skel.Prog.Budget (Frm.Ad.tCost h (h * L + o)) T n) :
  Skel.Prog.Budget (Frm.Ad.sCost h o)
    (Frm.Ad.toStill Γ ok fit
      ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
            (Frm.Ad.W.simA Γ ok B A C)).absorb
        T))
    n
-/
#guard_msgs in #check Frm.Ad.W.reduction_budget
/-- info: 'Frm.Ad.W.reduction_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.reduction_budget

-- One party runs a program that opens one value, with the identity as simulator of the layer. After an approval and one
-- activation the reduction makes at most one Open for any number of looks at the sum, one look does make an Open, and without
-- the activation no number of looks does.
/--
info: Frm.Ad.W.looks_open_once :
  have red := fun T =>
    Frm.Ad.toStill Frm.Ad.W.onePrg (fun x => True) (fun x => True)
      (((((Comp.Simu.id ((Frm.Ad.W.BN Unit (Frm.Lab Unit Unit) Unit Unit ⊕ Unit) ⊕ Unit)
                        ((Frm.Ad.W.BD Unit (Frm.Lab Unit Unit) Unit Unit ⊕ Unit) ⊕ List Unit)).left
                    Unit Unit).right
                (Unit × Frm.Act Unit Unit ⊕ Unit) (Unit ⊕ Option (Frm.Late.Phs Unit Unit Unit Unit Unit Unit))).comp
            (Frm.Ad.W.simA Frm.Ad.W.onePrg (fun x => True)
              { cor := fun x => false, Q := fun x => True, adm := fun x x_1 => True, x0 := () } Unit Unit)).absorb
        T);
  (∀ (k : Nat), Skel.Prog.Budget (Frm.Ad.sCost 0 1) (red (Frm.Ad.W.lookAt true k)) 1) ∧
    ¬Skel.Prog.Budget (Frm.Ad.sCost 0 1) (red (Frm.Ad.W.lookAt true 1)) 0 ∧
      ∀ (k : Nat), Skel.Prog.Budget (Frm.Ad.sCost 0 1) (red (Frm.Ad.W.lookAt false k)) 0
-/
#guard_msgs in #check Frm.Ad.W.looks_open_once
/-- info: 'Frm.Ad.W.looks_open_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.looks_open_once

-- Under adaptive corruptions, on any layer for openings, let a program step call H at most L times and Sim at most c times. The
-- EUF-CMA adversary of the reduction calls H at most qH times, if qH bounds the forger's calls of H plus L+c per party
-- activation, and the signer at most qS times, if qS bounds the activations.
/--
info: Frm.Ad.cma_budget {Pt Pb In Sl X O Out HX HY A' C' : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L c : Nat}
  (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O) (mk : List Pt → Pb) (idx : Sl → Option Nat)
  (n : Nat) {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (hc : ∀ (a : Sl) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c) (o0 : Out)
  (σ :
    Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) ⊕ Unit)
      ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕ C' ⊕ HY) (Pt × In × Out)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.Ad.tCost 1 (L + c)) T qH) (h2 : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS)
  (p : Pb) :
  have Z :=
    Frm.Ev.toCma
      ((Frm.Std.simStd Γ (Frm.Ad.pol ok []) mk idx n sim).absorb
        (Frm.Ad.toStill Γ ok fit
          ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
                (Frm.Ad.simA Γ ok B (Frm.Std.SA Pt) (Pb ⊕ Bool))).absorb
            T)))
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ad.cma_budget
/-- info: 'Frm.Ad.cma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.cma_budget

-- The same counts hold if the shares and openings lie over an extension field.
/--
info: Frm.Ad.Ext.cma_budget {Pt Pb In Sl X X' O O' Out HX HY A' C' : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L c : Nat}
  (E : Frm.Ad.Ext.Lift X X' O O') (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X' O')
  (mk : List Pt → Pb) (idx : Sl → Option Nat) (n : Nat) {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (hc : ∀ (a : Sl) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c) (o0 : Out)
  (σ :
    Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X' O' ⊕ Frm.Std.SA Pt) ⊕ Unit)
      ((Frm.BD Pt (Frm.Lab Sl In) X' O' ⊕ Pb ⊕ Bool) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X' O')) ⊕ C' ⊕ HY) (Pt × In × Out)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.Ad.tCost 1 (L + c)) T qH) (h2 : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS)
  (p : Pb) :
  have Z :=
    Frm.Ev.toCma
      (((E.sim (Frm.Std.SA Pt ⊕ HX) ((Pb ⊕ Bool) ⊕ HY)).comp (Frm.Std.simStd Γ (Frm.Ad.pol ok []) mk idx n sim)).absorb
        (Frm.Ad.toStill (E.prg Γ) ok fit
          ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X' O'))).comp
                (Frm.Ad.simA (E.prg Γ) ok B (Frm.Std.SA Pt) (Pb ⊕ Bool))).absorb
            T)))
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ad.Ext.cma_budget
/-- info: 'Frm.Ad.Ext.cma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Ext.cma_budget

-- The program of UOV and MAYO calls H at most once in a step, and its Sim does not call H, so these counts hold with L = 1 and
-- c = 0.
/--
info: Frm.Ad.Ext.oil_calls {K Sa Mat T U V Oil Pk HY Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K Sa] [Frm.Mod K V]
  (M : Frm.Key.Mayo Sa Mat T U V Oil Pk HY) :
  (M.prog K).Calls 1 ∧
    ∀ (a : Nat) (p : List (Pk ⊕ List Pt)) (m : In) (o : Sa × V),
      Skel.Prog.Budget (fun x => 1) (Frm.Key.Mayo.sim K a p m o) 0
-/
#guard_msgs in #check Frm.Ad.Ext.oil_calls
/-- info: 'Frm.Ad.Ext.oil_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Ext.oil_calls

-- The counts of Ad.cma_budget hold with no echo, for any simulator of the layer for sums.
/--
info: Frm.Ad.W.cma_budget {Pt Pb In Sl X O Out HX HY A' C' : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L c : Nat}
  (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O) (mk : List Pt → Pb) (idx : Sl → Option Nat)
  (n : Nat) {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (hc : ∀ (a : Sl) (p : List Pb) (m : In) (o : Out), Skel.Prog.Budget (fun x => 1) (sim a p m o) c) (o0 : Out)
  (σ :
    Comp.Simu A' C' ((Frm.Ad.W.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) ⊕ Unit)
      ((Frm.Ad.W.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕ C' ⊕ HY) (Pt × In × Out)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.Ad.tCost 1 (L + c)) T qH) (h2 : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS)
  (p : Pb) :
  have Z :=
    Frm.Ev.toCma
      ((Frm.Std.simStd Γ (Frm.Ad.pol ok []) mk idx n sim).absorb
        (Frm.Ad.toStill Γ ok fit
          ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
                (Frm.Ad.W.simA Γ ok B (Frm.Std.SA Pt) (Pb ⊕ Bool))).absorb
            T)))
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ad.W.cma_budget
/-- info: 'Frm.Ad.W.cma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.cma_budget

-- For two-round Schnorr signatures on sums under adaptive corruptions and any simulator of the layer, the EUF-CMA adversary
-- calls H at most once per call of H and per party activation, and the signer at most once per activation.
/--
info: Frm.Ad.Pad.schnorr_calls {K Pt X Y In HX HY A' C' : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X (Y × X)) (n : Nat)
  (σ :
    Comp.Simu A' C' ((Frm.Ad.W.BN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA Pt) ⊕ Unit)
      ((Frm.Ad.W.BD Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt (Frm.Sig.Pub Pt Y) In HX HY ((Pt × Frm.Act Nat In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X))) ⊕ C' ⊕ HY) (Pt × In × Y × X)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.Ad.tCost 1 1) T qH) (h2 : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS)
  (p : Frm.Sig.Pub Pt Y) :
  have Z :=
    Frm.Ev.toCma
      ((Frm.Std.simStd (Frm.Sig.late S) (Frm.Ad.pol ok []) Frm.Sig.mkSlot some n Frm.Sig.simLate).absorb
        (Frm.Ad.toStill (Frm.Sig.late S) ok fit
          ((((σ.left HX HY).right (Pt × Frm.Act Nat In ⊕ Pt)
                    (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X)))).comp
                (Frm.Ad.W.simA (Frm.Sig.late S) ok B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).absorb
            T)))
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ad.Pad.schnorr_calls
/-- info: 'Frm.Ad.Pad.schnorr_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.schnorr_calls

-- The same counts hold for one-round BLS signatures on sums.
/--
info: Frm.Ad.Pad.bls_calls {K Pt G₁ G₂ In HX Nm A' C' : Type} [Lean.Grind.Field K] [Frm.Mod K G₁] [Frm.Mod K G₂]
  (gen : Skel.Dist K) (g₂ : G₂) (enc : G₂ → In → HX) (once : Bool) (mk : List Pt → G₂) (ok fit : List Pt → Prop)
  (B : Frm.BoxPar Pt K G₁)
  (σ :
    Comp.Simu A' C' ((Frm.Ad.W.BN Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ Frm.Std.SA Pt) ⊕ Unit)
      ((Frm.Ad.W.BD Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ G₂ ⊕ Bool) ⊕ List Pt))
  {T :
    Frm.Ad.GP Pt G₂ In HX G₁ ((Pt × Frm.Act (Nm × List Pt) In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt G₂ In (Nm × List Pt) K G₁)) ⊕ C' ⊕ G₁) (Pt × In × Option G₁)}
  {qH qS : Nat} (h1 : Skel.Prog.Budget (Frm.Ad.tCost 1 1) T qH) (h2 : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS)
  (p : G₂) :
  have F := Frm.Ev.bls gen g₂ enc;
  have Γ := F.prg once 0;
  have Z :=
    Frm.Ev.toCma
      ((Frm.Std.simStd Γ (Frm.Ad.pol ok []) mk (fun x => none) 0 F.sim).absorb
        (Frm.Ad.toStill Γ ok fit
          ((((σ.left HX G₁).right (Pt × Frm.Act (Nm × List Pt) In ⊕ Pt)
                    (Unit ⊕ Option (Frm.Late.Phs Pt G₂ In (Nm × List Pt) K G₁))).comp
                (Frm.Ad.W.simA Γ ok B (Frm.Std.SA Pt) (G₂ ⊕ Bool))).absorb
            T)))
      p;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) Z qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) Z qS
-/
#guard_msgs in #check Frm.Ad.Pad.bls_calls
/-- info: 'Frm.Ad.Pad.bls_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.bls_calls

-- In every state, the simulators of plain sums, of verified sums with ideal tags and of verified sums with dealt tags answer a
-- call of the adversary with at most 3, 12 and 24 calls of any kind to the resource for sums, whatever the length of the log.
/--
info: Frm.Ad.Pad.layer_calls {K Pt L X O A C T : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] [Arith.FinT T] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  (h : Frm.Ad.Pad.Degree K pt B m g) (d e : Nat) :
  ((Frm.Ad.Pad.plainSim L A C h).Cost (fun x => 3) fun x => 1) ∧
    ((Frm.Ad.Pad.sharesSim L A C h d).Cost (fun x => 12) fun x => 1) ∧
      (Frm.Ad.Pad.taggedSim L T A C h d e).Cost (fun x => 24) fun x => 1
-/
#guard_msgs in #check Frm.Ad.Pad.layer_calls
/-- info: 'Frm.Ad.Pad.layer_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.layer_calls

-- Under adaptive corruptions, suppose a resource starts with no corrupt parties and does not stop on honest calls, adversary
-- calls, or corruptions that keep the corrupt set allowed. Then the parties' protocol over it and a random oracle does not stop
-- in the same sense. The statement says nothing about outputs or security.
/--
info: Frm.Ad.schemeA_runs {Pt Pb In Sl X O HX HY A C : Type} {fit : List Pt → Prop} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O ⊕ Pt) (Frm.BB Pb O ⊕ Unit) A C} (h : Frm.Ad.Runs fit R) :
  Frm.Ad.Runs fit (Frm.Ad.schemeA Γ ok uY R)
-/
#guard_msgs in #check Frm.Ad.schemeA_runs
/-- info: 'Frm.Ad.schemeA_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.schemeA_runs

-- If the source's initialization and every honest and adversary step have total probability 1, then F_open under adaptive
-- corruptions starts with no corrupt parties and does not stop on honest or adversary calls, which keep the corrupt list. A
-- corruption leaving the list among the allowed corrupt sets adds that party. Only other corruptions stop it.
/--
info: Frm.Ad.boxA_runs {Pt Pb L X O A C : Type} {R : Frm.Src Pt Pb X A C} (fit : List Pt → Prop) (B : Frm.BoxPar Pt X O)
  (h : Frm.Ad.Whole R) : Frm.Ad.Runs fit (Frm.Ad.boxA fit B R)
-/
#guard_msgs in #check Frm.Ad.boxA_runs
/-- info: 'Frm.Ad.boxA_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.boxA_runs

-- For every n, three sources drawing all n records at the start have initial draw and every step of total probability 1: the
-- standard source with records from D(k), the source with presignatures Pre, and the Σ-protocol source with uniform nonces.
-- This assumes that key generation and, on generated keys, D(k) or Pre have total probability 1 and the nonce list is nonempty.
/--
info: Frm.Ad.early_whole {Pt Pb Pp In X Out HX HY K Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] (n : Nat) :
  (∀ (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb),
      gen.mass = 1 → (∀ (k : X), gen.Supp k → (D k).mass = 1) → Frm.Ad.Whole (Frm.Ad.stdEarly gen pub D mk n)) ∧
    (∀ (F : Frm.Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb),
        F.gen.mass = 1 →
          (∀ (k : X) (g : Nat), F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) → Frm.Ad.Whole (Frm.Ad.preEarly F mk n)) ∧
      ∀ (S : Frm.Sig.Sigma K X Y In HX HY) (sh : Nat → Bool),
        S.gen.mass = 1 → S.uX ≠ [] → Frm.Ad.Whole (Frm.Sig.src S sh n)
-/
#guard_msgs in #check Frm.Ad.early_whole
/-- info: 'Frm.Ad.early_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.early_whole

-- For a scheme with an oil space, a salt of total probability 1 and n+1 slots drawn with the key at the start: the draw runs with
-- exactly the probability that the key has vinegar values of full rank; the standard source exceeds it by at most the
-- probability of a key without any; and if key generation runs and gives no such key, the source does not stop.
/--
info: Frm.Oil.early_runs {K Key Pk Sa Vn U V J : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J} (h : S.Ok)
  (hs : S.salt.mass = 1) (Pt In : Type) (col : Key → V → J → U) (n : Nat) :
  have early := Frm.Ad.stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1);
  (early.init.mass = S.gen.Pr fun k => decide (∃ v, S.Full k (S.vin v))) ∧
    Comp.Le (S.gen.Pr fun k => decide ¬∃ v, S.Full k (S.vin v))
        (Frm.Std.stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1)) early ∧
      (S.gen.mass = 1 → (∀ (k : Key), S.gen.Supp k → ∃ v, S.Full k (S.vin v)) → Frm.Ad.Whole early)
-/
#guard_msgs in #check Frm.Oil.early_runs
/-- info: 'Frm.Oil.early_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.early_runs

-- Over a finite commutative ring with 0 ≠ 1 and with at least one vinegar variable, the source with n+1 slots drawn at the start
-- does not stop on keys with any distribution of oil matrices, P1 = 0 and P2 as in Oil.uov_full (UOV of each size) or as in
-- Oil.whip_full (whipped map with one oil variable). For both maps with at least one equation, each oil matrix has a key, with
-- P1 = P2 = 0, at which the draw of a slot has total probability 0.
/--
info: Frm.Oil.early_keys {K Sa : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Frm.Mod K Sa] {v o m κ : Nat} (h01 : 0 ≠ 1)
  {salt : Skel.Dist Sa} (hs : salt.mass = 1) (Pt In : Type) (n : Nat) :
  (∀ (d : Skel.Dist (Frm.Oil.Mat K (v + 1) m))
      (col : Frm.Oil.UKey K (v + 1) m m → (Fin (v + 1) → K) × (Fin m → K) → Fin m → Fin m → K),
      d.mass = 1 →
        have S := Frm.Oil.uov (Skel.Dist.map (fun O => Frm.Oil.key O fun j a => a = j) d) salt;
        Frm.Ad.Whole (Frm.Ad.stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1))) ∧
    (∀ (d : Skel.Dist (Frm.Oil.Mat K (v + 1) 1)) (E : Fin (m + 2) → Fin (m + 2) → Frm.Oil.Mat K (m + 2) (m + 2))
        (col :
          Frm.Oil.UKey K (v + 1) 1 (m + 2) →
            (Fin (m + 2) → (Fin (v + 1) → K) × (Fin 1 → K)) → Fin (m + 2) → Fin (m + 2) → Fin 1 → K),
        d.mass = 1 →
          (∀ (b j : Fin (m + 2)), E 0 b j 0 = if j = b.rev then 1 else 0) →
            have S := (Frm.Oil.uov (Skel.Dist.map (fun O => Frm.Oil.key O fun j x => j = 0) d) salt).whip (m + 2) E;
            Frm.Ad.Whole (Frm.Ad.stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1))) ∧
      ∀ (gen : Skel.Dist (Frm.Oil.UKey K (v + 1) o (m + 1))) (O : Frm.Oil.Mat K (v + 1) o)
        (E : Fin κ → Fin κ → Frm.Oil.Mat K (m + 1) (m + 1)),
        have S := Frm.Oil.uov gen salt;
        have k := Frm.Oil.key O fun x x_1 => False;
        (∀ (col : Frm.Oil.UKey K (v + 1) o (m + 1) → (Fin (v + 1) → K) × (Fin o → K) → Fin (m + 1) → Fin o → K),
            ((S.mayo col).slot K (0, 0, 0, k)).mass = 0) ∧
          ∀
            (col :
              Frm.Oil.UKey K (v + 1) o (m + 1) →
                (Fin κ → (Fin (v + 1) → K) × (Fin o → K)) → Fin (m + 1) → Fin κ → Fin o → K),
            (((S.whip κ E).mayo col).slot K (0, 0, 0, k)).mass = 0
-/
#guard_msgs in #check Frm.Oil.early_keys
/-- info: 'Frm.Oil.early_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.early_keys

-- For one-time slots, with allowed sets the sets of at least t of finitely many parties and every logged approval issued for
-- all sets, an input m is accepted at some time with corrupt set c exactly when at least t parties are in c or have approved m.
/--
info: Frm.Ad.Mut.excused_once {Pt In : Type} {Ps : List Pt} (hn : Ps.Nodup) (ha : ∀ (i : Pt), i ∈ Ps) (t : Nat)
  {l : Frm.Ad.AL Pt In} (hl : ∀ (a : Frm.Appr Pt In), a ∈ l → a.snd.snd = none) (c : List Pt) (m : In) :
  Frm.Ad.Excused (fun W => W.Nodup ∧ t ≤ W.length) true (l, c) m ↔
    t ≤ (List.filter (fun i => decide (i ∈ c ∨ (i, m, none) ∈ l)) Ps).length
-/
#guard_msgs in #check Frm.Ad.Mut.excused_once
/-- info: 'Frm.Ad.Mut.excused_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.excused_once

-- Two parties with allowed set {false, true} run a one-time-slot program that opens the key itself after the echo. The verifier
-- accepts a signature iff φ of it equals the public key k, ignoring the input x. An adversary adaptively corrupts one party,
-- reads the opened key and outputs it on the unapproved input true, winning with probability μ.mass for every φ, μ, x₀.
/--
info: Frm.Ad.Mut.forgeA_won {X Y : Type} (φ : X → Y) (μ : Skel.Dist X) (x0 : X) :
  Frm.Ad.forgeA (fun x => x = [false, true]) true (fun k x x_1 => Skel.Prog.ret (decide (φ x_1 = k)))
      (Frm.Ad.Mut.oneSys φ μ id x0) (Skel.Prog.map (fun x => (false, true, x)) (Frm.Ad.Mut.script x0 false)) =
    μ.mass
-/
#guard_msgs in #check Frm.Ad.Mut.forgeA_won
/-- info: 'Frm.Ad.Mut.forgeA_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.forgeA_won

-- Take two parties with allowed set {false, true} and a one-time-slot program opening the key after the echo. Party false
-- approves input false; the adversary corrupts party true, reads the key and outputs it on input false. With party true corrupt
-- that input is accepted at some time, so the adversary wins with probability 0 for every φ, μ, x₀.
/--
info: Frm.Ad.Mut.forgeA_lost {X Y : Type} (φ : X → Y) (μ : Skel.Dist X) (x0 : X) :
  Frm.Ad.forgeA (fun x => x = [false, true]) true (fun k x x_1 => Skel.Prog.ret (decide (φ x_1 = k)))
      (Frm.Ad.Mut.oneSys φ μ id x0) (Skel.Prog.map (fun x => (false, false, x)) (Frm.Ad.Mut.script x0 false)) =
    0
-/
#guard_msgs in #check Frm.Ad.Mut.forgeA_lost
/-- info: 'Frm.Ad.Mut.forgeA_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.forgeA_lost

-- Let the key k be drawn from a subdistribution μ, the public key be φ(k), the signer on Boolean messages return k, and the
-- verifier accept a signature iff φ of it equals p. In EUF-CMA, querying false and outputting (true,k) wins with the total
-- probability of μ; outputting (false,k) wins with 0; outputting (true,k₀) without queries wins with Pr_{k←μ}[φ(k₀)=φ(k)].
/--
info: Frm.Ad.cma_pins {K Pb : Type} (μ : Skel.Dist K) (φ : K → Pb) (k0 : K) :
  have vf := fun p x k => Skel.Prog.ret (decide (φ k = p));
  Frm.cma (Frm.Ad.leaky μ φ) vf [()] (Frm.Ad.replay k0 true) = μ.mass ∧
    Frm.cma (Frm.Ad.leaky μ φ) vf [()] (Frm.Ad.replay k0 false) = 0 ∧
      (Frm.cma (Frm.Ad.leaky μ φ) vf [()] fun x => Skel.Prog.ret (true, k0)) = μ.Pr fun k => decide (φ k0 = φ k)
-/
#guard_msgs in #check Frm.Ad.cma_pins
/-- info: 'Frm.Ad.cma_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.cma_pins

/-! ## Adaptive corruption: Shamir openings with a solver (Section 7) -/

-- Assume Shamir-type openings meeting the scheme conditions (linear allowed maps, recovery on each opening set), the ordinary
-- dealer, a source whose record values never change, and adaptive corruptions of allowed sets. Then each event has probability,
-- with error 0, under F_open behind a scheduler reading out honest parties' values, at most that under the MPC layer with
-- corrupt parties following the protocol.
/--
info: Frm.Ad.Eng.plain_serves {K Pt Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Ad.Eng.Sch K Pt X O} {B : Frm.BoxPar Pt X O} {D : Skel.Dist (Frm.Ad.Eng.Hid Pt X)} (R : Frm.Src Pt Pb X A C)
  {val : R.σ → Nat → X} (hS : S.Ok B) (hD : S.Fair D) (mD : D.mass = 1) (hR : Frm.Ad.Fixed R val) :
  Comp.Le 0 ((Frm.Ad.Eng.sched Pt L X O A C).on (Frm.Ad.boxA S.fit B R))
    ((Frm.Ad.Eng.relay S L A C).on (Frm.Ad.Eng.plain S B D R val))
-/
#guard_msgs in #check Frm.Ad.Eng.plain_serves
/-- info: 'Frm.Ad.Eng.plain_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.plain_serves

-- For any online program, any test on sets and a random oracle, run the protocol under adaptive corruptions with Shamir-type
-- openings meeting the scheme conditions, the ordinary dealer and a source whose record values never change. Each event then
-- has probability over F_open, behind a scheduler of honest parties' values, at most that over the MPC layer with
-- protocol-following corrupt parties, with error 0.
/--
info: Frm.Ad.Eng.scheme_serves {K Pt Pb X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {S : Frm.Ad.Eng.Sch K Pt X O} {B : Frm.BoxPar Pt X O} {D : Skel.Dist (Frm.Ad.Eng.Hid Pt X)} (R : Frm.Src Pt Pb X A C)
  {val : R.σ → Nat → X} {In Sl HX HY : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY)
  (hS : S.Ok B) (hD : S.Fair D) (mD : D.mass = 1) (hR : Frm.Ad.Fixed R val) :
  Comp.Le 0 (Frm.Ad.schemeA Γ ok uY ((Frm.Ad.Eng.sched Pt (Frm.Lab Sl In) X O A C).on (Frm.Ad.boxA S.fit B R)))
    (Frm.Ad.schemeA Γ ok uY ((Frm.Ad.Eng.relay S (Frm.Lab Sl In) A C).on (Frm.Ad.Eng.plain S B D R val)))
-/
#guard_msgs in #check Frm.Ad.Eng.scheme_serves
/-- info: 'Frm.Ad.Eng.scheme_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.scheme_serves

-- Consider degree-d Shamir sharing over a field of one record with a uniform key, public φ(ξ) for K-linear φ, and a uniform
-- dealer. With up to d adaptive corruptions, d ≥ 1, distinct points with invertible differences, O ≠ 0, and opening sets of 2d
-- distinct parties allowed (not 2d+1), every simulator for F_open has error at least 1.
/--
info: Frm.Ad.Mut.two_d_plain {Pt L X O : Type} {φ : X → O} {δ : Rat} {d : Nat} {K : Type} [Lean.Grind.Field K] [Frm.Mod K X]
  [Frm.Mod K O] {pt inv : Pt → K} (hu : ∀ (i : Pt), inv i * pt i = 1)
  (hd : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) {xs : List X} (hx : xs ≠ []) {W : List Pt} (hn : W.Nodup)
  (h1 : 1 ≤ d) (hW : W.length = 2 * d) (lin : Frm.Lin K [0] fun v => φ (v 0)) {Δ : O} (hΔ : Δ ≠ 0) (l : L)
  (σ : Frm.Ad.Eng.Sg Pt L X O) :
  have B :=
    { cor := fun x => false, Q := fun W => W.Nodup ∧ 2 * d ≤ W.length,
      adm := fun G φ => Frm.Lin K G φ ∧ ∀ (g : Nat), g ∈ G → g < 1, x0 := 0 };
  Comp.Realizes δ
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamir X O pt inv d 1) B (Frm.Ad.Eng.uniform xs pt d 1)
        (Frm.Ad.Eng.keyed Pt φ (Skel.Dist.unif xs)) fun x x_1 => x)
      σ (Frm.Ad.boxA (fun x => x.length ≤ d) B (Frm.Ad.Eng.keyed Pt φ (Skel.Dist.unif xs))) →
    1 ≤ δ
-/
#guard_msgs in #check Frm.Ad.Mut.two_d_plain
/-- info: 'Frm.Ad.Mut.two_d_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.two_d_plain

-- Take the degree-d Shamir MPC layer with m > 0 records and up to f ≥ 1 adaptive corruptions; its dealer has total probability
-- 1 and uses degree-d masks on record 0. The source draws ξ ← μ of total probability 1 and shows ψ(ξ), ψ K-linear; an extra
-- oracle reveals ψ of every record-0 share. A simulator with error δ yields a rewinding inverter, using d+1 parties with
-- interpolation weights, finding a preimage of ψ(ξ) from ψ(ξ) with probability ≥ 1 − (d+1)δ.
/--
info: Frm.Ad.Mut.image_wall {K Pt L X O Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] [Frm.Mod K Y]
  (σ : Frm.Ad.Mut.SI Pt L X O Y) {ψ : X → Y} {μ : Skel.Dist X} {B : Frm.BoxPar Pt X O}
  {D : Skel.Dist (Frm.Ad.Eng.Hid Pt X)} {δ : Rat} {pt inv : Pt → K} {d f m : Nat} (hm : 0 < m) (hf : 1 ≤ f)
  (hD : Frm.Ad.Mut.Polys pt d D) (mμ : μ.mass = 1) (lin : Frm.Lin K [0] fun v => ψ (v 0)) {c : List Pt} {w : Pt → K}
  (hw : ∀ (n : Nat), n < c.length → (Frm.Lss.ksum c fun b => w b * pt b ^ n) = 0 ^ n) (hc : c.length = d + 1)
  (h :
    Comp.Realizes δ (Frm.Ad.Mut.imaged (Frm.Ad.Eng.shamirLe X O pt inv d f m) B D ψ (Frm.Ad.Mut.told Pt ψ μ)) σ
      (Frm.Ad.boxA (fun x => x.length ≤ f) B (Frm.Ad.Mut.told Pt ψ μ))) :
  1 - ↑(d + 1) * δ ≤ μ.E fun x => (Frm.Ad.Mut.invImg σ w c (ψ x)).E fun s => Skel.ind (decide (ψ s = ψ x))
-/
#guard_msgs in #check Frm.Ad.Mut.image_wall
/-- info: 'Frm.Ad.Mut.image_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.image_wall

-- Take degree-d Shamir sharing of one record with shares dealt up front, a dealer of total probability 1 with degree-d masks,
-- and d+1 allowed corruptions. The source draws ξ ← μ of total probability 1 and shows ψ(ξ). A test corrupting d+1 parties and
-- interpolating ξ passes with probability 1; with any simulator on the resource for openings, it passes exactly as often as an
-- inverter built from that simulator finds a preimage of ψ(ξ) from ψ(ξ).
/--
info: Frm.Ad.Mut.many_told {K Pt L X O Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] [Frm.Mod K Y] {ψ : X → Y}
  {μ : Skel.Dist X} {B : Frm.BoxPar Pt X O} {D : Skel.Dist (Frm.Ad.Eng.Hid Pt X)} {pt inv : Pt → K} {d : Nat}
  (hD : Frm.Ad.Mut.Polys pt d D) (mμ : μ.mass = 1) {c : List Pt} {w : Pt → K}
  (hw : ∀ (n : Nat), n < c.length → (Frm.Lss.ksum c fun b => w b * pt b ^ n) = 0 ^ n) (hc : c.length = d + 1) (i : Pt) :
  (Skel.Prog.out (Frm.Ad.Mut.testT ψ w c i)
            (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamirLe X O pt inv d (d + 1) 1) B D (Frm.Ad.Mut.told Pt ψ μ) fun x x_1 =>
                x).sys).E
        Skel.ind =
      1 ∧
    ∀ (σ : Frm.Ad.Mut.SgT Pt L X O Y),
      (Skel.Prog.out (Frm.Ad.Mut.testT ψ w c i)
              (Comp.Simu.on σ (Frm.Ad.boxA (fun x => x.length ≤ d + 1) B (Frm.Ad.Mut.told Pt ψ μ))).sys).E
          Skel.ind =
        μ.E fun x => (Frm.Ad.Mut.invT σ w c (ψ x)).E fun s => Skel.ind (decide (ψ s = ψ x))
-/
#guard_msgs in #check Frm.Ad.Mut.many_told
/-- info: 'Frm.Ad.Mut.many_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.many_told

-- Use the resource for openings with up to f ≥ 1 adaptive corruptions over a source drawing ξ ← μ and showing ψ(ξ), ψ K-linear.
-- Let c be d+1 parties with any weights w, and take any simulator. For each party j, a test checks Σ w_i e_i = ψ(ξ) and ψ(s_j)
-- = e_j, for simulated share images e and corrupted share s_j. If every test accepts with probability ≥ 1−δ, a rewinding
-- inverter recovers a preimage of ψ(ξ) with probability ≥ 1 − (d+1)δ.
/--
info: Frm.Ad.Mut.image_tests {K Pt L X O Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] [Frm.Mod K Y]
  (σ : Frm.Ad.Mut.SI Pt L X O Y) {ψ : X → Y} {μ : Skel.Dist X} {B : Frm.BoxPar Pt X O} {δ : Rat} {d f : Nat}
  (hf : 1 ≤ f) (lin : Frm.Lin K [0] fun v => ψ (v 0)) {c : List Pt} (w : Pt → K) (hc : c.length = d + 1)
  (h :
    ∀ (j : Pt),
      1 - δ ≤
        ((Frm.Ad.Mut.testI ψ w c j).out
              (Comp.Simu.on σ (Frm.Ad.boxA (fun x => x.length ≤ f) B (Frm.Ad.Mut.told Pt ψ μ))).sys).E
          Skel.ind) :
  1 - ↑(d + 1) * δ ≤ μ.E fun x => (Frm.Ad.Mut.invImg σ w c (ψ x)).E fun s => Skel.ind (decide (ψ s = ψ x))
-/
#guard_msgs in #check Frm.Ad.Mut.image_tests
/-- info: 'Frm.Ad.Mut.image_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.image_tests

/-! ## Adaptive corruption: the obstacle (Section 7) -/

-- For f ≥ 1 and a list W of at least g + f + 1 distinct parties, the first g + 1 parties of W, taken as one-party blocks, form
-- exactly g + 1 disjoint blocks inside W. Together they cover g + 1 parties, and each block has at most f parties. This is a
-- combinatorial witness with no system or bound.
/--
info: Frm.Ad.Eng.All.blocks_one {Pt : Type} {g f : Nat} {W : List Pt} (hW : W.Nodup ∧ g + f + 1 ≤ W.length) (h1 : 1 ≤ f) :
  Frm.Ad.Eng.All.Blocks g f W (List.map (fun x => [x]) (List.take (g + 1) W)) ∧
    (List.map (fun x => [x]) (List.take (g + 1) W)).length = g + 1
-/
#guard_msgs in #check Frm.Ad.Eng.All.blocks_one
/-- info: 'Frm.Ad.Eng.All.blocks_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.blocks_one

-- On the source with one record and any public data, the simulator that solves the opened equations by choice has error 0, so
-- the hypothesis of the obstacle has an instance.
/--
info: Frm.Ad.Eng.All.wall_met {K Pt L X O Y : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {pt : Pt → K}
  {g f m : Nat} (hp : Frm.Ad.Eng.All.Points pt) (hf : f ≤ g) {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs)
  {μ : Skel.Dist X} (ψ : X → Y) (x0 : X) :
  Comp.Realizes 0
    (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch X O pt g f m) (Frm.Ad.Eng.All.linBox K g f m) (Frm.Ad.Eng.uniform xs pt g m)
      (Frm.Ad.Mut.told Pt ψ μ) fun x x_1 => x)
    (Frm.Ad.Eng.sim (Frm.Ad.Eng.All.sch X O pt g f m) (Frm.Ad.Eng.byChoice x0) (Frm.Ad.Eng.uniform xs pt g m) Unit Y)
    (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K g f m) (Frm.Ad.Mut.told Pt ψ μ))
-/
#guard_msgs in #check Frm.Ad.Eng.All.wall_met
/-- info: 'Frm.Ad.Eng.All.wall_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.wall_met

-- Over Z_7 with three parties and one corruption, on a record of key and nonce with the public value xP: the simulator that
-- solves by choice has error 0, and the algorithm built from it recovers k from kP with probability 1.
/--
info: Frm.Ad.Eng.All.nonce_met {O : Type} [Frm.Mod (Arith.Zp 7) O] {P : O} (hP : P ≠ 0) :
  Frm.Ad.Eng.All.NonceMet (Arith.Zp 7) (fun i => Fin.ofNat 7 (↑i + 1)) (List.finRange 7) P
-/
#guard_msgs in #check Frm.Ad.Eng.All.nonce_met
/-- info: 'Frm.Ad.Eng.All.nonce_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.nonce_met

/-! ## Adaptive corruption: sums under pads (Section 7) -/

-- Let the source not stop and keep record values fixed at the start, and let the Shamir degree conditions hold. Then, under
-- adaptive corruption with budget f, the protocol for any program in parallel with H does not stop on any query except a
-- corruption beyond f parties. This holds over both MPC layers with pads, with MACs and without.
/--
info: Frm.Ad.Pad.shares_runs {K Pt Pb In Sl X O HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O]
  [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  {S : Frm.Src Pt Pb X A C} {val : S.σ → Nat → X} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop)
  {uY : List HY} (hY : uY ≠ []) (h : Frm.Ad.Pad.Degree K pt B m g) (hS : Frm.Ad.Fixed S val) (a : Frm.Ad.Whole S)
  (f d : Nat) :
  Frm.Ad.Runs (fun x => x.length ≤ f) (Frm.Ad.W.schemeA Γ ok uY (Frm.Ad.Pad.shares (Frm.Lab Sl In) h hS f d)) ∧
    Frm.Ad.Runs (fun x => x.length ≤ f) (Frm.Ad.W.schemeA Γ ok uY (Frm.Ad.Pad.plainSums (Frm.Lab Sl In) h hS f))
-/
#guard_msgs in #check Frm.Ad.Pad.shares_runs
/-- info: 'Frm.Ad.Pad.shares_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.shares_runs

-- With dealt tags, take a state where uncorrupted j ∈ W and all uncorrupted members have asked, at least one member is
-- uncorrupted, and fewer than d delivery tests are used. If |W| more tag hand-ins fit under e, relaying all tags and the summed
-- shares gives j the true value with probability 1.
/--
info: Frm.Ad.Pad.tagged_value {K Pt Pb L X O A C T : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] [Arith.FinT T] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  {S : Frm.Src Pt Pb X A C} {val : S.σ → Nat → X} (h : Frm.Ad.Pad.Degree K pt B m g) [Nonempty T]
  (hS : Frm.Ad.Fixed S val) (f d e : Nat) {c : List Pt} {l : Frm.Ad.Pad.Rq L B} {j : Pt}
  (co : (Fin m → Option Pt → Fin g → X) × Skel.Table (Frm.Ad.Pad.Rq L B) (Frm.Ad.Pad.Pads Pt (Option Pt → O)))
  (α : Pt → K) (t : Frm.Ad.Pad.TT Pt (Frm.Ad.Pad.Rq L B) T) {s : Frm.Ad.Pad.MS L O S m}
  (can : Frm.Ad.Pad.Can B d s.n c (Frm.Mac.Vs.names s.b) j l.val) (hj : j ∈ l.val.W)
  (he : t.fst.snd + l.val.W.length ≤ e) :
  ((Skel.Prog.run (Frm.Ad.Pad.tagged L T h hS f d e).sys.step (Frm.Ad.Pad.deliverT h c l j) (c, co, t, α, s)).Pr
      fun r => decide (r.fst = some (l.val.fn (val s.s)))) =
    1
-/
#guard_msgs in #check Frm.Ad.Pad.tagged_value
/-- info: 'Frm.Ad.Pad.tagged_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.tagged_value

-- In the MAC layer with no strict parties, for a corrupt party j in any state, the key query returns, with the state unchanged,
-- j's MAC key α_j and the values β = M_{·,j} − α_j·ξ, and the query for accepted values returns the accepted values addressed
-- to j.
/--
info: Frm.Ad.Pad.fall_shows {K Pt Pb L X O A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m : Nat} {B : Frm.BoxPar Pt X O} {S : Frm.Src Pt Pb X A C}
  {val : S.σ → Nat → X} (d : Nat) (α : Pt → K) {c : List Pt} {j : Pt} (hj : j ∈ c) (s : Frm.Ad.Pad.MS L O S m) :
  Frm.Ad.Pad.adv B S val m d [] α c s (Frm.Ad.Pad.MA.key j) =
      Skel.Dist.pure (Frm.Ad.Pad.MC.key (some (α j, fun a => s.M a j + Frm.Mod.smul (-α j) (val s.s ↑a))), s) ∧
    Frm.Ad.Pad.adv B S val m d [] α c s (Frm.Ad.Pad.MA.got j) =
      Skel.Dist.pure (Frm.Ad.Pad.MC.got (List.filter (fun x => decide (x.fst = j)) s.acc), s)
-/
#guard_msgs in #check Frm.Ad.Pad.fall_shows
/-- info: 'Frm.Ad.Pad.fall_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.fall_shows

-- In the MPC layer for sums over pads (Shamir degree g, at most f ≤ g adaptive corruptions, uniform MAC keys, at most d
-- deliveries, source giving φ of record 0), i and j open request l on W = {i, j} and only i opens a distinct request l′. If
-- their summed l messages are delivered as i's opening of l′, i obtains l′ with probability at most d/|K|.
/--
info: Frm.Ad.Pad.replay_tagged {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f d : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {φ : X → O}
  {μ : Skel.Dist X} (h : Frm.Ad.Pad.Degree K pt B m g) {l l' : Frm.Ad.Pad.Rq L B} {i j : Pt}
  (t : Frm.Ad.Pad.Two l φ i j) (t' : Frm.Ad.Pad.Two l' φ i j) (ne : l.val ≠ l'.val) (hf : f ≤ g) :
  Frm.Ev.pr (Frm.Ad.Pad.shares L h ⋯ f d) (Frm.Ad.Pad.replay l l' i j) ≤ ↑d * (↑(Arith.card K))⁻¹
-/
#guard_msgs in #check Frm.Ad.Pad.replay_tagged
/-- info: 'Frm.Ad.Pad.replay_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.replay_tagged

-- Under adaptive corruption of at most f parties, consider the padded Shamir MPC layer over a host that accepts a delivered sum
-- on its MAC alone, without checking that every honest member of W asked; deliveries stay capped at d > 0. For two requests on
-- W = {i, j} differing only in label and opening φ, no simulator realizes verified sums with error δ < 1.
/--
info: Frm.Ad.Pad.tags_needed {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f d : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {φ : X → O}
  {μ : Skel.Dist X} (h : Frm.Ad.Pad.Degree K pt B m g) {l l' : Frm.Ad.Pad.Rq L B} {i j : Pt}
  (t : Frm.Ad.Pad.Two l φ i j) (t' : Frm.Ad.Pad.Two l' φ i j) (ne : l.val ≠ l'.val) (hd : 0 < d) (mμ : μ.mass = 1)
  {δ : Rat}
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Frm.Ad.Pad.MA Pt L X O Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Option Pt → X) (Option Pt → O) ⊕
          Frm.Ad.Pad.MC m K Pt L X O Empty) ⊕
        List Pt)
      ((Frm.Ad.VN Pt L X O ⊕ Empty) ⊕ Unit) ((Frm.Ad.VD Pt L X O ⊕ Empty) ⊕ List Pt)) :
  Comp.Realizes δ
      (Frm.Ad.Pad.engine (Frm.Ad.Pad.shamir L (Option Pt) h) (fun x => x.length ≤ f)
        (Unif.unifT (Fin m → Option Pt → Fin g → X)) (Arith.univ (Frm.Ad.Pad.Pads Pt (Option Pt → O)))
        (Frm.Ad.Pad.untagged B m d ⋯ (Frm.Ad.Pad.keys K Pt) (Unif.unifT (Fin m → Pt → X))))
      σ (Frm.Ad.vboxA (fun x => x.length ≤ f) B (Frm.Ad.Eng.keyed Pt φ μ)) →
    1 ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.tags_needed
/-- info: 'Frm.Ad.Pad.tags_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.tags_needed

-- This is a witness, not a security bound: for a field K, a K-linear map φ and distinct parties i ≠ j, the parameters with an
-- empty corrupt set, allowed sets of more than one distinct party and records numbered below m+1 have a request among {i, j}
-- that opens φ of record 0.
/--
info: Frm.Ad.Pad.two_wide {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {φ : X → O} {i j : Pt}
  (m : Nat) (lab : L) (hφ : ∀ (a b : X) (r : K), φ (a + Frm.Mod.smul r b) = φ a + Frm.Mod.smul r (φ b)) (ne : i ≠ j) :
  ∃ l, Frm.Ad.Pad.Two l φ i j
-/
#guard_msgs in #check Frm.Ad.Pad.two_wide
/-- info: 'Frm.Ad.Pad.two_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.two_wide

-- Under adaptive corruption, let the secret x be drawn from μ, let no value of φ_l(x) have probability above ε, and let μ and
-- the seed distribution have total probability 1. If a set c may be wholly corrupted and c's shares determine φ_l(x) for every
-- seed, then any simulator for the MPC layer for sums under pads against F_sum has error δ ≥ 1 − ε.
/--
info: Frm.Ad.Mut.unqualified_needed {Pt L N X O : Type} [Lean.Grind.IntModule N] [Lean.Grind.IntModule X]
  [Lean.Grind.IntModule O] {P : Frm.Ad.Sum.Par Pt L N X O} {μ : Skel.Dist X} {fit : List Pt → Prop} {D : Skel.Dist N}
  {ps : List (Frm.Ad.Pad.Pads Pt O)} {σ : Frm.Ad.Mut.SP' Pt L X O} {δ ε : Rat} (mD : D.mass = 1) (mμ : μ.mass = 1)
  {l : L} (hε : Frm.Ad.Mut.Spread μ (P.φ l) ε) {c : List Pt} (hf : ∀ (p : List Pt), p ⊆ c → p.length ≤ c.length → fit p)
  (rec : (Pt → X) → O)
  (hr : ∀ (ω : N) (x : X) (e : Pt → X), (∀ (j : Pt), j ∈ c → e j = P.sh ω j + P.base j x) → rec e = P.φ l x)
  (h :
    Comp.Realizes δ (Frm.Ad.Pad.engine P fit D ps (Frm.Ad.Mut.held P μ)) σ
      (Frm.Ad.Pad.sums P fit (Frm.Ad.Mut.held P μ))) :
  1 - ε ≤ δ
-/
#guard_msgs in #check Frm.Ad.Mut.unqualified_needed
/-- info: 'Frm.Ad.Mut.unqualified_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.unqualified_needed

-- For a list xs without repeated entries and a map φ injective on all values, the uniform distribution on xs satisfies Spread
-- with bound 1/|xs|: no value φ(x) has probability above one over the length of xs, and for the empty list the bound is 0.
/--
info: Frm.Ad.Mut.spread_unif {X Y : Type} {xs : List X} (hn : xs.Nodup) {φ : X → Y} (inj : ∀ (a b : X), φ a = φ b → a = b) :
  Frm.Ad.Mut.Spread (Skel.Dist.unif xs) φ (↑xs.length)⁻¹
-/
#guard_msgs in #check Frm.Ad.Mut.spread_unif
/-- info: 'Frm.Ad.Mut.spread_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.spread_unif

-- If the MAC keys of the MPC layer with pads over Shamir shares are a fixed α rather than uniform, every simulator for the
-- resource for verified sums under adaptive corruption of up to f ≥ 1 parties has error at least 1. This assumes a two-party
-- request opening φ(x) of the key, d ≥ 1 deliveries, a key distribution μ of total probability 1, and O ≠ {0}.
/--
info: Frm.Ad.Pad.key_needed {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {φ : X → O}
  {μ : Skel.Dist X} {l : Frm.Ad.Pad.Rq L B} {i j : Pt} {f d : Nat} (h : Frm.Ad.Pad.Degree K pt B m g)
  (t : Frm.Ad.Pad.Two l φ i j) (hf : 0 < f) (hd : 0 < d) (mμ : μ.mass = 1) (α : Pt → K) {e : O} (he : e ≠ 0) {δ : Rat}
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Frm.Ad.Pad.MA Pt L X O Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Option Pt → X) (Option Pt → O) ⊕
          Frm.Ad.Pad.MC m K Pt L X O Empty) ⊕
        List Pt)
      ((Frm.Ad.VN Pt L X O ⊕ Empty) ⊕ Unit) ((Frm.Ad.VD Pt L X O ⊕ Empty) ⊕ List Pt))
  (hσ :
    Comp.Realizes δ (Frm.Ad.Pad.shares L h ⋯ f d (Skel.Dist.pure α)) σ
      (Frm.Ad.vboxA (fun x => x.length ≤ f) B (Frm.Ad.Eng.keyed Pt φ μ))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.key_needed
/-- info: 'Frm.Ad.Pad.key_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.key_needed

-- If the corruption bound, at most g, is raised to g + 1 and g + 1 distinct parties are available, then for the resource for
-- sums under pads with Shamir sharing of degree g over a plainly held secret (distribution of total probability 1, no MACs),
-- every simulator for the ideal resource for sums has error δ ≥ 1 − ε. Here ε bounds each value's probability under the opened
-- map.
/--
info: Frm.Ad.Pad.degree_needed {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {m g : Nat}
  {B : Frm.BoxPar Pt X O} {pt : Pt → K} (h : Frm.Ad.Pad.Degree K pt B m g) [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O]
  {μ : Skel.Dist (Fin m → Unit → X)} {δ ε : Rat} {l : Frm.Ad.Pad.Rq L B} (mμ : μ.mass = 1)
  (hε : Frm.Ad.Mut.Spread μ (fun x => l.val.fn (Frm.Ad.Pad.ext K fun x_1 => x x_1 ())) ε) {c : List Pt} (hn : c.Nodup)
  (hc : c.length = g + 1)
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Unit → X) (Unit → O) ⊕ Empty) ⊕ List Pt)
      ((Frm.Ad.Sum.IA (Frm.Ad.Pad.Rq L B) ⊕ Empty) ⊕ Unit)
      ((Frm.Ad.Sum.IC Pt (Frm.Ad.Pad.Rq L B) (Unit → O) ⊕ Empty) ⊕ List Pt)) :
  Comp.Realizes δ
      (Frm.Ad.Pad.engine (Frm.Ad.Pad.shamir L Unit h) (fun x => x.length ≤ g + 1)
        (Unif.unifT (Fin m → Unit → Fin g → X)) (Arith.univ (Frm.Ad.Pad.Pads Pt (Unit → O)))
        (Frm.Ad.Mut.held (Frm.Ad.Pad.shamir L Unit h) μ))
      σ
      (Frm.Ad.Pad.sums (Frm.Ad.Pad.shamir L Unit h) (fun x => x.length ≤ g + 1)
        (Frm.Ad.Mut.held (Frm.Ad.Pad.shamir L Unit h) μ)) →
    1 - ε ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.degree_needed
/-- info: 'Frm.Ad.Pad.degree_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.degree_needed

-- Take the MPC layer for sums on Shamir shares of degree g with every pad zero, over a plain host holding a secret x ∼ μ, and a
-- set of at least g + 2 members. If each value of the opened map has probability at most ε under μ, then any simulator for the
-- resource for sums has error at least 1 − ε.
/--
info: Frm.Ad.Pad.pads_needed_shamir {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {m g : Nat}
  {B : Frm.BoxPar Pt X O} {pt : Pt → K} (h : Frm.Ad.Pad.Degree K pt B m g) [Arith.FinT X]
  {μ : Skel.Dist (Fin m → Unit → X)} {δ ε : Rat} {l : Frm.Ad.Pad.Rq L B} {f : Nat} (mμ : μ.mass = 1)
  (hε : Frm.Ad.Mut.Spread μ (fun x => l.val.fn (Frm.Ad.Pad.ext K fun x_1 => x x_1 ())) ε) (hW : g + 2 ≤ l.val.W.length)
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Unit → X) (Unit → O) ⊕ Empty) ⊕ List Pt)
      ((Frm.Ad.Sum.IA (Frm.Ad.Pad.Rq L B) ⊕ Empty) ⊕ Unit)
      ((Frm.Ad.Sum.IC Pt (Frm.Ad.Pad.Rq L B) (Unit → O) ⊕ Empty) ⊕ List Pt)) :
  Comp.Realizes δ
      (Frm.Ad.Pad.engine (Frm.Ad.Pad.shamir L Unit h) (fun x => x.length ≤ f) (Unif.unifT (Fin m → Unit → Fin g → X))
        [fun x x_1 => 0] (Frm.Ad.Mut.held (Frm.Ad.Pad.shamir L Unit h) μ))
      σ
      (Frm.Ad.Pad.sums (Frm.Ad.Pad.shamir L Unit h) (fun x => x.length ≤ f)
        (Frm.Ad.Mut.held (Frm.Ad.Pad.shamir L Unit h) μ)) →
    1 - ε ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.pads_needed_shamir
/-- info: 'Frm.Ad.Pad.pads_needed_shamir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.pads_needed_shamir

-- Take the MPC layer for sums on Shamir shares, with uniform pads, uniform MAC keys and a budget of d ≤ |K| delivery attempts,
-- opening φ of record 0 of a keyed source on a two-member set, with one or more corruptions allowed and O ≠ {0}. Then any
-- simulator for the resource for verified sums under adaptive corruption has error at least d/|K|.
/--
info: Frm.Ad.Pad.guess_error {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {φ : X → O}
  {μ : Skel.Dist X} {l : Frm.Ad.Pad.Rq L B} {i j : Pt} {e : O} {δ : Rat} (h : Frm.Ad.Pad.Degree K pt B m g)
  (t : Frm.Ad.Pad.Two l φ i j) (hf : 0 < f) (mμ : μ.mass = 1) (he : e ≠ 0) {d : Nat} (hd : d ≤ Arith.card K)
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Frm.Ad.Pad.MA Pt L X O Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Option Pt → X) (Option Pt → O) ⊕
          Frm.Ad.Pad.MC m K Pt L X O Empty) ⊕
        List Pt)
      ((Frm.Ad.VN Pt L X O ⊕ Empty) ⊕ Unit) ((Frm.Ad.VD Pt L X O ⊕ Empty) ⊕ List Pt))
  (hσ :
    Comp.Realizes δ (Frm.Ad.Pad.shares L h ⋯ f d) σ
      (Frm.Ad.vboxA (fun x => x.length ≤ f) B (Frm.Ad.Eng.keyed Pt φ μ))) :
  ↑d * (↑(Arith.card K))⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.guess_error
/-- info: 'Frm.Ad.Pad.guess_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.guess_error

-- Take the MPC layer for sums on Shamir shares, with uniform pads and MAC keys, and drop only the budget on delivery attempts.
-- It opens φ of record 0 of a keyed source on a two-member set, with one or more corruptions allowed and O ≠ {0}. Then any
-- simulator for the resource for verified sums under adaptive corruption has error 1.
/--
info: Frm.Ad.Pad.budget_needed {K Pt L X O : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {φ : X → O}
  {μ : Skel.Dist X} {l : Frm.Ad.Pad.Rq L B} {i j : Pt} {e : O} {δ : Rat} (h : Frm.Ad.Pad.Degree K pt B m g)
  (t : Frm.Ad.Pad.Two l φ i j) (hf : 0 < f) (mμ : μ.mass = 1) (he : e ≠ 0)
  (σ :
    Comp.Simu ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq L B) ⊕ Frm.Ad.Pad.MA Pt L X O Empty) ⊕ Unit)
      ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq L B) (Fin m → Option Pt → X) (Option Pt → O) ⊕
          Frm.Ad.Pad.MC m K Pt L X O Empty) ⊕
        List Pt)
      ((Frm.Ad.VN Pt L X O ⊕ Empty) ⊕ Unit) ((Frm.Ad.VD Pt L X O ⊕ Empty) ⊕ List Pt))
  (hσ :
    Comp.Realizes δ (Frm.Ad.Pad.uncapped L h ⋯ f) σ
      (Frm.Ad.vboxA (fun x => x.length ≤ f) B (Frm.Ad.Eng.keyed Pt φ μ))) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Ad.Pad.budget_needed
/-- info: 'Frm.Ad.Pad.budget_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.budget_needed

/-! ## Adaptive corruption: consequences for schemes (Section 7) -/

-- In two-round Schnorr on degree-1 Shamir shares with pads and MACs, allowing one corruption and d+1 deliveries, a scripted
-- adversary runs one session of the allowed pair i ≠ j and corrupts j after round one. Combining i's second message with j's
-- share and pad yields a signature that verifies with probability 1 when key generation never fails.
/--
info: Frm.Ad.Pad.schnorr_session {K Pt X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT Y] {pt : Pt → K} (S : Frm.Sig.Sigma K X Y In HX HY)
  (nz : ∀ (i : Pt), pt i ≠ 0) (inj : ∀ (i j : Pt), pt i = pt j → i = j) {i j : Pt} (ne : i ≠ j) (a : In)
  {ok : List Pt → Prop} (hok : ok [i, j]) (n d : Nat) {uY : List HY} (hY : uY ≠ []) (hg : S.gen.mass = 1)
  (hX : S.uX ≠ []) :
  have h := ⋯;
  Frm.Ev.pr (Frm.Ad.W.schemeA (Frm.Sig.late S) ok uY (Frm.Ad.Pad.shares (Frm.Lab Nat In) h ⋯ 1 (d + 1)))
      (Frm.Ad.Pad.session (Frm.Ad.Pad.shamir (Frm.Lab Nat In) (Option Pt) h) a ⋯) =
    1
-/
#guard_msgs in #check Frm.Ad.Pad.schnorr_session
/-- info: 'Frm.Ad.Pad.schnorr_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.schnorr_session

-- Take any program, corrupt set and allowed sets with a random oracle over a nonempty answer list, on the MPC layer with
-- degree-d Shamir shares from the ordinary dealer (uniform coefficients over a nonempty list) and a source that does not stop.
-- While at most d parties are corrupt, no query stops: honest and adversary calls return with probability 1, and each
-- corruption adds only its party. Correctness is not claimed.
/--
info: Frm.Ad.Eng.onShares_runs {Pt Pb In Sl X O HX HY A C : Type} {R : Frm.Src Pt Pb X A C} {K : Type} [Lean.Grind.Field K]
  [DecidableEq K] [Frm.Mod K X] [Frm.Mod K O] (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop)
  (pt inv : Pt → K) {xs : List X} (hx : xs ≠ []) (d m : Nat) (V : O → Prop) (x0 : X) {uY : List HY} (hY : uY ≠ [])
  (h : Frm.Ad.Whole R) (val : R.σ → Nat → X) :
  Frm.Ad.Runs (fun x => x.length ≤ d) (Frm.Ad.Eng.onShares Γ ok pt inv xs d m V x0 uY R val)
-/
#guard_msgs in #check Frm.Ad.Eng.onShares_runs
/-- info: 'Frm.Ad.Eng.onShares_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.onShares_runs

-- Seeded Schnorr runs among three parties on degree-1 Shamir shares over a field, through the layer with the relay simulator,
-- assuming distinct invertible points, finite X, {0,1,2} allowed, a total key draw and a nonempty nonce list. All approve and
-- begin, the echo reaches 0 and 1, party 2 is corrupted, and both openings reach 0 and 1; the opened (R, z) verifies with
-- probability 1.
/--
info: Frm.Ad.Eng.seeded_session {X Y In HX HY : Type} (m : In) {K : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {pt inv : Fin 3 → K} {xs bs : List X} (h : Frm.Ad.Eng.Setup K pt inv xs bs)
  {ok : List (Fin 3) → Prop} (hok : ok [0, 1, 2]) {uY : List HY} (hY : uY ≠ []) (hg : S.gen.mass = 1) (hX : S.uX ≠ []) :
  1 ≤
    Frm.Ev.pr
      (Frm.Ad.schemeA (Frm.Sig.seeded S) ok uY
        ((Frm.Ad.Eng.relay (Frm.Ad.Eng.shamir X (Y × X) pt inv 1 3) (Frm.Lab Nat In) (Frm.Sig.SA (Fin 3)) (Option Y)).on
          (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamir X (Y × X) pt inv 1 3) (Frm.Ad.Eng.fieldBox K 1 3 (fun x => x.fst = 0) 0)
            (Frm.Ad.Eng.uniform xs pt 1 3) (Frm.Sig.src S Frm.Sig.even 2) Frm.Ad.sigVal)))
      (Frm.Ad.Eng.seededRun S m)
-/
#guard_msgs in #check Frm.Ad.Eng.seeded_session
/-- info: 'Frm.Ad.Eng.seeded_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.seeded_session

-- For every d and m, the maps of the seeded Schnorr program pass the admission test of the degree-d field resource for m
-- records. This covers the constant echo and, on any slot a with records 0, 2a+1, 2a+2 below m, the maps opening the second
-- nonce and z = k₀ + k₁ + c·x; each is K-linear, reads only the slot's records and has first component 0.
/--
info: Frm.Ad.Eng.seeded_admitted {K Pt X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (d m : Nat) : Frm.Ad.Eng.Admits K (Frm.Sig.seeded S) d m (fun x => x.fst = 0) 0
-/
#guard_msgs in #check Frm.Ad.Eng.seeded_admitted
/-- info: 'Frm.Ad.Eng.seeded_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.seeded_admitted

-- For an oil-and-vinegar scheme satisfying Ok and any column map, the lifted MAYO/UOV signing program over an extension field F
-- with a K-basis passes the F-linear field resource's admission test. Its zero first output is F-linear, and each map it opens,
-- reading records 0 and a+1 below m, is F-linear and reads only those records.
/--
info: Frm.Ad.Eng.oil_ext_admitted {K F I Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.Field K] [Lean.Grind.Field F]
  [Arith.FinT I] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa]
  [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J} (B : Frm.Ad.Ext.Basis K F I) (hS : S.Ok) (col : Key → V → J → U)
  (d m : Nat) :
  have E := B.lift (Frm.Key.MX Sa (J → V) V Key) (Sa × V);
  Frm.Ad.Eng.Admits F (E.prg ((S.mayo col).prog K)) d m (fun x => True) (E.ι Zero.zero)
-/
#guard_msgs in #check Frm.Ad.Eng.oil_ext_admitted
/-- info: 'Frm.Ad.Eng.oil_ext_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.oil_ext_admitted

-- In the adaptive-corruption protocol for BLS over the pad-based resource for sums alone, with degree-g Shamir key shares and g
-- ≤ 1, a scripted session without corruption, where distinct parties i, j hold the key, approve a and begin, yields two
-- messages whose sum BLS-verifies with probability 1. It assumes e(x·c,P)=e(c,x·P), distinct nonzero points, {i,j} allowed and
-- key generation of total probability 1.
/--
info: Frm.Ad.Pad.bls_session {K Pt G Gt In HX Nm : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Arith.FinT K] [Arith.FinT Pt]
  [Arith.FinT G] {pt : Pt → K} (gen : Skel.Dist K) (P : G) (enc : G → In → HX) (e : G → G → Gt)
  (he : ∀ (x : K) (c : G), e (Frm.Mod.smul x c) P = e c (Frm.Mod.smul x P)) (nz : ∀ (i : Pt), pt i ≠ 0)
  (inj : ∀ (i j : Pt), pt i = pt j → i = j) {f g : Nat} (hg : g ≤ 1) (once : Bool) (mk : List Pt → G) {i j : Pt}
  (ne : i ≠ j) (nm : Nm) (a : In) {ok : List Pt → Prop} (hok : ok [i, j]) {uY : List G} (hY : uY ≠ [])
  (mg : gen.mass = 1) :
  have h := ⋯;
  Frm.Ev.pr
      (Frm.Ad.W.schemeA ((Frm.Ev.bls gen P enc).prg once 0) ok uY
        (Frm.Ad.Pad.plainSums (Frm.Lab (Nm × List Pt) In) h ⋯ f))
      (Frm.Ad.Pad.signB ⋯ nm a P enc e) =
    1
-/
#guard_msgs in #check Frm.Ad.Pad.bls_session
/-- info: 'Frm.Ad.Pad.bls_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.bls_session

-- For every finite field K and nonzero g in a K-module Y, with the nonzero elements of K as parties, Setup holds for values in
-- K and in K×K with standard spanning vectors, and Coords holds for the identity coordinate on K. The Schnorr instance x ↦ x·g,
-- uniform over K with its input encoded as a tuple, satisfies Fit with p = 1/|K|.
/--
info: Frm.Ad.Eng.setup_witness {K : Type} [Lean.Grind.Field K] [Arith.FinT K] {Y In HY : Type} [Frm.Mod K Y] {g : Y}
  (hg : g ≠ 0) (chal : HY → K) :
  Frm.Ad.Eng.Setup K (fun x => x.val) (fun x => x.val⁻¹) (Arith.univ K) [1] ∧
    Frm.Ad.Eng.Setup K (fun x => x.val) (fun x => x.val⁻¹) (Arith.univ (K × K)) [(1, 0), (0, 1)] ∧
      (Frm.Ad.Eng.Coords K [fun x => x] fun x => True) ∧
        (Frm.Sig.schnorr (Skel.Dist.unif (Arith.univ K)) (Arith.univ K) chal g fun y r m => (y, r, m)).Fit
          (↑(Arith.univ K).length)⁻¹
-/
#guard_msgs in #check Frm.Ad.Eng.setup_witness
/-- info: 'Frm.Ad.Eng.setup_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.setup_witness

-- The output of the solver meets the 24 openings of 12 Schnorr signatures with a seed over 𝔽₇. The kernel evaluates the solver.
/--
info: Frm.Ad.Eng.solveK_runs :
  ((Frm.Ad.Eng.seededEqs 12).all fun p =>
      decide (p.fst (Frm.Ad.Eng.solveK [1] [id] 25 (Frm.Ad.Eng.seededEqs 12)) = p.snd)) =
    true
-/
#guard_msgs in #check Frm.Ad.Eng.solveK_runs
/-- info: 'Frm.Ad.Eng.solveK_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.solveK_runs

-- Let X be a finite 𝔽₇-module spanned by a list and O an 𝔽₇-module with 𝔽₇-linear coordinates separating points. Over 𝔽₄₉ =
-- 𝔽₇[t]/(t²−3) there are ten distinct nonzero evaluation points, X⊗𝔽₄₉ has a duplicate-free enumeration and a spanning list,
-- and O⊗𝔽₄₉ has separating 𝔽₄₉-linear coordinates. Only these algebraic premises for ten parties are witnessed, not a security
-- bound.
/--
info: Frm.Ad.Ext.ext_premises {X O : Type} [Frm.Mod (Arith.Zp 7) X] [Frm.Mod (Arith.Zp 7) O] [Arith.FinT X] {bs : List X}
  (hb : ∀ (x : X), ∃ κ, x = Frm.Lss.msum (Arith.Zp 7) bs fun b => Frm.Mod.smul (κ b) b) {co : List (O → Arith.Zp 7)}
  (hc : Frm.Ad.Eng.Coords (Arith.Zp 7) co fun x => True) :
  have B := Frm.Ad.Ext.Quad.basis 0 3;
  (∃ pt inv xs bs, Frm.Ad.Eng.Setup (Frm.Ad.Ext.Quad 0 3) pt inv xs bs) ∧
    ∃ co, Frm.Ad.Eng.Coords (Frm.Ad.Ext.Quad 0 3) co fun x => True
-/
#guard_msgs in #check Frm.Ad.Ext.ext_premises
/-- info: 'Frm.Ad.Ext.ext_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Ext.ext_premises

-- The two-party Schnorr attack, which corrupts j after round 1, combines i's response with j's share and pad, then verifies,
-- uses exactly one delivery to an honest party. Counting deliveries alone, with hash queries, corruptions, reads of messages,
-- shares and pads, and key queries free, it fits budget 1 on every path but not budget 0; its success is not claimed.
/--
info: Frm.Ad.Pad.session_budget {K Pt N X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] {m : Nat}
  {S : Frm.Sig.Sigma K X Y In HX HY} {B : Frm.BoxPar Pt X (Y × X)} [Lean.Grind.IntModule N]
  [Lean.Grind.IntModule (Frm.Ad.Pad.Vals m Pt X)] [Lean.Grind.IntModule (Option Pt → Y × X)]
  (P : Frm.Ad.Sum.Par Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) B) N (Frm.Ad.Pad.Vals m Pt X) (Option Pt → Y × X)) {i j : Pt}
  (a : In) (h : Frm.Ad.Pad.Pair S B i j) :
  have c := Comp.advCost (Frm.SH Pt In HX ⊕ Pt) (Sum.elim (fun x => 0) (Sum.elim Frm.Ad.Pad.deliveries fun x => 0));
  Skel.Prog.Budget c (Frm.Ad.Pad.session P a h) 1 ∧ ¬Skel.Prog.Budget c (Frm.Ad.Pad.session P a h) 0
-/
#guard_msgs in #check Frm.Ad.Pad.session_budget
/-- info: 'Frm.Ad.Pad.session_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.session_budget

/-! ## The test (Section 8) -/

-- With N = 5 and T = 3, the test accepts three small examples. One-time late slots with tags, deg = f = 1 and m = 4 pass if and
-- only if e = 0. One-time depth-one finite sums with pads pass with deg = f = 2, e = 0, m = 3. Reusable late slots with MACs
-- over a vector space (lam > 0) pass with deg = f = 2, e = 5, 3 ≤ m ≤ 5.
/--
info: Frm.Arr.examples_valid (c : Frm.Arr.Cls) {m lam q : Nat} :
  (c.once = true →
      ∀ (e : Nat),
        { cls := c, form := Frm.Arr.Form.late, eng := Frm.Arr.Eng.tags, N := 5, T := 3, deg := 1, f := 1, e := e,
                m := 4 }.valid =
            true ↔
          e = 0) ∧
    (c.once = true →
        c.depthOne = true →
          c.finiteValues = true →
            { cls := c, form := Frm.Arr.Form.sum, eng := Frm.Arr.Eng.pads, N := 5, T := 3, deg := 2, f := 2, e := 0,
                  m := 3 }.valid =
              true) ∧
      (c.once = false →
        c.vectorSpace = true →
          0 < lam →
            3 ≤ m →
              m ≤ 5 →
                { cls := c, form := Frm.Arr.Form.late, eng := Frm.Arr.Eng.macs lam q, N := 5, T := 3, deg := 2, f := 2,
                      e := 5, m := m }.valid =
                  true)
-/
#guard_msgs in #check Frm.Arr.examples_valid
/-- info: 'Frm.Arr.examples_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.examples_valid

/-! ## Valid configurations realize the ideal execution (Section 8) -/

-- For any configuration in the echo, late or quorum form, valid or not, and a program whose next-map algorithm makes at most L
-- calls of H, the simulator uses at most L calls of H, one Bind and one Open per party activation. A forwarded H call costs one
-- call; network, source and adversary queries are free. Approval reads and loads are not counted.
/--
info: Frm.Arr.build_cost {K Pb In Sl X O HX HY A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (h1 : a.form ≠ Frm.Arr.Form.sum) (h2 : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a)
  (E : Frm.Arr.Env a K X O) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (uY : List HY)
  (S : Frm.Src (Fin a.N) Pb X A C) (D : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C')
  (τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C))
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad) (h b o : Nat) :
  (Frm.Arr.build a w E Γ uY S D τ G).σ.Cost (Frm.Arr.weigh a w E Γ uY S D τ G (h * L + (b + o)) h)
    (Frm.iCost h b o fun x => 0)
-/
#guard_msgs in #check Frm.Arr.build_cost
/-- info: 'Frm.Arr.build_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.build_cost

/-! ## Valid configurations run (Section 8) -/

-- In a valid configuration with total distributions E, a program fitting the class with linear maps, each conditional sum with
-- one mask position, and a source whose honest reads draw no coins and change nothing: the automaton answering permitted
-- session calls with the program's cleartext values, and stopping at a false claim, realizes, with error 0 and the network
-- script as simulator, the system on Sh (coefficients unset, MAC coins E.coins).
/--
info: Frm.Arr.complete_sh {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  (hv : a.valid = true) (hE : E.Total) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') (hS : Frm.Arr.Still S) :
  Frm.Arr.Full.Serves (Frm.Arr.onSh w E Γ uY S G) (Frm.Arr.sessions Γ (Frm.Arr.cor a w) (Frm.Arr.rule a w E Γ G) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.complete_sh
/-- info: 'Frm.Arr.complete_sh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.complete_sh

-- For a valid configuration with keys, coins and pad of total probability 1 and a source whose calls all have total probability
-- 1, the full system over Sh does not stop. This covers every honest call, every adversary call except naming a sharing, and at
-- most n deliveries, n within the cap on deliveries under MACs. Nothing is claimed about the answers.
/--
info: Frm.Arr.live_sh {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {a : Frm.Arr.Arr}
  {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY}
  {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  (hv : a.valid = true) (hE : E.Total) (hU : uY ≠ []) (hS : Frm.Answers S) {n : Nat}
  (hn : Frm.Arr.Within (Frm.Arr.cap a) n) : Frm.Arr.Full.Live (Frm.Arr.onSh w E Γ uY S G) n
-/
#guard_msgs in #check Frm.Arr.live_sh
/-- info: 'Frm.Arr.live_sh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.live_sh

-- Suppose the fair opening resource on source Z realizes a layer R through adapter net with error δ. Suppose the request is
-- admissible, reads only its records, and has an allowed quorum V ⊆ W within the cap. Suppose the adversary program U has total
-- mass 1 and fixes the honest reads. Then an honest i ∈ V gets, from R through net, a value passing t with probability ≥ 1−δ,
-- for any t the true value passes.
/--
info: Frm.Arr.serves_gives {Pt Pb L X O A C A' C' α : Type} {B : Frm.BoxPar Pt X O} {quo : List Pt → List Pt → Prop}
  {cap : Option Nat} {Z : Frm.Src Pt Pb X A C} {r : Frm.Req Pt L X O} {V : List Pt} {i : Pt} {U : Skel.Prog A C α}
  {rc : Z.σ → Nat → Pb × X} {δ : Rat} {R : Comp.Res (Frm.BH Pt L X O) (Frm.BB Pb O) A' C'}
  {net : Comp.Simu (Frm.Req Pt L X O × List Pt ⊕ A) (O ⊕ C) A' C'} (h : Frm.Arr.MayOpen B quo cap r V)
  (hi : i ∈ Frm.honest B.cor V)
  (hz :
    ∀ (x : α × Z.σ),
      (Z.init.bind (Skel.Prog.run Z.adv U)).Supp x → Frm.Arr.Hold Z.hon x.snd (Frm.honest B.cor V) r.G (rc x.snd))
  (hm : (Z.init.bind (Skel.Prog.run Z.adv U)).mass = 1) (k : Comp.Realizes δ ((Frm.Arr.fair B quo cap).on Z) net R)
  {t : α → O → Bool}
  (ht :
    ∀ (x : α × Z.σ), (Z.init.bind (Skel.Prog.run Z.adv U)).Supp x → t x.fst (r.fn fun g => (rc x.snd g).snd) = true) :
  1 ≤ ((Frm.Arr.obtain B.cor U r V i t).out (net.on R).sys).E Skel.ind + δ
-/
#guard_msgs in #check Frm.Arr.serves_gives
/-- info: 'Frm.Arr.serves_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.serves_gives

-- Take a valid configuration, any allowed corrupt set, finite X, a fitting program, and W, V, H as Sets requires. The session
-- reads only the key k ← Gen and names holders H. Assume a MAC cap ≥ |honest V|·(d+1), and for conditional release masks that
-- fit and one claim per mask. If the key reaches honest V, they approve, and the network delivers, the uniformly dealt system
-- outputs each list on which the claims are true at least as often as the program's trace on k, at most d ≥ 1 values, gives it.
/--
info: Frm.Arr.trace_key {K Pb In Sl X O HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {a : Frm.Arr.Arr}
  {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY}
  {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (hU : uY ≠ []) (hW : Frm.Arr.Sets a H W V) (m : In)
  {d : Nat} (hd : 0 < d) (said : List O → O)
  (hc : Frm.Arr.Within (Frm.Arr.cap a) ((Frm.honest (Frm.Arr.cor a w) V).length * (d + 1))) (hE : E.Total)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') {u : List X}
  (hu : ∀ (x : X), x ∈ u) {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) {gen : Skel.Dist X} {pub : X → Pb}
  {D : X → Skel.Dist X} {mk : List (Fin a.N) → Pb} {n : Nat} (hk : gen.mass = 1) (hs : Γ.G s = [0])
  (hH : ∀ (k : X), gen.Supp k → Γ.W s [pub k] = some H)
  (hG :
    ∀ (k : X),
      gen.Supp k → Frm.Arr.Covered G Γ { a := s, p := [pub k], m := m, W := W, V := V, d := d, said := said }) :
  Frm.Arr.ObtainsIf
    (Frm.Arr.fullDealt a w E Γ uY (Frm.Std.stdSrc gen pub D mk n) (Frm.Dl.stdBorn gen pub D mk n) u G uM)
    (Frm.Arr.session w (Frm.Arr.handKey (Frm.honest (Frm.Arr.cor a w) V)) s W V m d said)
    (Frm.Arr.values Γ uY (Skel.Dist.map (fun k => ([pub k], fun x => k)) gen) s m d) (Frm.Arr.Kept G said)
-/
#guard_msgs in #check Frm.Arr.trace_key
/-- info: 'Frm.Arr.trace_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.trace_key

-- Completeness with presignatures. Take a valid configuration, any allowed corrupt set and finite X. The adversary hands out
-- the key, creates record g < n for set H with (pp, st) ← Pre(leaf g k), hands it to the honest parties, approves m and runs
-- the benign network. Over a nonempty output list uY, it obtains each list of values on which the claims are true at least as
-- often as the program's trace on (k, st) gives it.
/--
info: Frm.Arr.trace_pre {K Pb Pp In Sl X O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (hU : uY ≠ []) (hW : Frm.Arr.Sets a H W V) (m : In)
  {d : Nat} (hd : 0 < d) (said : List O → O)
  (hc : Frm.Arr.Within (Frm.Arr.cap a) ((Frm.honest (Frm.Arr.cor a w) V).length * (d + 1))) (hE : E.Total)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') {u : List X}
  (hu : ∀ (x : X), x ∈ u) {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {mk : List (Fin a.N) → Pp → Pb} {n g : Nat} (hk : F.gen.mass = 1)
  (hD : ∀ (k : X), F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
  (hH : ∀ (k : X) (z : Pp × X), F.gen.Supp k → (F.pre (F.leaf g k)).Supp z → Γ.W s [F.pub k, mk H z.fst] = some H)
  (hG :
    ∀ (k : X) (z : Pp × X),
      F.gen.Supp k →
        (F.pre (F.leaf g k)).Supp z →
          Frm.Arr.Covered G Γ { a := s, p := [F.pub k, mk H z.fst], m := m, W := W, V := V, d := d, said := said }) :
  Frm.Arr.ObtainsIf (Frm.Arr.fullDealt a w E Γ uY (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) u G uM)
    (Frm.Arr.session w (Frm.Arr.preparePre mk g H (Frm.honest (Frm.Arr.cor a w) V)) s W V m d said)
    (Frm.Arr.values Γ uY
      (F.gen.bind fun k => Skel.Dist.map (fun x => ([F.pub k, mk H x.fst], Frm.Std.two k x.snd)) (F.pre (F.leaf g k))) s
      m d)
    (Frm.Arr.Kept G said)
-/
#guard_msgs in #check Frm.Arr.trace_pre
/-- info: 'Frm.Arr.trace_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.trace_pre

-- Completeness with masks. Take a valid configuration, any allowed corrupt set and finite X, over the standard source whose key
-- and record values are embedded using a mask μ drawn once. The benign network delivers every message and corrupt parties
-- follow the protocol. Over a nonempty output list uY, it obtains each list of values on which the claims are true at least as
-- often as the program's trace on the embedded key and record gives it.
/--
info: Frm.Arr.trace_masked {K Pb In Sl X X₀ U O HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  {gen : Skel.Dist X₀} {pub : X₀ → Pb} {D : X₀ → Skel.Dist X₀} {mk : List (Fin a.N) → Pb} {n g : Nat} {M : Skel.Dist U}
  {emb : U → Nat → X₀ → X} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (hU : uY ≠ [])
  (hW : Frm.Arr.Sets a H W V) (m : In) {d : Nat} (hd : 0 < d) (said : List O → O)
  (hc : Frm.Arr.Within (Frm.Arr.cap a) ((Frm.honest (Frm.Arr.cor a w) V).length * (d + 1))) (hE : E.Total)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') {u : List X}
  (hu : ∀ (x : X), x ∈ u) {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) (hk : gen.mass = 1)
  (hD : ∀ (k : X₀), gen.Supp k → (D k).mass = 1) (hm : M.mass = 1) (hg : g < n) (hs : Γ.G s = [0, g + 1])
  (hH : ∀ (k : X₀), gen.Supp k → Γ.W s [pub k, mk H] = some H)
  (hG :
    ∀ (k : X₀),
      gen.Supp k → Frm.Arr.Covered G Γ { a := s, p := [pub k, mk H], m := m, W := W, V := V, d := d, said := said }) :
  Frm.Arr.ObtainsIf
    (Frm.Arr.fullDealt a w E Γ uY (Frm.Sum.withMask (Frm.Std.stdSrc gen pub D mk n) M emb)
      (Frm.Dl.maskBorn (Frm.Std.stdSrc gen pub D mk n) (Frm.Dl.stdBorn gen pub D mk n) M emb) u G uM)
    (Frm.Arr.session w (Frm.Arr.prepare mk g H (Frm.honest (Frm.Arr.cor a w) V)) s W V m d said)
    (Frm.Arr.values Γ uY
      (M.bind fun μ =>
        gen.bind fun k => Skel.Dist.map (fun x => ([pub k, mk H], fun j => emb μ j (Frm.Std.two k x j))) (D k))
      s m d)
    (Frm.Arr.Kept G said)
-/
#guard_msgs in #check Frm.Arr.trace_masked
/-- info: 'Frm.Arr.trace_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.trace_masked

-- Take a finite field K with |K| > N, a valid configuration, and a cap allowing 3N deliveries. Some setting has exactly f
-- corrupt parties in the session set such that, for all key and slot laws of total probability 1 and every input m, the dealt
-- system running x₁+mk₁ then x₂+yk₂ (omitted at depth 1) realizes the ideal execution with error 0, or the cap on deliveries
-- times the MAC error E.eps (with E.eps l = |K|^−l) under MACs, and one session returns exactly the correct values.
/--
info: Frm.Arr.witness {K P : Type} [Lean.Grind.Field K] {a : Frm.Arr.Arr} (hv : a.valid = true) {u : List K}
  (hu : Frm.Arr.Lists u) (hN : a.N < u.length) (hc : Frm.Arr.Within (Frm.Arr.cap a) (a.N * 3)) :
  ∃ w E G uX uM H W V,
    w.bad.Nodup ∧
      w.bad.length = a.f ∧
        w.bad ⊆ V ∧
          (∀ (l : Nat), E.eps l = (↑u.length)⁻¹ ^ l) ∧
            ∀ (gen : Skel.Dist (K × K)) (pub : K × K → P) (D : K × K → Skel.Dist (K × K)) (m : K),
              gen.mass = 1 →
                (∀ (k : K × K), gen.Supp k → (D k).mass = 1) →
                  let S := Frm.Std.stdSrc gen (fun k => Sum.inl (pub k)) D Sum.inr 1;
                  have p :=
                    Frm.Arr.fullDealt a w E (Frm.Arr.twoStep a P) [()] S
                      (Frm.Dl.stdBorn gen (fun k => Sum.inl (pub k)) D Sum.inr 1) uX G uM;
                  p.Ok (Frm.Arr.err a E 0) (Frm.ideal (Frm.Arr.twoStep a P) (Frm.Arr.target a w) (0, 0) [()] S) ∧
                    Frm.Arr.Obtains p
                      (Frm.Arr.session w (Frm.Arr.prepare Sum.inr 0 H (Frm.honest (Frm.Arr.cor a w) V)) 0 W V m 2
                        fun x => 0)
                      (Frm.Arr.values (Frm.Arr.twoStep a P) [()]
                        (gen.bind fun k =>
                          Skel.Dist.map (fun x => ([Sum.inl (pub k), Sum.inr H], Frm.Std.two k x)) (D k))
                        0 m 2)
-/
#guard_msgs in #check Frm.Arr.witness
/-- info: 'Frm.Arr.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.witness

-- For every configuration on the ordinary dealer, the network driver, which turns a session call into party activations and
-- deliveries, is syntactically independent of the source. It is identical for any two dealable sources when everything else is
-- fixed. It still queries the real dealer at run time, and no security bound is stated.
/--
info: Frm.Arr.net_blind {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) (Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY)
  (uY : List HY) (S S' : Frm.Src (Fin a.N) Pb X A C) (Z : Frm.Dl.Born S.init S.hon S.adv)
  (Z' : Frm.Dl.Born S'.init S'.hon S'.adv) (u : List X)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)) :
  (Frm.Arr.fullDealt a w E Γ uY S Z u G uM).net ≍ (Frm.Arr.fullDealt a w E Γ uY S' Z' u G uM).net
-/
#guard_msgs in #check Frm.Arr.net_blind
/-- info: 'Frm.Arr.net_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.net_blind

-- If key generation and D(k), for each generated key k, have total probability 1, the standard source does not stop: its
-- initial draw and every answer to any honest read or adversary call (public key, naming key holders, drawing a record, naming
-- record holders) have total probability 1. Refusals count as answers; nothing is claimed about honest parties receiving
-- values.
/--
info: Frm.Dl.std_total {Pt Pb X : Type} {gen : Skel.Dist X} {D : X → Skel.Dist X} (hg : gen.mass = 1)
  (hD : ∀ (k : X), gen.Supp k → (D k).mass = 1) (pub : X → Pb) (mk : List Pt → Pb) (n : Nat) :
  Frm.Answers (Frm.Std.stdSrc gen pub D mk n)
-/
#guard_msgs in #check Frm.Dl.std_total
/-- info: 'Frm.Dl.std_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.std_total

-- Let K be a finite field with more than N elements, and let a valid configuration with conditional release have depth above 1.
-- Some world with exactly f corrupt parties in a committee W, with setting and dealer coins, runs a three-step program: two
-- sums, then a conditional sum. For all key and slot laws of total probability 1 and every input, it realizes its ideal
-- execution with error 0, and W's session yields the honest values with total probability 1.
/--
info: Frm.Arr.witness_masked {K P : Type} [Lean.Grind.Field K] {a : Frm.Arr.Arr} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Frm.Arr.Lists u)
  (hN : a.N < u.length) :
  ∃ w E G uX uM W,
    w.bad.Nodup ∧
      w.bad.length = a.f ∧
        w.bad ⊆ W ∧
          (∀ (e : a.form = Frm.Arr.Form.gated), (G e).kind = Frm.Sum.twoSums) ∧
            ∀ (gen : Skel.Dist K) (pub : K → P) (D : K → Skel.Dist K) (m : K),
              gen.mass = 1 →
                (∀ (k : K), gen.Supp k → (D k).mass = 1) →
                  have M := Frm.Sum.each (Skel.Dist.unif u) 0 2;
                  let S :=
                    Frm.Sum.withMask (Frm.Std.stdSrc gen (fun k => Sum.inl (pub k)) D Sum.inr 1) M Frm.Sum.beside;
                  have p :=
                    Frm.Arr.fullDealt a w E (Frm.Arr.threeStep a P) [()] S
                      (Frm.Dl.maskBorn (Frm.Std.stdSrc gen (fun k => Sum.inl (pub k)) D Sum.inr 1)
                        (Frm.Dl.stdBorn gen (fun k => Sum.inl (pub k)) D Sum.inr 1) M Frm.Sum.beside)
                      uX G uM;
                  p.Ok 0 (Frm.ideal (Frm.Arr.threeStep a P) (Frm.Arr.target a w) (0, 0) [()] S) ∧
                    Frm.Arr.Obtains p
                      (Frm.Arr.session w (Frm.Arr.prepare Sum.inr 0 W (Frm.honest (Frm.Arr.cor a w) W)) 0 W W m 3
                        fun x => 0)
                      (Frm.Arr.values (Frm.Arr.threeStep a P) [()]
                        (M.bind fun μ =>
                          gen.bind fun k =>
                            Skel.Dist.map (fun x => ([Sum.inl (pub k), Sum.inr W], fun j => (Frm.Std.two k x j, μ j)))
                              (D k))
                        0 m 3)
-/
#guard_msgs in #check Frm.Arr.witness_masked
/-- info: 'Frm.Arr.witness_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.witness_masked

-- Let K be a finite field with more than N elements, and let a valid configuration with conditional release have depth above
-- 1. Some world with exactly f corrupt parties in a committee W, with setting and dealer coins, runs the program of
-- Sum.masked_witness on n slots with a row of three uniform masks beside each record. The program is masked and values and masks
-- have a finite list. For all key laws of total probability 1 it realizes with error 0 the holder of x who answers m with
-- m·x, and W's session on each slot yields the honest values with total probability 1.
/--
info: Frm.Arr.own_dealt {K P HX HY : Type} [Lean.Grind.Field K] {a : Frm.Arr.Arr} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Frm.Arr.Lists u)
  (hN : a.N < u.length) (n : Nat) :
  ∃ w E G uX uM W,
    w.bad.Nodup ∧
      w.bad.length = a.f ∧
        w.bad ⊆ W ∧
          have Γ := Frm.Sum.three (Fin a.N) P HX HY n;
          have M := Frm.Sum.masks (Skel.Dist.unif u) 0 (n + 1) 3;
          (∀ (e : a.form = Frm.Arr.Form.gated),
              (G e).kind = Frm.Sum.twoSums ∧
                Frm.Arr.Lists (uM e) ∧ Nonempty (Frm.Sum.Masked Γ (G e).kind M Frm.Sum.beside 0 (G e).mask)) ∧
            ∀ (gen : Skel.Dist K) (pub : K → P) (uY : List HY),
              gen.mass = 1 →
                uY ≠ [] →
                  have F := Frm.Sum.times gen pub (Fin a.N) HX HY;
                  let S :=
                    Frm.Sum.withMask (Frm.Std.stdSrc gen F.pub (fun x => Skel.Dist.unif u) Sum.inr n) M Frm.Sum.beside;
                  have p :=
                    Frm.Arr.fullDealt a w E Γ uY S
                      (Frm.Dl.maskBorn (Frm.Std.stdSrc gen F.pub (fun x => Skel.Dist.unif u) Sum.inr n)
                        (Frm.Dl.stdBorn gen F.pub (fun x => Skel.Dist.unif u) Sum.inr n) M Frm.Sum.beside)
                      uX G uM;
                  Comp.Realizes 0 p.R
                      (p.σ.comp
                        (Frm.Std.simStd Γ (Frm.Arr.target a w) Sum.inr some n fun x x_1 x_2 => Frm.Sum.threeSim u))
                      (F.res (Frm.Arr.target a w) true uY) ∧
                    ∀ (s : Nat) (m : K),
                      s < n →
                        Frm.Arr.Obtains p
                          (Frm.Arr.session w (Frm.Arr.prepare Sum.inr s W (Frm.honest (Frm.Arr.cor a w) W)) s W W m 3
                            fun x => 0)
                          (Frm.Arr.values Γ uY
                            (M.bind fun μ =>
                              gen.bind fun k =>
                                Skel.Dist.map
                                  (fun x => ([Sum.inl (pub k), Sum.inr W], fun j => (Frm.Std.two k x j, μ j)))
                                  (Skel.Dist.unif u))
                            s m 3)
-/
#guard_msgs in #check Frm.Arr.own_dealt
/-- info: 'Frm.Arr.own_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.own_dealt

-- Let K be a finite field with more than N elements, and let a valid configuration with conditional release have depth above 1.
-- Some world with exactly f corrupt parties in a committee W runs a four-step program: a sum, a masked sum, an accept bit
-- claimed to be 1, and a conditional sum. For all key and slot laws of total probability 1 and every input, it realizes its
-- ideal execution with error 0 and does not stop, and W's session yields the four honest values at least as often as the bit
-- of the slot is 1.
/--
info: Frm.Arr.witness_claimed {K P : Type} [Lean.Grind.Field K] {a : Frm.Arr.Arr} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Frm.Arr.Lists u)
  (hN : a.N < u.length) :
  ∃ w E G uX uM W,
    w.bad.Nodup ∧
      w.bad.length = a.f ∧
        w.bad ⊆ W ∧
          (∀ (e : a.form = Frm.Arr.Form.gated), (G e).kind = Frm.Arr.claimThird) ∧
            ∀ (gen : Skel.Dist (K × K)) (pub : K × K → P) (D : K × K → Skel.Dist (K × K)) (m : K),
              gen.mass = 1 →
                (∀ (k : K × K), gen.Supp k → (D k).mass = 1) →
                  have M := Frm.Sum.each (Skel.Dist.unif u) 0 2;
                  let S :=
                    Frm.Sum.withMask (Frm.Std.stdSrc gen (fun k => Sum.inl (pub k)) D Sum.inr 1) M Frm.Sum.beside;
                  have p :=
                    Frm.Arr.fullDealt a w E (Frm.Arr.fourStep a P) [()] S
                      (Frm.Dl.maskBorn (Frm.Std.stdSrc gen (fun k => Sum.inl (pub k)) D Sum.inr 1)
                        (Frm.Dl.stdBorn gen (fun k => Sum.inl (pub k)) D Sum.inr 1) M Frm.Sum.beside)
                      uX G uM;
                  p.Ok 0 (Frm.ideal (Frm.Arr.fourStep a P) (Frm.Arr.target a w) ((0, 0), 0) [()] S) ∧
                    (∀ (n : Nat), Comp.Live p.R Frm.any Frm.anyA Frm.any p.cost n) ∧
                      ∀ (F : List K → Rat),
                        Skel.Test F →
                          (M.E fun μ =>
                              gen.E fun k =>
                                (D k).E fun x =>
                                  if x.snd = 1 then F [x.fst + m * k.fst, μ 1 + (x.fst + m * k.fst) * k.fst, 1, μ 1]
                                  else 0) ≤
                            ((p.net.absorb
                                      (Frm.Arr.session w (Frm.Arr.prepare Sum.inr 0 W (Frm.honest (Frm.Arr.cor a w) W))
                                        0 W W m 4 fun x => 1)).out
                                  p.R.sys).E
                              F
-/
#guard_msgs in #check Frm.Arr.witness_claimed
/-- info: 'Frm.Arr.witness_claimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.witness_claimed

-- Let V be a delivering set that may open a request to the fair opening resource over a source Z, with i an honest member of V.
-- Suppose some adversary script on Z ends with probability 1 and leaves V's honest members reading fixed contents of the
-- request's records. Then, for any simulator, fair-over-Z realizes a resource never returning i's value only with error δ ≥ 1.
/--
info: Frm.Arr.idle_fails {Pt Pb L X O A C A' C' α : Type} {B : Frm.BoxPar Pt X O} {quo : List Pt → List Pt → Prop}
  {cap : Option Nat} {Z : Frm.Src Pt Pb X A C} {r : Frm.Req Pt L X O} {V : List Pt} {i : Pt} {U : Skel.Prog A C α}
  {rc : Z.σ → Nat → Pb × X} {δ : Rat} {R : Comp.Res (Frm.BH Pt L X O) (Frm.BB Pb O) A' C'}
  {net : Comp.Simu (Frm.Req Pt L X O × List Pt ⊕ A) (O ⊕ C) A' C'} (h : Frm.Arr.MayOpen B quo cap r V)
  (hi : i ∈ Frm.honest B.cor V)
  (hz :
    ∀ (x : α × Z.σ),
      (Z.init.bind (Skel.Prog.run Z.adv U)).Supp x → Frm.Arr.Hold Z.hon x.snd (Frm.honest B.cor V) r.G (rc x.snd))
  (hm : (Z.init.bind (Skel.Prog.run Z.adv U)).mass = 1) (k : Comp.Realizes δ ((Frm.Arr.fair B quo cap).on Z) net R)
  (idle : ∀ (s : R.σ) (y : Frm.BB Pb O × R.σ), (R.hon s (Frm.BH.get i r)).Supp y → Frm.Lss.isValue y.fst = false) :
  1 ≤ δ
-/
#guard_msgs in #check Frm.Arr.idle_fails
/-- info: 'Frm.Arr.idle_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.idle_fails

-- Let K be a finite field with more than N elements, and take a valid configuration whose MAC cap allows 3N openings. Use
-- sources with fixed key k∈K², constant public key and slot value (0,0). In some world and setting, the dealt system serves the
-- two-step session resource with error 0 for every k, yet no single network makes the idle system, without protocol and
-- ignoring approvals, serve it for all k.
/--
info: Frm.Arr.idle_unserved {K : Type} [Lean.Grind.Field K] {a : Frm.Arr.Arr} (hv : a.valid = true) {u : List K}
  (hu : Frm.Arr.Lists u) (hN : a.N < u.length) (hc : Frm.Arr.Within (Frm.Arr.cap a) (a.N * 3)) :
  let S := fun k => Frm.Std.stdSrc (Skel.Dist.pure k) (fun x => Sum.inl ()) (fun x => Skel.Dist.pure (0, 0)) Sum.inr 1;
  ∃ w E G uX uM,
    have I := fun k =>
      Frm.Arr.sessions (Frm.Arr.twoStep a Unit) (Frm.Arr.cor a w) (Frm.Arr.rule a w E (Frm.Arr.twoStep a Unit) G) (0, 0)
        [()] (S k);
    (∀ (k : K × K),
        Frm.Arr.Full.Serves
          (Frm.Arr.fullDealt a w E (Frm.Arr.twoStep a Unit) [()] (S k)
            (Frm.Dl.stdBorn (Skel.Dist.pure k) (fun x => Sum.inl ()) (fun x => Skel.Dist.pure (0, 0)) Sum.inr 1) uX G
            uM)
          (I k)) ∧
      ∀
        (net :
          Comp.Simu (Frm.Arr.Call (Fin a.N) (Unit ⊕ List (Fin a.N)) K Nat K ⊕ Frm.Std.SA (Fin a.N) ⊕ Unit)
            (List K ⊕ ((Unit ⊕ List (Fin a.N)) ⊕ Bool) ⊕ Unit) (Empty ⊕ Frm.Std.SA (Fin a.N) ⊕ Unit)
            (Empty ⊕ ((Unit ⊕ List (Fin a.N)) ⊕ Bool) ⊕ Unit)),
        ¬∀ (k : K × K), Comp.Realizes 0 (I k) net (Frm.Arr.idle K Unit [()] (S k))
-/
#guard_msgs in #check Frm.Arr.idle_unserved
/-- info: 'Frm.Arr.idle_unserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.idle_unserved

/-! ## Conditions (Section 8) -/

-- Fixed configurations (N ≤ 5) meet the side conditions and all other clauses of Secure but fail f ≤ deg, deg+f+1 ≤ T (or T′),
-- or n_h+f+e < 2T (or 2T′). Other mutants become valid by changing one value or class flag: MAC ones failing deg < T, the
-- vector-space flag or lam ≥ 1, and three invalid sum or conditional ones.
/--
info: Frm.Arr.Mut.one_condition (lam q : Nat) :
  (Frm.Arr.Mut.fewArr.Rest ∧ Frm.Arr.Mut.fewArr.Opens ∧ ¬Frm.Arr.Mut.fewArr.f ≤ Frm.Arr.Mut.fewArr.deg) ∧
    (Frm.Arr.Mut.lateFew.Rest ∧
        Frm.Arr.Mut.lateFew.Opens ∧
          Frm.Arr.Mut.lateFew.Count Frm.Arr.Mut.lateFew.T ∧ ¬Frm.Arr.Mut.lateFew.f ≤ Frm.Arr.Mut.lateFew.deg) ∧
      (Frm.Arr.Mut.quorumFew.Rest ∧
          Frm.Arr.Mut.quorumFew.deg + Frm.Arr.Mut.quorumFew.f + 1 ≤ 2 ∧
            Frm.Arr.Mut.quorumFew.Count 2 ∧ ¬Frm.Arr.Mut.quorumFew.f ≤ Frm.Arr.Mut.quorumFew.deg) ∧
        ((Frm.Arr.Mut.macFew (lam + 1) q).Rest ∧
            (Frm.Arr.Mut.macFew (lam + 1) q).Opens ∧
              ¬(Frm.Arr.Mut.macFew (lam + 1) q).f ≤ (Frm.Arr.Mut.macFew (lam + 1) q).deg) ∧
          (Frm.Arr.Mut.sumFew.Rest ∧
              (have __src := Frm.Arr.Mut.sumFew;
                  { cls := __src.cls, form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                    deg := __src.deg, f := 0, e := __src.e, m := __src.m, output := __src.output }).Secure ∧
                ¬Frm.Arr.Mut.sumFew.f ≤ Frm.Arr.Mut.sumFew.deg) ∧
            (Frm.Arr.Mut.gateFew.Rest ∧
                (have __src := Frm.Arr.Mut.gateFew;
                    { cls := __src.cls, form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                      deg := __src.deg, f := 0, e := __src.e, m := __src.m, output := __src.output }).Secure ∧
                  ¬Frm.Arr.Mut.gateFew.f ≤ Frm.Arr.Mut.gateFew.deg) ∧
              (Frm.Arr.Mut.tagsArr.Rest ∧
                  Frm.Arr.Mut.tagsArr.f ≤ Frm.Arr.Mut.tagsArr.deg ∧
                    ¬Frm.Arr.Mut.tagsArr.deg + Frm.Arr.Mut.tagsArr.f + 1 ≤ Frm.Arr.Mut.tagsArr.T) ∧
                (Frm.Arr.Mut.thinQ.Rest ∧
                    Frm.Arr.Mut.thinQ.f ≤ Frm.Arr.Mut.thinQ.deg ∧
                      Frm.Arr.Mut.thinQ.Count 2 ∧ ¬Frm.Arr.Mut.thinQ.deg + Frm.Arr.Mut.thinQ.f + 1 ≤ 2) ∧
                  (Frm.Arr.Mut.wide.Rest ∧
                      Frm.Arr.Mut.wide.f ≤ Frm.Arr.Mut.wide.deg ∧
                        Frm.Arr.Mut.wide.Opens ∧ ¬Frm.Arr.Mut.wide.Count Frm.Arr.Mut.wide.T) ∧
                    (Frm.Arr.Mut.reset.Rest ∧
                        Frm.Arr.Mut.reset.f ≤ Frm.Arr.Mut.reset.deg ∧
                          Frm.Arr.Mut.reset.Opens ∧
                            (have __src := Frm.Arr.Mut.reset;
                                  { cls := __src.cls, form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                                    deg := __src.deg, f := __src.f, e := 0, m := __src.m,
                                    output := __src.output }).Count
                                Frm.Arr.Mut.reset.T ∧
                              ¬Frm.Arr.Mut.reset.Count Frm.Arr.Mut.reset.T) ∧
                      (Frm.Arr.Mut.wideQ.Rest ∧
                          Frm.Arr.Mut.wideQ.f ≤ Frm.Arr.Mut.wideQ.deg ∧
                            Frm.Arr.Mut.wideQ.deg + Frm.Arr.Mut.wideQ.f + 1 ≤ 3 ∧ ¬Frm.Arr.Mut.wideQ.Count 3) ∧
                        ((Frm.Arr.Mut.macArr true (lam + 1) q 1).Rest ∧
                            ¬(Frm.Arr.Mut.macArr true (lam + 1) q 1).Secure ∧
                              (Frm.Arr.Mut.macArr true (lam + 1) q 2).valid = true) ∧
                          ((Frm.Arr.Mut.macArr false 1 q 2).Rest ∧
                              ¬(Frm.Arr.Mut.macArr false 1 q 2).Secure ∧ (Frm.Arr.Mut.macArr true 1 q 2).valid = true) ∧
                            ((Frm.Arr.Mut.macArr true 0 q 2).Secure ∧
                                ¬(Frm.Arr.Mut.macArr true 0 q 2).Rest ∧ (Frm.Arr.Mut.macArr true 1 q 2).valid = true) ∧
                              (Frm.Arr.Mut.sumOpen.valid = false ∧
                                  (have __src := Frm.Arr.Mut.sumOpen;
                                      {
                                        cls :=
                                          have __src := Frm.Arr.Mut.sumOpen.cls;
                                          { once := __src.once, depthOne := __src.depthOne, masked := __src.masked,
                                            vectorSpace := __src.vectorSpace, finiteValues := true,
                                            solvable := __src.solvable },
                                        form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                                        deg := __src.deg, f := __src.f, e := __src.e, m := __src.m,
                                        output := __src.output }).valid =
                                    true) ∧
                                (Frm.Arr.Mut.gateOpen.valid = false ∧
                                    (have __src := Frm.Arr.Mut.gateOpen;
                                        {
                                          cls :=
                                            have __src := Frm.Arr.Mut.gateOpen.cls;
                                            { once := __src.once, depthOne := __src.depthOne, masked := __src.masked,
                                              vectorSpace := __src.vectorSpace, finiteValues := true,
                                              solvable := __src.solvable },
                                          form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                                          deg := __src.deg, f := __src.f, e := __src.e, m := __src.m,
                                          output := __src.output }).valid =
                                      true) ∧
                                  Frm.Arr.Mut.gateBare.valid = false ∧
                                    (have __src := Frm.Arr.Mut.gateBare;
                                        {
                                          cls :=
                                            have __src := Frm.Arr.Mut.gateBare.cls;
                                            { once := __src.once, depthOne := __src.depthOne, masked := true,
                                              vectorSpace := __src.vectorSpace, finiteValues := __src.finiteValues,
                                              solvable := __src.solvable },
                                          form := __src.form, eng := __src.eng, N := __src.N, T := __src.T,
                                          deg := __src.deg, f := __src.f, e := __src.e, m := __src.m,
                                          output := __src.output }).valid =
                                      true
-/
#guard_msgs in #check Frm.Arr.Mut.one_condition
/-- info: 'Frm.Arr.Mut.one_condition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.one_condition

-- Take a finite field F, listed without repeats, with more elements than parties. Every configuration then has an environment
-- whose MAC keys, dealing coins and pad have total probability 1; if marked neither vector-space nor finite-valued, one whose
-- pad is the point mass at 0. For every pad and every schedule of step kinds, a conditional sum with that schedule exists.
/--
info: Frm.Arr.Mut.settings {F : Type} [Lean.Grind.Field F] {u : List F} (hu : Frm.Arr.Lists u) (a : Frm.Arr.Arr)
  (hN : a.N < u.length) :
  (∃ E, E.Total) ∧
    (a.cls.vectorSpace = false → a.cls.finiteValues = false → ∃ E, E.pad = Skel.Dist.pure 0) ∧
      ∀ (pad : Skel.Dist F) (kind : Nat → Frm.Sum.Kind), ∃ G, G.kind = kind
-/
#guard_msgs in #check Frm.Arr.Mut.settings
/-- info: 'Frm.Arr.Mut.settings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.settings

-- Suppose a configuration meets Secure, and for masked conditional forms the source is masked or no sum step follows the first.
-- Take any fitting program, corrupt set, environment and conditional sums. Every simulator's error in realizing the ideal
-- execution by the built protocol is at least some c, where c is at most 0, or at most the cap on deliveries times the MAC
-- error with MACs.
/--
info: Frm.Arr.Mut.secure_unbroken {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  {c : Rat} (hs : a.Secure)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S)
  (h : Frm.Arr.Mut.Breaks a w E Γ uY S G c) : c ≤ Frm.Arr.err a E 0
-/
#guard_msgs in #check Frm.Arr.Mut.secure_unbroken
/-- info: 'Frm.Arr.Mut.secure_unbroken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.secure_unbroken

-- Take a configuration with sums under pads that meets Secure but is not marked depth one, and any world, setting and allowed
-- set W. The one-time program on W opens 0, then a secret x uniform on a list u of distinct values. It fits, its depth-2
-- session is accepted, and every network over the system on Sh emulating the session machine errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.depth_needed {X K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {a : Frm.Arr.Arr} {w : Frm.Arr.World a}
  {E : Frm.Arr.Env a K X X} {u : List X} {W : List (Fin a.N)}
  {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K Unit Unit X X E.pad} (hs : a.Secure)
  (e : a.form = Frm.Arr.Form.sum) (hd : a.cls.depthOne = false) (hW : Frm.Arr.Big a W) (hn : u.Nodup) (hu : u ≠ []) :
  Frm.Arr.Mut.Refused w E W G u
-/
#guard_msgs in #check Frm.Arr.Mut.depth_needed
/-- info: 'Frm.Arr.Mut.depth_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.depth_needed

-- Conditional release meets Secure but is not depth one, and an allowed set W has at most 2·deg parties, one of them honest. No
-- step is a claimed step, steps are conditional from step 2, and record 1 carries masks for W. The one-time program opening 0,
-- then x uniform on distinct u, fits and is accepted; every network over the system on Sh errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.product_needed {X K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {a : Frm.Arr.Arr} {w : Frm.Arr.World a}
  {E : Frm.Arr.Env a K X X} {u : List X} {W : List (Fin a.N)}
  {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K Unit Unit X X E.pad} (hs : a.Secure)
  (e : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) (hW : Frm.Arr.Big a W) (hl : W.length ≤ 2 * a.deg)
  (h0 : Frm.honest (Frm.Arr.cor a w) W ≠ [])
  (hk : ∀ (n : Nat), (G e).kind n ≠ Frm.Sum.Kind.silent ∧ (2 ≤ n → (G e).kind n ≠ Frm.Sum.Kind.sum))
  (hG :
    Frm.Arr.Masks (G e) (Frm.Arr.Mut.prog true [1] W (Frm.Arr.Mut.late1 K) 0)
      { a := (), p := [()], m := (), W := W, V := W, d := 2, said := fun x => 0 })
  (hn : u.Nodup) (hu : u ≠ []) : Frm.Arr.Mut.Refused w E W G u
-/
#guard_msgs in #check Frm.Arr.Mut.product_needed
/-- info: 'Frm.Arr.Mut.product_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.product_needed

-- A counterexample dropping only f ≤ deg: Shamir openings with tags on Sh over any commutative ring, N = T = 2, deg = 0, party
-- 1 corrupt. A fitting reusable program on {0, 1} opens 0, then secret x if that value was nonzero. With x uniform on a
-- duplicate-free nonempty list u, and the key record opening only after the adversary names x, every simulator errs by at least
-- 1 − 1/|u|.
/--
info: Frm.Arr.Mut.few_breaks {K : Type} [Lean.Grind.CommRing K] (E : Frm.Arr.Env Frm.Arr.Mut.fewArr K K K) {u : List K}
  (hn : u.Nodup) (hu : u ≠ []) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.fewArr (Frm.Arr.Mut.secondBad Frm.Arr.Mut.fewArr ⋯ ⋯) E
    (Frm.Arr.Mut.prog false [1] [0, 1] Frm.Arr.Mut.leak 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.fewArr.N) (Skel.Dist.unif u) fun x x_1 => x) (fun e => absurd e ⋯)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.few_breaks
/-- info: 'Frm.Arr.Mut.few_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.few_breaks

-- A counterexample dropping only deg + f + 1 ≤ T: Shamir openings with tags on Sh over a ring with 1 ≠ 0, N = T = 2, deg = f =
-- 1, party 1 corrupt. A fitting reusable program on {0, 1} opens 0, then secret x if that value was nonzero. With x uniform on
-- a duplicate-free nonempty list u, and the key record opening only after the adversary names x, every simulator errs by at
-- least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.tags_breaks {K : Type} [Lean.Grind.CommRing K] (h1 : 1 ≠ 0) (E : Frm.Arr.Env Frm.Arr.Mut.tagsArr K K K)
  {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.tagsArr (Frm.Arr.Mut.secondBad Frm.Arr.Mut.tagsArr ⋯ ⋯) E
    (Frm.Arr.Mut.prog false [1] [0, 1] Frm.Arr.Mut.leak 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.tagsArr.N) (Skel.Dist.unif u) fun x x_1 => x) (fun e => absurd e ⋯)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.tags_breaks
/-- info: 'Frm.Arr.Mut.tags_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.tags_breaks

-- A counterexample dropping only deg + f + 1 ≤ T′: delivery by quorums of 2 with tags on Sh over a ring with 1 ≠ 0, N = T = 2,
-- deg = f = 1, party 1 corrupt. A fitting reusable program on {0, 1} opens 0, then secret x if that value was nonzero. With x
-- uniform on a duplicate-free nonempty list u, and the key record opening only after the adversary names x, every simulator
-- errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.thinQ_breaks {K : Type} [Lean.Grind.CommRing K] {u : List K} (hn : u.Nodup) (hu : u ≠ []) (h1 : 1 ≠ 0)
  (E : Frm.Arr.Env Frm.Arr.Mut.thinQ K K K) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.thinQ { bad := [1], res := [], few := ⋯, few' := ⋯ } E
    (Frm.Arr.Mut.prog false [1] [0, 1] Frm.Arr.Mut.leak 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.thinQ.N) (Skel.Dist.unif u) fun x x_1 => x) (fun a => nomatch a)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.thinQ_breaks
/-- info: 'Frm.Arr.Mut.thinQ_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.thinQ_breaks

-- A counterexample dropping only 2T − n_h > f + e: late delivery, Shamir openings with tags, N = n_h = 5, T = 3, g = 1, f = 1,
-- e = 0, party 4 corrupt, any ring K with Env. A fitting one-time program on {0,…,4} opens record 2 on input true and record 1
-- otherwise, both uniform on a duplicate-free nonempty u. Every simulator errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.wide_breaks {K : Type} [Lean.Grind.CommRing K] {u : List K} (hn : u.Nodup) (hu : u ≠ [])
  (E : Frm.Arr.Env Frm.Arr.Mut.wide K K K) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.wide { bad := [4], res := [], few := ⋯, few' := ⋯ } E
    (Frm.Arr.Mut.prog true [1, 2] [0, 1, 2, 3, 4] Frm.Arr.Mut.either 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.wide.N) (Frm.Arr.Mut.pairs u) Frm.Arr.Mut.both') (fun a => nomatch a)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.wide_breaks
/-- info: 'Frm.Arr.Mut.wide_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.wide_breaks

-- A counterexample where 2T − n_h > f + e fails only because e = 1: late delivery, tag openings, N = 5, T = 3, g = 1, n_h = 4,
-- party 3 corrupt, party 2 resettable, any ring K with Env. A fitting one-time program on {0,1,2,3} opens record 2 on input
-- true and record 1 otherwise, both uniform on a duplicate-free nonempty u. Every simulator errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.reset_breaks {K : Type} [Lean.Grind.CommRing K] {u : List K} (hn : u.Nodup) (hu : u ≠ [])
  (E : Frm.Arr.Env Frm.Arr.Mut.reset K K K) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.reset { bad := [3], res := [2], few := ⋯, few' := ⋯ } E
    (Frm.Arr.Mut.prog true [1, 2] [0, 1, 2, 3] Frm.Arr.Mut.either 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.reset.N) (Frm.Arr.Mut.pairs u) Frm.Arr.Mut.both') (fun a => nomatch a)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.reset_breaks
/-- info: 'Frm.Arr.Mut.reset_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.reset_breaks

-- A counterexample dropping only 2T′ − n_h > f: delivery by quorums of T′ = 3 with quorum tags, N = n_h = T = 5, g = 1, f = 1,
-- party 4 corrupt, no resets, any ring K with Env. A fitting one-time program on {0,…,4} opens record 2 on input true and
-- record 1 otherwise, both uniform on a duplicate-free nonempty u. Every simulator errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.wideQ_breaks {K : Type} [Lean.Grind.CommRing K] {u : List K} (hn : u.Nodup) (hu : u ≠ [])
  (E : Frm.Arr.Env Frm.Arr.Mut.wideQ K K K) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.wideQ { bad := [4], res := [], few := ⋯, few' := ⋯ } E
    (Frm.Arr.Mut.prog true [1, 2] [0, 1, 2, 3, 4] Frm.Arr.Mut.either 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.wideQ.N) (Frm.Arr.Mut.pairs u) Frm.Arr.Mut.both') (fun a => nomatch a)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.wideQ_breaks
/-- info: 'Frm.Arr.Mut.wideQ_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.wideQ_breaks

-- A counterexample with threshold T = 1 not above degree 1: MAC openings with any lam and q+1 deliveries, N = 2, party 1
-- corrupt. A reusable program on {0} opens t·1 (record 2), where t is one more than the value reconstructed from zero shares;
-- unless the result is t, it opens record 1, uniform over u. With coins and MAC keys of total probability 1 and 1 ≠ 0, the
-- program fits and every simulator errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.small_breaks {K : Type} [Lean.Grind.CommRing K] {lam q : Nat}
  (E : Frm.Arr.Env (Frm.Arr.Mut.macArr true lam (q + 1) 1) K K K) (hD : E.coins.mass = 1) (hK : (E.keys lam).mass = 1)
  {u : List K} (hn : u.Nodup) (hu : u ≠ []) (h1 : 1 ≠ 0) :
  Frm.Arr.Mut.Breaks (Frm.Arr.Mut.macArr true lam (q + 1) 1) (Frm.Arr.Mut.macWorld true lam (q + 1) 1) E
    (Frm.Arr.Mut.prog false [1, 2] [0] (Frm.Arr.Mut.leakAt (((Frm.Arr.Mut.macSh E).value 0 [0] fun x x_1 => 0) + 1)) 0)
    [] (Frm.Arr.Mut.vault (Fin (Frm.Arr.Mut.macArr true lam (q + 1) 1).N) (Skel.Dist.unif u) Frm.Arr.Mut.withUnit)
    (fun a => nomatch a) (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.small_breaks
/-- info: 'Frm.Arr.Mut.small_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.small_breaks

-- Over ℤ/9, which has zero divisors, take MAC openings with N = T = 2, g = 1, party 1 corrupt, λ = 1, uniform MAC keys, no
-- dealer randomness and q = 1. Keys are guessed with probability at most 1/9, and the claimed error is 1/9. A reusable program
-- fits; it opens 0·record 2, then, if that is nonzero, record 1, uniform on ℤ/9. Every simulator errs by at least 2/9.
/--
info: Frm.Arr.Mut.ring_breaks :
  Frm.Mac.Guess ((Frm.Arr.Mut.env9 1).keys 1) 1 (1 / 9) ∧
    Frm.Arr.err (Frm.Arr.Mut.macArr false 1 1 2) (Frm.Arr.Mut.env9 1) 0 = 1 / 9 ∧
      Frm.Arr.Mut.Breaks (Frm.Arr.Mut.macArr false 1 1 2) (Frm.Arr.Mut.macWorld false 1 1 2) (Frm.Arr.Mut.env9 1)
        (Frm.Arr.Mut.prog false [1, 2] [0, 1] (Frm.Arr.Mut.leakAt 0) 0) []
        (Frm.Arr.Mut.vault (Fin (Frm.Arr.Mut.macArr false 1 1 2).N) (Skel.Dist.unif (List.finRange 9))
          Frm.Arr.Mut.withUnit)
        (fun a => nomatch a) (2 / 9)
-/
#guard_msgs in #check Frm.Arr.Mut.ring_breaks
/-- info: 'Frm.Arr.Mut.ring_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.ring_breaks

-- A counterexample for conditional release without conditional sums, over a commutative ring with 1 ≠ 0: every step is a plain
-- sum, N = T = 3, g = 1, party 2 corrupt, with any configuration and any conditional data. A one-time program fits; it opens 0,
-- then, unless the reported value is 0, record 1, uniform over a nonempty list u without repeats. Every simulator errs by at
-- least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.gateBare_breaks {K : Type} [Lean.Grind.CommRing K] (h1 : 1 ≠ 0) (E : Frm.Arr.Env Frm.Arr.Mut.gateBare K K K)
  (G : Frm.Arr.Gate Frm.Arr.Mut.gateBare K Unit Unit K K E.pad) (hk : G.kind = fun x => Frm.Sum.Kind.sum) {u : List K}
  (hn : u.Nodup) (hu : u ≠ []) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.gateBare Frm.Arr.Mut.third E (Frm.Arr.Mut.prog true [1] [0, 1, 2] Frm.Arr.Mut.leak 0)
    [] (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.gateBare.N) (Skel.Dist.unif u) fun x x_1 => x) (fun x => G)
    (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.gateBare_breaks
/-- info: 'Frm.Arr.Mut.gateBare_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.gateBare_breaks

-- A counterexample with MAC length λ = 0: the MAC layer with echo, N = 2, party 1 corrupt, T = 2, g = 1, keys and coins of
-- total probability 1, and 1 ≠ 0. A fitting linear program on reusable slots opens 0, then a secret uniform on u only if that
-- value came out nonzero. Every simulator for the ideal execution errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.noMac_breaks {K : Type} [Lean.Grind.CommRing K] {q : Nat}
  (E : Frm.Arr.Env (Frm.Arr.Mut.macArr true 0 (q + 1) 2) K K K) (hD : E.coins.mass = 1) (hK : (E.keys 0).mass = 1)
  {u : List K} (hn : u.Nodup) (hu : u ≠ []) (h1 : 1 ≠ 0) :
  Frm.Arr.Mut.Breaks (Frm.Arr.Mut.macArr true 0 (q + 1) 2) (Frm.Arr.Mut.macWorld true 0 (q + 1) 2) E
    (Frm.Arr.Mut.prog false [1, 2] [0, 1] (Frm.Arr.Mut.leakAt 0) 0) []
    (Frm.Arr.Mut.vault (Fin (Frm.Arr.Mut.macArr true 0 (q + 1) 2).N) (Skel.Dist.unif u) Frm.Arr.Mut.withUnit)
    (fun a => nomatch a) (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.noMac_breaks
/-- info: 'Frm.Arr.Mut.noMac_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.noMac_breaks

-- A counterexample with a plain sum at every step instead of only the first: sums under pads, N = T = 2, party 1 corrupt, g =
-- 1, 1 ≠ 0. A fitting linear program of depth 2 on one-time slots opens 0, then a secret uniform on u if the reported value is
-- nonzero. Every simulator for the ideal execution errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.sumDeep_breaks {K : Type} [Lean.Grind.CommRing K] (h1 : 1 ≠ 0) (E : Frm.Arr.Env Frm.Arr.Mut.sumDeep K K K)
  {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
  have Γ := Frm.Arr.Mut.prog true [1] [0, 1] Frm.Arr.Mut.leak 0;
  have S := Frm.Arr.Mut.vault (Fin 2) (Skel.Dist.unif u) fun x x_1 => x;
  Frm.Arr.Fits Frm.Arr.Mut.sumDeep K (Frm.Lin K) Γ ∧
    ∀
      (σ :
        Comp.Simu
          (Fin 2 × Frm.Sum.Act Unit Unit K ⊕
            ((Frm.Lss.Dlv (Fin 2) (Fin Frm.Arr.Mut.sumDeep.N) (Frm.Lab Unit Unit) K K ⊕
                  Fin 2 × Frm.Sum.GReq (Fin 2) (Frm.Lab Unit Unit) K K) ⊕
                ((Frm.Lss.DN (Fin Frm.Arr.Mut.sumDeep.N) K ⊕ K) ⊕ Unit) ⊕
                  Frm.Sum.Naming (Fin 2) (Frm.Lab Unit Unit) K K) ⊕
              Empty)
          (Unit ⊕
            ((Bool ⊕ Option K) ⊕
                ((Option (Fin Frm.Arr.Mut.sumDeep.N → K) ⊕ Unit) ⊕
                    List (Fin 2 × Frm.Lss.Msg (Fin 2) (Fin Frm.Arr.Mut.sumDeep.N) (Frm.Lab Unit Unit) K K)) ⊕
                  Unit) ⊕
              Empty)
          (Frm.EA (Fin 2) Unit Unit ⊕ K ⊕ Empty) (Frm.EC (Fin 2) Unit Unit K ⊕ Unit ⊕ Empty))
      (δ : Rat),
      Comp.Realizes δ
          (Frm.Sum.schemeS Γ (fun x => Frm.Sum.Kind.sum) (Frm.Arr.pol Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other) []
            (Frm.Sum.padEngineAll (Frm.Arr.sh Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other E)
              (Frm.Sum.coOf (Frm.Arr.sh Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other E))
              (Frm.Arr.par Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other K fun x => False) (Frm.Arr.Plain Frm.Arr.Mut.sumDeep)
              E.pad
              ((Frm.Lss.deal (Frm.Arr.sh Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other E)
                    (Frm.Arr.cor Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other) 0).on
                S)))
          σ (Frm.ideal Γ (Frm.Arr.pol Frm.Arr.Mut.sumDeep Frm.Arr.Mut.other) 0 [] S) →
        1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Arr.Mut.sumDeep_breaks
/-- info: 'Frm.Arr.Mut.sumDeep_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.sumDeep_breaks

-- Over a ring with 1 ≠ 0, for at most 2g parties at invertible points, no function, even a nonlinear one, of the products of
-- the members' degree-g Shamir shares of two values gives the product of the values for all values and coins.
/--
info: Frm.Arr.Mut.products_few {K : Type} [Lean.Grind.CommRing K] {Pt : Type} {pt inv : Pt → K} {g : Nat}
  {bad : Nat → List Pt} (h1 : 1 ≠ 0) (hu : ∀ (i : Pt), inv i * pt i = 1) {W : List Pt} (hW : W.length ≤ 2 * g)
  (c : List K → K) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => g) pt inv bad;
  ¬∀ (x : K) (ρ : Nat → K) (y : K) (σ : Nat → K), c (List.map (fun i => S.row 0 x ρ i * S.row 0 y σ i) W) = x * y
-/
#guard_msgs in #check Frm.Arr.Mut.products_few
/-- info: 'Frm.Arr.Mut.products_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.products_few

-- Over a commutative ring with 1 ≠ 0 and invertible evaluation points, take Shamir sharings of degree g. For any at most g
-- parties, no function of their shares returns the secret x for every x and every choice of coefficients.
/--
info: Frm.Arr.Mut.shares_few {K : Type} [Lean.Grind.CommRing K] {Pt : Type} {pt inv : Pt → K} {g : Nat} {bad : Nat → List Pt}
  (h1 : 1 ≠ 0) (hu : ∀ (i : Pt), inv i * pt i = 1) {W : List Pt} (hW : W.length ≤ g) (c : List K → K) :
  ¬∀ (x : K) (ρ : Nat → K),
      c (List.map (fun i => (Frm.Lss.shamir (fun x => 0) (fun x => g) pt inv bad).row 0 x ρ i) W) = x
-/
#guard_msgs in #check Frm.Arr.Mut.shares_few
/-- info: 'Frm.Arr.Mut.shares_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.shares_few

-- Take sums with N = 3, T = 2, g = f = 1, party 2 corrupt and pads equal to 0, which is allowed because finite values are not
-- assumed. Use a dealer of uniform Shamir sharings on a dealable source. A one-time program on {0,1} opens a uniform secret
-- from u. Every simulator for the ideal execution errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.sumOpen_dealt {K : Type} [Lean.Grind.CommRing K] (E : Frm.Arr.Env Frm.Arr.Mut.sumOpen K K K)
  (hp : E.pad = Skel.Dist.pure 0) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
  have Γ := Frm.Arr.Mut.prog true [1] [0, 1] (Frm.Arr.Mut.one fun v => v 1) 0;
  let S := Frm.Arr.Mut.kept (Fin 3) (Skel.Dist.unif u) fun x x_1 => x;
  ∀
    (σ :
      Comp.Simu
        (Frm.Dl.onDealer Frm.Arr.Mut.outside E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
            (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).A'
        (Frm.Dl.onDealer Frm.Arr.Mut.outside E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
            (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).C'
        (Frm.EA (Fin Frm.Arr.Mut.sumOpen.N) Unit Unit ⊕ (Nat ⊕ K) ⊕ Empty)
        (Frm.EC (Fin Frm.Arr.Mut.sumOpen.N) Unit Unit K ⊕ Unit ⊕ Empty))
    (δ : Rat),
    Comp.Realizes δ
        (Frm.Dl.onDealer Frm.Arr.Mut.outside E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
            (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).R
        σ (Frm.ideal Γ (Frm.Arr.target Frm.Arr.Mut.sumOpen Frm.Arr.Mut.outside) 0 [] S) →
      1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Arr.Mut.sumOpen_dealt
/-- info: 'Frm.Arr.Mut.sumOpen_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.sumOpen_dealt

-- Take conditional release on Sh with N = T = 3, g = f = 1, party 2 corrupt, a first step that is a sum, and pads equal to 0,
-- which is allowed because finite values are not assumed. A one-time program on {0,1,2} opening a uniform secret from u fits
-- this configuration. For every mask, every simulator for the ideal execution errs by at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.gateOpen_breaks {K : Type} [Lean.Grind.CommRing K] (E : Frm.Arr.Env Frm.Arr.Mut.gateOpen K K K)
  (hp : E.pad = Skel.Dist.pure 0) (G : Frm.Arr.Gate Frm.Arr.Mut.gateOpen K Unit Unit K K E.pad)
  (hk : G.kind 1 = Frm.Sum.Kind.sum) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
  Frm.Arr.Mut.Breaks Frm.Arr.Mut.gateOpen Frm.Arr.Mut.third' E
    (Frm.Arr.Mut.prog true [1] [0, 1, 2] (Frm.Arr.Mut.one fun v => v 1) 0) []
    (Frm.Arr.Mut.vault (Fin Frm.Arr.Mut.gateOpen.N) (Skel.Dist.unif u) fun x x_1 => x) (fun x => G) (1 - (↑u.length)⁻¹)
-/
#guard_msgs in #check Frm.Arr.Mut.gateOpen_breaks
/-- info: 'Frm.Arr.Mut.gateOpen_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.gateOpen_breaks

-- Dropping f ≤ g for MAC openings (echo form, N = 2, T = 2, g = 0, one corrupt party, any λ and delivery cap q, keys of total
-- probability 1): a program fitting the configuration, run over the dealer of shares and MACs on a source with z uniform on a
-- list u of distinct values, realizes its ideal execution only with error at least 1 − 1/|u|.
/--
info: Frm.Arr.Mut.macFew_breaks {K : Type} [Lean.Grind.CommRing K] {lam q : Nat}
  (E : Frm.Arr.Env (Frm.Arr.Mut.macFew lam q) K K K) (hK : (E.keys lam).mass = 1) {u : List K} (hn : u.Nodup)
  (hu : u ≠ []) :
  have w := { bad := [1], res := [], few := ⋯, few' := ⋯ };
  have Γ := Frm.Arr.Mut.prog false [1] [0, 1] Frm.Arr.Mut.leak 0;
  let S := Frm.Arr.Mut.kept (Fin 2) (Skel.Dist.unif u) fun x x_1 => x;
  Frm.Arr.Fits (Frm.Arr.Mut.macFew lam q) K (Frm.Lin K) Γ ∧
    ∀
      (σ :
        Comp.Simu
          (Frm.Dl.onDealer w E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
              (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).A'
          (Frm.Dl.onDealer w E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
              (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).C'
          (Frm.EA (Fin (Frm.Arr.Mut.macFew lam q).N) Unit Unit ⊕ (Nat ⊕ K) ⊕ Empty)
          (Frm.EC (Fin (Frm.Arr.Mut.macFew lam q).N) Unit Unit K ⊕ Unit ⊕ Empty))
      (δ : Rat),
      Comp.Realizes δ
          (Frm.Dl.onDealer w E S (Frm.Arr.Mut.keptBorn (Skel.Dist.unif u) fun x x_1 => x) Γ [] u
              (fun e => Frm.Arr.Form.noConfusion e) fun e => Frm.Arr.Form.noConfusion e).R
          σ (Frm.ideal Γ (Frm.Arr.target (Frm.Arr.Mut.macFew lam q) w) 0 [] S) →
        1 - (↑u.length)⁻¹ ≤ δ
-/
#guard_msgs in #check Frm.Arr.Mut.macFew_breaks
/-- info: 'Frm.Arr.Mut.macFew_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.macFew_breaks

-- Two configurations with N = 3, T = f = 1, g = 1 and party 2 corrupt both meet Secure: one with conditional release, the other
-- with delivery by quorums of 3. For one-time slots, the acceptance rule of each target corrupt set and allowed sets counts
-- every input as accepted with an empty list of approvals.
/--
info: Frm.Arr.Mut.secure_unapproved {In : Type} (m : In) :
  (Frm.Arr.Mut.gateOne.Secure ∧
      (Frm.Arr.target Frm.Arr.Mut.gateOne { bad := [2], res := [], few := ⋯, few' := ⋯ }).Signed true [] m) ∧
    Frm.Arr.Mut.quorumOne.Secure ∧
      (Frm.Arr.target Frm.Arr.Mut.quorumOne { bad := [2], res := [], few := ⋯, few' := ⋯ }).Signed true [] m
-/
#guard_msgs in #check Frm.Arr.Mut.secure_unapproved
/-- info: 'Frm.Arr.Mut.secure_unapproved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.Mut.secure_unapproved

-- Over the ring ℤ, every environment of a configuration has N ≤ 1. Its evaluation points must be units with pairwise invertible
-- differences; the units of ℤ are ±1, and the difference of two such points is 0 or ±2, which is not a unit. The statement is
-- arithmetic and involves no system or bound.
/--
info: Frm.Dl.env_int {X O : Type} [Frm.Mod Int X] [Frm.Mod Int O] {a : Frm.Arr.Arr} (E : Frm.Arr.Env a Int X O) : a.N ≤ 1
-/
#guard_msgs in #check Frm.Dl.env_int
/-- info: 'Frm.Dl.env_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.env_int

/-! ## Consequences for schemes (Section 8) -/

-- Consider the fixed program making one call each of activation, MPC layer, the adversary's H, the honest H and approval, and
-- ignoring answers from a nonempty answer set. It fits budget n under the count of activations and hash calls exactly when n ≥
-- 3, and under the count of activations alone exactly when n ≥ 1.
/--
info: Frm.Pin.seed_counts {Pt In HX A N M : Type} [Nonempty A] (a : N) (b : M) (x : HX) (y : Frm.Appr Pt In) (n : Nat) :
  have T :=
    Frm.Pin.calls
      [Sum.inr (Sum.inl a), Sum.inr (Sum.inr (Sum.inl b)), Sum.inr (Sum.inr (Sum.inr x)), Sum.inl (Frm.SH.hash x),
        Sum.inl (Frm.SH.approve y)];
  (Skel.Prog.Budget (Frm.Arr.hashes (Frm.Arr.tri 1 1)) T n ↔ 3 ≤ n) ∧
    (Skel.Prog.Budget (Sum.elim (fun x => 0) (Frm.Arr.tri 1 0)) T n ↔ 1 ≤ n)
-/
#guard_msgs in #check Frm.Pin.seed_counts
/-- info: 'Frm.Pin.seed_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pin.seed_counts

-- Consider threshold Schnorr over MAC-checked Shamir sharing of degree f with the ordinary dealer, with point differences
-- invertible, key generation total, and n ≥ 3·|honest W|. One session on slot g < m, for an allowed set W (at least f+1
-- distinct members, one honest) whose honest members all approve a, yields a verifying signature with probability 1, when a
-- relay delivers everything and adds the corrupt parties' correct shares.
/--
info: Frm.Mac.Vs.schnorr_signs {Pt F In X HX HY : Type} {lam : Nat} [Lean.Grind.Field F] [Frm.Mod F X] {f : Nat}
  {pt inv : Pt → F} {Y : Type} [Frm.Mod F Y] (G : Frm.Sig.Sigma F X Y In HX HY) (P : Frm.Pol Pt) {m n : Nat}
  {uY : List HY} {Q : List Pt → Prop} (U : Frm.Mac.Vs.Lists Pt F X (Y × X) lam (m + 1)) (hY : uY ≠ [])
  (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (hu : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1)
  (hQ : ∀ (W : List Pt), Q W → Frm.Dl.Big (f + 1) W) {W : List Pt} (ok : P.ok W) (q : Q W)
  (h0 : Frm.honest P.cor W ≠ []) {g : Nat} (lt : g < m) (hn : (Frm.honest P.cor W).length * 3 ≤ n) (a : In) :
  (((Frm.Mac.Vs.vsNet (Frm.Sig.late G) P.cor lam f pt inv (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool)).absorb
              (Frm.Mac.Vs.signOnce G P.cor g W a)).out
          (Frm.Mac.Vs.twoOrdinary G P m n uY f pt inv Q U).sys).E
      Skel.ind =
    1
-/
#guard_msgs in #check Frm.Mac.Vs.schnorr_signs
/-- info: 'Frm.Mac.Vs.schnorr_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.schnorr_signs

-- Consider Schnorr-type signatures from a linear Σ-protocol over a finite field with distinct nonzero points, with K, X and Y×X
-- finite. In each valid one-time configuration not of depth one and without conditional release, on the ordinary dealer,
-- forgery on an unaccepted input has probability at most an explicit reduction's EUF-CMA advantage, plus q·|K|^{−λ} when MACs
-- are used.
/--
info: Frm.Arr.sigma_field {K X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) (n : Nat) {pt : Fin a.N → K}
  (h0 : ∀ (i : Fin a.N), pt i ≠ 0) (h1 : ∀ (i j : Fin a.N), i ≠ j → pt i ≠ pt j) {uK : List K} (hK : Frm.Arr.Lists uK)
  {u : List X} (hX : Frm.Arr.Lists u) {uO : List (Y × X)} (hO : Frm.Arr.Lists uO) {uY : List HY} (hU : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Dl.onDealer w (Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none)))
            (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)
            (Frm.Dl.stdBorn S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n) (Frm.Sig.late S) uY u
            (fun e => ⋯.elim) fun e => ⋯.elim).A')
      (Frm.SB (Frm.Sig.Pub (Fin a.N) Y) HY ⊕
        (Frm.Dl.onDealer w (Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none)))
            (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)
            (Frm.Dl.stdBorn S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n) (Frm.Sig.late S) uY u
            (fun e => ⋯.elim) fun e => ⋯.elim).C')
      (Fin a.N × In × Y × X)) :
  let E := Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none));
  let p :=
    Frm.Dl.onDealer w E (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)
      (Frm.Dl.stdBorn S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n) (Frm.Sig.late S) uY u
      (fun e => ⋯.elim) fun e => ⋯.elim;
  Frm.forge (Frm.Arr.target a w) true S.vf p.R T ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          ((p.σ.comp
                (Frm.Std.simStd (Frm.Sig.late S) (Frm.Arr.target a w) Frm.Sig.mkSlot some n Frm.Sig.simLate)).absorb
            T)) +
      match a.eng with
      | Frm.Arr.Eng.macs lam q => ↑q * (↑uK.length)⁻¹ ^ lam
      | x => 0
-/
#guard_msgs in #check Frm.Arr.sigma_field
/-- info: 'Frm.Arr.sigma_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.sigma_field

-- With the factor 1, the verifier in the results on EdDSA over a field of scalars is the verifier of EdDSA over the integers.
/--
info: Frm.Sig.eddsaVf_one {G In HX HY Pt : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (g : G) (hg : Frm.Mod.smul (↑L) g = 0)
  (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (y : Frm.Sig.Tors G L) (m : In) (s : G × Fin L) :
  Frm.Sig.eddsaVf g enc chal 1 (Frm.Sig.Pub.key y) m s =
    (Frm.Sig.eddsa g hg gen enc chal).vf (Frm.Sig.Pub.key y.val) m s
-/
#guard_msgs in #check Frm.Sig.eddsaVf_one
/-- info: 'Frm.Sig.eddsaVf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.eddsaVf_one

-- The EdDSA signer's output passes the test κ·z·g = κ·(R + c·pk) with probability 1, for each factor κ, key, input and table.
/--
info: Frm.Sig.eddsa_passes {G In HX HY Pt : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (g : G) (hg : Frm.Mod.smul (↑L) g = 0)
  (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (κ : Int) {uY : List HY} (hY : uY ≠ [])
  (x : Arith.ZP L) (m : In) (τ : Skel.Table HX HY) :
  (Frm.Sig.eddsaAlg g hg gen enc chal Pt).pass (Frm.Sig.eddsaVf g enc chal κ) uY x m τ = 1
-/
#guard_msgs in #check Frm.Sig.eddsa_passes
/-- info: 'Frm.Sig.eddsa_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.eddsa_passes

-- With the integers as scalars and values in G × ℤ/L for L > 1, a nonzero scalar annihilates a nonzero value, so the premise of
-- MAC openings fails.
/--
info: Frm.Arr.eddsa_not_free {G : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (h : 1 < L) : ¬Frm.Mac.Free Int (G × Fin L)
-/
#guard_msgs in #check Frm.Arr.eddsa_not_free
/-- info: 'Frm.Arr.eddsa_not_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.eddsa_not_free

-- At the order L of Ed25519, in the cyclic group of order 8L: L satisfies Fermat's condition, 8 is a nonzero point with L·8 = 0
-- and L·1 ≠ 0, the opened values have a list, and fewer than L parties have distinct nonzero points.
/--
info: Frm.Arr.eddsa_setting :
  Arith.PrimeMod Standards.Rfc8032.Ed25519.L ∧
    Frm.Mod.smul (↑Standards.Rfc8032.Ed25519.L) 8 = 0 ∧
      8 ≠ 0 ∧
        Frm.Mod.smul (↑Standards.Rfc8032.Ed25519.L) 1 ≠ 0 ∧
          (∃ l, Frm.Arr.Lists l) ∧
            ∀ (N : Nat),
              N < Standards.Rfc8032.Ed25519.L → ∃ pt, (∀ (i : Fin N), pt i ≠ 0) ∧ ∀ (i j : Fin N), i ≠ j → pt i ≠ pt j
-/
#guard_msgs in #check Frm.Arr.eddsa_setting
/-- info: 'Frm.Arr.eddsa_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.eddsa_setting

-- ECDSA on slots (1/k, x/k, r) with a uniform mask μ opens r and r'·x/k + μ, for the reported r', as sums and H(m)/k − μ as a
-- conditional sum, so all values and claims are in the field. In a valid configuration with conditional release and depth above
-- one, on the dealer with finitely many mask values, forgery on an unaccepted input is at most the EUF-CMA success of an explicit
-- reduction against the signer that redraws at r = 0 or s = 0, plus 2nt / (number of nonces), if at most t nonces share an r.
/--
info: Frm.Inv.ecdsa_masked_std {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (n : Nat) (hu : Frm.Arr.Lists u) {a : Frm.Arr.Arr} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) {uY : List HY} (hU : uY ≠ [])
  {t : Nat} (ht : Frm.Inv.Fibres u g conv t) (E : Frm.Arr.Env a K (((K × K) × K) × K) K)
  (Q : Frm.Arr.Gate a K In Nat (((K × K) × K) × K) K E.pad) (hk : Q.kind = Frm.Sum.twoSums)
  (hm : Q.mask = Skel.Dist.unif u) {l : List ((((K × K) × K) × K) × Q.M)} (hl : Frm.Arr.Lists l)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaR pt hs n) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)).A')
      (Frm.SB (Frm.Inv.Pub (Fin a.N) G Unit) HY ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaR pt hs n) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn
                (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                  (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)).C')
      (Fin a.N × In × K × K)) :
  let F := Frm.Inv.ecdsaK u g conv pt hs;
  let S :=
    Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
      (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside;
  let Z :=
    Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
      (Frm.Dl.stdBorn F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n) (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1))
      Frm.Sum.beside;
  let p :=
    Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaR pt hs n) uY Q (Frm.Dl.maskDealer w E S Z Q l) (Frm.Dl.maskSim w E S Z Q l);
  Frm.forge (Frm.Arr.target a w) true (Frm.Inv.ecdsaVf g conv pt hs) p.R T ≤
    Frm.cma (Frm.Inv.ecdsaStd u g conv pt hs).alg (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Ev.toCma
          ((p.σ.comp
                (Frm.Std.simStd (Frm.Inv.ecdsaR pt hs n) (Frm.Arr.target a w) Frm.Inv.mkSlot some n
                  (Frm.Inv.simR u))).absorb
            T)) +
      ↑n * (2 * Frm.Inv.slotErr u t)
-/
#guard_msgs in #check Frm.Inv.ecdsa_masked_std
/-- info: 'Frm.Inv.ecdsa_masked_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_masked_std

-- The same bound for ECDSA in two steps with no mask: r opens as a sum, and r'·x/k + H(m)/k as a conditional sum under the claim
-- that the reported r' is true.
/--
info: Frm.Inv.ecdsa_gated_std {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (n : Nat) {a : Frm.Arr.Arr} (hv : a.valid = true) (hg : a.form = Frm.Arr.Form.gated)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) {uY : List HY} (hU : uY ≠ []) {t : Nat}
  (ht : Frm.Inv.Fibres u g conv t) (E : Frm.Arr.Env a K ((K × K) × K) K)
  (Q : Frm.Arr.Gate a K In Nat ((K × K) × K) K E.pad) (hk : Q.kind = Frm.Sum.first) {l : List (((K × K) × K) × Q.M)}
  (hl : Frm.Arr.Lists l)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaC pt hs) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              Q l)).A')
      (Frm.SB (Frm.Inv.Pub (Fin a.N) G Unit) HY ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaC pt hs) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Std.stdSrc (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              (Frm.Dl.stdBorn (Frm.Inv.ecdsaK u g conv pt hs).gen (Frm.Inv.ecdsaK u g conv pt hs).pub
                (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
              Q l)).C')
      (Fin a.N × In × K × K)) :
  let F := Frm.Inv.ecdsaK u g conv pt hs;
  let S := Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n;
  let Z := Frm.Dl.stdBorn F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n;
  let p :=
    Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaC pt hs) uY Q (Frm.Dl.maskDealer w E S Z Q l) (Frm.Dl.maskSim w E S Z Q l);
  Frm.forge (Frm.Arr.target a w) true (Frm.Inv.ecdsaVf g conv pt hs) p.R T ≤
    Frm.cma (Frm.Inv.ecdsaStd u g conv pt hs).alg (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Ev.toCma
          ((p.σ.comp
                (Frm.Std.simStd (Frm.Inv.ecdsaC pt hs) (Frm.Arr.target a w) Frm.Inv.mkSlot some n Frm.Inv.simC)).absorb
            T)) +
      ↑n * (2 * Frm.Inv.slotErr u t)
-/
#guard_msgs in #check Frm.Inv.ecdsa_gated_std
/-- info: 'Frm.Inv.ecdsa_gated_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_gated_std

-- Over a finite field with more than N elements and for any signer sets fixed in advance, both ECDSA programs have keys, coins
-- and pads of total probability 1, and masks for claims that give each slot below n its own conditional sum and cover all its
-- steps. The masks are two uniform field elements for each slot (one for the program in two steps), multiplied with the gaps.
/--
info: Frm.Inv.ecdsa_std_setting {K G In HX HY : Type} [Lean.Grind.Field K] {u : List K} (pt : In → HX) (hs : HY → K) (n : Nat)
  (hu : Frm.Arr.Lists u) (a : Frm.Arr.Arr) (hN : a.N < u.length) (set : Nat → List (Fin a.N)) :
  (∃ E c hc l,
      have Q := Frm.Arr.finGate a Frm.Sum.twoSums E.pad hc set;
      E.Total ∧
        Q.mask = Skel.Dist.unif u ∧
          Frm.Arr.Lists l ∧
            Frm.Arr.OneGate (Frm.Inv.ecdsaR pt hs n) Q.kind Q.at' ∧
              ∀ (q : Frm.Arr.Call (Fin a.N) (Frm.Inv.Pub (Fin a.N) G Unit) In Nat K),
                q.a < n → q.d ≤ 3 → q.W = set (q.a + 1) → Frm.Arr.Masks Q (Frm.Inv.ecdsaR pt hs n) q) ∧
    ∃ E c hc l,
      have Q := Frm.Arr.finGate a Frm.Sum.first E.pad hc set;
      E.Total ∧
        Frm.Arr.Lists l ∧
          Frm.Arr.OneGate (Frm.Inv.ecdsaC pt hs) Q.kind Q.at' ∧
            ∀ (q : Frm.Arr.Call (Fin a.N) (Frm.Inv.Pub (Fin a.N) G Unit) In Nat K),
              q.a < n → q.d ≤ 2 → q.W = set (q.a + 1) → Frm.Arr.Masks Q (Frm.Inv.ecdsaC pt hs) q
-/
#guard_msgs in #check Frm.Inv.ecdsa_std_setting
/-- info: 'Frm.Inv.ecdsa_std_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_std_setting

-- In each such configuration, with these masks and a delivering network, a session of the masked ECDSA program on a fresh slot
-- below n among an allowed set obtains the three values of the program with their true distribution.
/--
info: Frm.Inv.ecdsa_masked_runs {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (n : Nat) {a : Frm.Arr.Arr} (hv : a.valid = true) (hg : a.form = Frm.Arr.Form.gated)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) {uY : List HY} (hU : uY ≠ []) (h1 : Frm.Inv.nz u ≠ [])
  {W : List (Fin a.N)} (hW : Frm.Arr.Big a W) {s : Nat} (hn : s < n) (m : In)
  (E : Frm.Arr.Env a K (((K × K) × K) × K) K) (tot : E.Total) {c : List (Frm.Sum.Covers K (n + 1) 2)}
  (hc : Frm.Arr.Lists c) (hu : Frm.Arr.Lists u) {v : List (((K × K) × K) × K)} (hv' : Frm.Arr.Lists v)
  {l : List ((((K × K) × K) × K) × (Fin 2 → K))} (hl : Frm.Arr.Lists l) :
  have F := Frm.Inv.ecdsaK u g conv pt hs;
  have M := Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1);
  Frm.Arr.Obtains
    (Frm.Arr.fullDealt a w E (Frm.Inv.ecdsaR pt hs n) uY
      (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n) M Frm.Sum.beside)
      (Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
        (Frm.Dl.stdBorn F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n) M Frm.Sum.beside)
      v (fun x => Frm.Arr.finGate a Frm.Sum.twoSums E.pad hc fun x => W) fun x => l)
    (Frm.Arr.session w (Frm.Arr.prepare Frm.Inv.mkSlot s W (Frm.honest (Frm.Arr.cor a w) W)) s W W m 3 fun x => 0)
    (Frm.Arr.values (Frm.Inv.ecdsaR pt hs n) uY
      (M.bind fun μ =>
        F.gen.bind fun k =>
          Skel.Dist.map (fun x => ([F.pub k, Frm.Inv.mkSlot W], fun j => (Frm.Std.two k x j, μ j)))
            (Frm.Inv.slotK u g conv k))
      s m 3)
-/
#guard_msgs in #check Frm.Inv.ecdsa_masked_runs
/-- info: 'Frm.Inv.ecdsa_masked_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_masked_runs

-- The same for the ECDSA program in two steps.
/--
info: Frm.Inv.ecdsa_gated_runs {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (n : Nat) {a : Frm.Arr.Arr} (hv : a.valid = true) (hg : a.form = Frm.Arr.Form.gated)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) {uY : List HY} (hU : uY ≠ []) (h1 : Frm.Inv.nz u ≠ [])
  {W : List (Fin a.N)} (hW : Frm.Arr.Big a W) {s : Nat} (hn : s < n) (m : In) (E : Frm.Arr.Env a K ((K × K) × K) K)
  (tot : E.Total) {c : List (Frm.Sum.Covers K (n + 1) 1)} (hc : Frm.Arr.Lists c) {v : List ((K × K) × K)}
  (hv' : Frm.Arr.Lists v) {l : List (((K × K) × K) × (Fin 1 → K))} (hl : Frm.Arr.Lists l) :
  have F := Frm.Inv.ecdsaK u g conv pt hs;
  Frm.Arr.Obtains
    (Frm.Arr.fullDealt a w E (Frm.Inv.ecdsaC pt hs) uY
      (Frm.Std.stdSrc F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n)
      (Frm.Dl.stdBorn F.gen F.pub (Frm.Inv.slotK u g conv) Frm.Inv.mkSlot n) v
      (fun x => Frm.Arr.finGate a Frm.Sum.first E.pad hc fun x => W) fun x => l)
    (Frm.Arr.session w (Frm.Arr.prepare Frm.Inv.mkSlot s W (Frm.honest (Frm.Arr.cor a w) W)) s W W m 2 fun x => 0)
    (Frm.Arr.values (Frm.Inv.ecdsaC pt hs) uY
      (F.gen.bind fun k =>
        Skel.Dist.map (fun x => ([F.pub k, Frm.Inv.mkSlot W], Frm.Std.two k x)) (Frm.Inv.slotK u g conv k))
      s m 2)
-/
#guard_msgs in #check Frm.Inv.ecdsa_gated_runs
/-- info: 'Frm.Inv.ecdsa_gated_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_gated_runs

-- On a curve with the order p and field size q of P-256 or secp256k1, at most t = 2⌈q/p⌉ nonces share an r, and for n ≤ 2^64
-- slots the error 2nt/(p − 1) is at most 2^-188.
/--
info: Frm.Inv.curve_error {K F G : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G] {p q : Nat} (n : Nat)
  {u : List K} {g : G} [Lean.Grind.IsCharP K p] (hc : (p, q) ∈ [Frm.Inv.p256, Frm.Inv.secp256k1])
  (E : Frm.Inv.Curve F G q) (hu : Frm.Inv.All u) (hl : u.length = p) (hg : g ≠ 0) (hn : n ≤ 2 ^ 64) :
  Frm.Inv.Fibres u g (E.conv K) (2 * Frm.Inv.ceilDiv q p) ∧
    ↑n * (2 * Frm.Inv.slotErr u (2 * Frm.Inv.ceilDiv q p)) ≤ 1 / 2 ^ 188
-/
#guard_msgs in #check Frm.Inv.curve_error
/-- info: 'Frm.Inv.curve_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.curve_error

-- For the masked ECDSA program, a finite field K with more than N elements and any party sets, some environment (keys, coins, a
-- pad of total probability 1) and conditional sum (two sums, then conditional release; mask uniform on K; two uniform field
-- elements for the claims of each slot) give releases on distinct slots distinct conditional sums. Every call q on slot q.a < n, depth at most 3, among
-- set(q.a+1) meets the mask conditions.
/--
info: Frm.Inv.ecdsa_masked_setting {K G In HX HY : Type} [Lean.Grind.Field K] {u : List K} (conv : G → K) (pt : In → HX)
  (hs : HY → K) (n : Nat) (hu : Frm.Arr.Lists u) (a : Frm.Arr.Arr) (hN : a.N < u.length) (set : Nat → List (Fin a.N)) :
  ∃ E c hc l,
    have Q := Frm.Arr.finGate a Frm.Sum.twoSums E.pad hc set;
    E.Total ∧
      Q.mask = Skel.Dist.unif u ∧
        Frm.Arr.Lists l ∧
          Frm.Arr.OneGate (Frm.Inv.ecdsaM conv pt hs n) Q.kind Q.at' ∧
            ∀ (q : Frm.Arr.Call (Fin a.N) (Frm.Inv.Pub (Fin a.N) G G) In Nat K),
              q.a < n → q.d ≤ 3 → q.W = set (q.a + 1) → Frm.Arr.Masks Q (Frm.Inv.ecdsaM conv pt hs n) q
-/
#guard_msgs in #check Frm.Inv.ecdsa_masked_setting
/-- info: 'Frm.Inv.ecdsa_masked_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_masked_setting
