import LedgerRules.ServiceSigner
import LedgerRules.DesignLaws
import LedgerRules.TermOrder
/-! The recursive design, run in the kernel at the standard dials (16 rows). -/
namespace LedgerRules.ChainCircuits.KernelRuns
def env : Env Term := symEnv [(0, 0), (1, 0)] [] Term.lt
def sh {c : Core Term} (i : Nat) : List (Move c) := [.plan 0 0 0
  { ins := [], outs := [(.acct (0, 0), 5, 0)], pub := -5, cap := 0, chg := .acct (0, 0), ext := { coin := 512 * i + 1 }, memo := i, len := 2 } 0, .join i [] [], .press i [], .prove i 0 0 0 0 []]
/-- two deposits, one mined; a spend of five actions (two cells), pressed -/
def pay {c : Core Term} : List (Move c) := sh 0 ++ sh 1 ++ [.mine 0 [0], .credit (0, 0) (.out 0 0) 0 1,
  .plan 0 0 1 { ins := [((0, 0), .out 0 0)], outs := .replicate 4 (.acct (1, 0), 1, 0), pub := 0, cap := 1, chg := .acct (0, 0), memo := 2, len := 1 } 0, .join 2 [] [], .press 2 []]
abbrev D := nodeHE .stdFour (hGap .stdFour false 16) true false Term symOps
set_option maxRecDepth 100000
/-- late is exercised: the steps run with the signature, not without it, and those that are not bare run without it; the spend is mined, its head shows the memo asked -/
theorem ran : (run env (World.start D) pay).any (fun w => fair .fresh w && (w.nodes[1]?).any fun n => n.exec.length == 1 && !late env w n && (w.plan? 2).any fun r =>
    ((D.prove (keys D env 0) () n.chain r.plan r.sigs [] 1 0 (env.coin w.t)).any fun y =>
      (runSteps env w none r.sigs [] y.2.1).isSome && (runSteps env w none [] [] y.2.1).isNone) &&
    (run env w [.prove 2 0 1 1 0 [], .mine 1 [2]]).any fun v => (v.nodes[2]?).any fun b => (fresh b).any fun x => x.head.memo == r.req.memo &&
      b.chain.head?.any fun (k : Blk Term) => k.flatten.all (·.1.memo.length == 3)) = true := by decide +kernel
/-- theft with the plan in hand: the signed memo changed, L made for the new txid, the head row reused. Refused, unless txid does not read the memo; control: the memo as signed -/
def steal (P : Par) (own : Bool) : Bool := let c := nodeHE P (hGap P false 16) true false Term symOps; let E : Env Term := { env with knows := fun _ _ => true }
  (run E (World.start c) pay).any fun w => (w.nodes[1]?).any fun n => (w.plan? 2).any fun r =>
    let p : Plan Term := Plan.withMemo r.plan [.adv 0]
    (c.prove (keys c E 0) () n.chain (if own then r.plan else p) [] [] 1 0 (E.coin 99)).any fun y =>
      (run { E with roles := [.pool] } w [.prove 2 0 1 1 0 [], .send 2 [.pool], .forge 1 (c.mkBlk n.chain [y.1]) (List.filter (fun | .own (.row x _) _ => x.k != 0 | _ => true) y.2.1)]).any (·.nodes.length == 3)
theorem needed : steal .stdFour true = true ∧ steal .stdFour false = false ∧ steal { Par.stdFour with off := (· == .i_m_memo) } false = true := by decide +kernel
-- by evaluation: merged bundles are mined, and agg is not won
#guard (run env (World.start D) (sh 0 ++ sh 1 ++ sh 2 ++ [.agg 0 0 .merge [0, 1], .mine 0 [3, 2]])).any fun w => fair .fresh w && w.nodes.any (·.exec.length == 3) && !win .fresh env w .agg
end LedgerRules.ChainCircuits.KernelRuns
#print axioms LedgerRules.ChainCircuits.KernelRuns.ran
#print axioms LedgerRules.ChainCircuits.KernelRuns.needed
