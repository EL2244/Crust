import LedgerRules.PassivePrivacy
import LedgerRules.PrivacyPremiseExample
/-! The passive classes hold plays that differ: other payees and values under one leak; with a job, a fork and an unseen merge. -/
namespace LedgerRules.Criterion.PlayExamples
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
abbrev g0 := dialOf P0 false 8
def dc : AllowedLeakage.Decl := { lag := 2, lax := laxK }
def cls (x : List Ev) : Bool := inPas g0 x && corBase g0 dc x && plain0 g0 dc x
def chkFair (B : List Ev → Bool) (L : Leak) (C : List Role) (w w' : World (D Term symOps)) : Bool :=
  [w, w'].all (fun u => fair .fresh u && !taped u && B u.ev.reverse) && L C w.ev.reverse == L C w'.ev.reverse && w.ev != w'.ev
def pairRuns (B : List Ev → Bool) (L : Leak) (C : List Role) (a b : List (Move (D Term symOps))) : Bool :=
  (run (symEnv accts C) (World.start _) a).any fun w => (run (symEnv accts C) (World.start _) b).any (chkFair B L C w)
theorem met2 : pairRuns cls (leakBaseAnd .ancBlock dc) [.pool] (ms 0 4) (ms 1 7) = true ∧ pairRuns (inPas g0) (leakK g0) [.pool] (ms 0 4) (ms 1 7) = true := by
  delta pairRuns chkFair; simp only [beq_sameDoc]; decide +kernel
def sh (r j v : Nat) : List (Move (D Term symOps)) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, j), v, 0), (.acct (0, 0), 9 - v, 0)], pub := -11, cap := 2, chg := .acct (0, 0), memo := r, ext := { coin := 2 * r + 2 } } 0,
   .join r [] [], .press r [], .prove r 0 0 1 0 []]
def long (j v u : Nat) (job : List Role) : List (Move (D Term symOps)) := sh 0 j v ++ sh 1 0 u ++ [.agg 0 0 .merge [0, 1], .mine 0 [0], .mine 0 [2],
  .credit (1, 0) (.out 1 0) 0 2, .plan 1 0 2 { ins := [((1, 0), .out 1 0)], outs := [(.acct (0, 0), u - 1, 0)], pub := 0, cap := 1, chg := .acct (1, 0), memo := 2 } 0,
  .join 2 [] [] [1, 0], .press 2 [], .job 2 2 1 0 job, .prove 2 0 2 1 0 [], .send 3 [.pool]]
-- tests by evaluation (the kernel does not unfold the merge's sort)
#guard pairRuns cls (leakBaseAnd .ancBlock dc) [.pool] (long 0 4 5 []) (long 1 7 3 [])
#guard pairRuns (inPas g0) (leakK g0) [.pool, .prover 0] (long 0 4 5 [.prover 0]) (long 1 7 5 [.prover 0])
#guard !pairRuns (inPas g0) (leakK g0) [.pool, .prover 0] (long 0 4 5 [.prover 0]) (long 1 7 3 [.prover 0])
/-- a dropped spend, then after n blocks a new plan on the same note (i = 0) or on another (i = 1) -/
def retry (n i : Nat) : List (Move (D Term symOps)) :=
  let sp (r i t : Nat) : List (Move (D Term symOps)) := [.plan 1 0 t { ins := [((1, 0), .out 0 i)], outs := [(.acct (0, 0), 3, 0)], pub := 0, cap := 1, chg := .acct (1, 0), memo := r } 0,
    .join r [] [], .press r [], .prove r 0 t 1 0 [], .send r [.pool]]
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 4, 0), (.acct (1, 0), 4, 0)], pub := -8, cap := 0, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 0 0 [], .mine 0 [0], .credit (1, 0) (.out 0 0) 0 1, .credit (1, 0) (.out 0 1) 0 1] ++ sp 1 0 1 ++
   (List.range n).map (fun t => .mine (t + 1) []) ++ sp 2 i (n + 1)
-- two indices later the retry has the leak of a spend of another note; one index later it has not
theorem retry_met : pairRuns cls (leakBaseAnd .ancBlock dc) [.pool] (retry 9 0) (retry 9 1) = true := by delta pairRuns chkFair; simp only [beq_sameDoc]; decide +kernel
#guard !pairRuns cls (leakBaseAnd .ancBlock dc) [.pool] (retry 5 0) (retry 5 1) && pairRuns cls (fun _ _ => .nil) [.pool] (retry 5 0) (retry 5 1)
end LedgerRules.Criterion.PlayExamples
#print axioms LedgerRules.Criterion.PlayExamples.met2
