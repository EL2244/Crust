import LedgerRules.EitherOrderGamesLemmas
import LedgerRules.SortingFormGames
import LedgerRules.AggTraces
/-! The either-order node at the standard dials; runs in the kernel (standard dials, 16 rows): late is exercised. -/
namespace LedgerRules.ChainCircuits.Variants.EitherOrderNode
open SortingForm
theorem at_standard (s : Sw) (mde full g) (d : g = .delegAll → full = true) : (g ∉ [.agg, .syncList] → Meets (nodeO s.par (hGap s.par s.two s.rows) full) mde g) ∧
    (g ∉ [.agg, .syncList, .sync] → Meets (nodeO s.par (hQuad s.par s.two false 13 8 16384).ended full) mde g) :=
  have c : 2 ≤ s.par.C ∧ 2 ≤ s.par.lgE := by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide
  ⟨fun h => node_O s.ok.ok s.ok.toLive c s.ok.lag g h d, fun h => node_OQuad (s.quadOk false _) c g h d⟩
/-- a payment with no inputs is mined and credited, its note is planned and pressed -/
def spend {c : Core Term} : List (Move c) := [.plan 0 0 0
  { ins := [], outs := [(.acct (0, 0), 5, 0)], pub := -5, cap := 0, chg := .acct (0, 0), ext := { coin := 1 } } 0, .join 0 [] [], .press 0 [],
  .prove 0 0 0 0 0 [], .mine 0 [0], .credit (0, 0) (.out 0 0) 0 1,
  .plan 0 0 1 { ins := [((0, 0), .out 0 0)], outs := [], pub := 5, cap := 0, chg := .acct (0, 0) } 0, .join 1 [] [], .press 1 []]
/-- fair, late or not; the spend is then proved and mined -/
def tried (c : Core Term) (b : Bool) : Bool := (run Fast.env (World.start c) spend).any fun w => fair .fresh w && (w.nodes[1]?).any (late Fast.env w) == b &&
  (run Fast.env w [.prove 1 0 1 0 0 [], .mine 1 [1]]).any (·.nodes.length == 3)
abbrev cX := nodeO .stdFour (hGap .stdFour false 16) false Term symOps
set_option maxRecDepth 100000
/-- not late; late again if the row is not declared bare, if the request hides key and theta, or if the host strips -/
theorem exercised : tried cX false = true ∧ tried { cX with bare := fun _ => false } true = true ∧
    tried { cX with docSReq := fun q => dSReq q.1 } true = true ∧ tried (designWf .stdFour false 16 false 2 Term symOps) true = true := by decide +kernel
end LedgerRules.ChainCircuits.Variants.EitherOrderNode
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.at_standard
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.exercised
