import LedgerRules.LiveGames
import LedgerRules.LiveAgg
import LedgerRules.PruneSizes
import LedgerRules.DelegGameWireOrder
import LedgerRules.SyncGames
/-! The list of liveness and state games (allLive), and the duties that they ask of a history slot. hGap meets these duties. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs}

def allLive : List Game := lively ++ [.faithful, .pay, .stateless, .prune, .agg, .deleg, .sync]
/-- what a history slot owes the games -/
structure Duties (law : Law o P Hs) (ok : W → Nat → Prop) : Prop where
  decl : Decl law ok
  prune : DeclP law
  pub : PubLaw o P Hs
  sync : SyncLaw o P Hs
/-- dials that the games need beyond P.Ok -/
structure Par.Live (P : Par) : Prop where
  vt : P.vt = .empty
  n : 0 < P.maxN
  win : P.win.toNat < 2 ^ 63
  dI : P.dI ≤ 3 * P.dH + 10
theorem duties_hGap {two R ok} (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (ho hn) : Duties (hGap_law o two hP R ho hn hl) ok :=
  ⟨(decl_hGap hP hl).any _, hGap_prune hP ho hn hl, hGap_pub two R, hGap_sync hP ho hl pv.dI⟩
end LedgerRules.ChainCircuits
