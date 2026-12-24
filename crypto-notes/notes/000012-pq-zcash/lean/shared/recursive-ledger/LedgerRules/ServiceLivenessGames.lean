import LedgerRules.ServiceSyncGames
import LedgerRules.WireAllGames
/-! The node with a service. Profiles on the core in wire order, any slot with its duties: all liveness and state games but agg. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ServiceNodeGames
open Safe List
open Safe.X (Ext coreX extL)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {cap : Option Nat} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (cQ o P em Hs low cap)}
def sixteen : List Game := eleven ++ [.prune, .canon, .deleg, .sync, .syncList]
variable (E w) in
def profC (G : Ghost (cQ o P em Hs low cap)) (S : SC o P Hs) : Game → List (Safe.Call W)
  | .sync | .syncList => syncC E w S
  | .prune | .canon | .deleg | .order => []
  | g => allC E w G (lvL.prof cap) S g
theorem live_prof [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) {ms} (r : run E (World.start (cQ o P em Hs low cap)) ms = some w) {g} (hg : g ∈ sixteen)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w (lvL.prof cap)) (k : profC E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn d.pub vp c.ok law.toSound r
  rcases mem_append.1 hg with h | h
  · refine live_like (lvL.prof cap) law d.decl pv.n pv.win ek ix c r h tmp ?_
    simp only [eleven, lively, mem_append, mem_cons, not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact run_prune (lvL.prof cap) c.ok law d.prune d.pub vp kn r
  · exact no_canon ek i
  · exact no_deleg kn d.pub vp c.ok law.toSound i cl
  all_goals exact no_sync (lvL.prof cap) kn d.pub d.sync.plain ek law d.decl vp pv.dI pv.n pv.win c i cl k (by decide)
end LedgerRules.ChainCircuits.Variants.ServiceNodeGames
#print axioms LedgerRules.ChainCircuits.Variants.ServiceNodeGames.live_prof
