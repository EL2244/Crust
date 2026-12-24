import LedgerRules.ServiceSyncGame
/-! The recursive view with a service. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ServiceViewGames
open Safe List
open Safe.X (Ext coreX extL)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (cV o P em Hs low)}
def sixteen : List Game := eleven ++ [.prune, .canon, .deleg, .sync, .syncList]
variable (E w) in
def profC (G : Ghost (cV o P em Hs low)) (S : SC o P Hs) : Game → List (Safe.Call W)
  | .sync | .syncList => syncC E w S
  | .prune | .canon | .deleg | .order => []
  | g => allC E w G lvL S g
theorem live_prof [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) {ms} (r : run E (World.start (cV o P em Hs low)) ms = some w) {g} (hg : g ∈ sixteen)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w lvL) (k : profC E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn d.pub vp c.ok law.toSound r
  rcases mem_append.1 hg with h | h
  · refine live_like lvL law d.decl pv.n pv.win ek ix c r h tmp ?_
    simp only [eleven, lively, mem_append, mem_cons, not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact run_prune lvL c.ok law d.prune d.pub vp kn r
  · exact no_canon ek i
  · exact no_deleg kn d.pub vp c.ok law.toSound i cl
  all_goals exact no_sync lvL kn d.pub d.sync.plain ek law d.decl vp pv.dI pv.n pv.win c i cl k (by decide)
end LedgerRules.ChainCircuits.Variants.ServiceViewGames
#print axioms LedgerRules.ChainCircuits.Variants.ServiceViewGames.live_prof
