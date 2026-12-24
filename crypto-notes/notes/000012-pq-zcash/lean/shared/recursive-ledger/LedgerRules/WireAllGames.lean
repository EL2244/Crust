import LedgerRules.WirePrune
import LedgerRules.WireCanon
import LedgerRules.WireSync
import LedgerRules.WireOrderAgg
import LedgerRules.LiveVirtualSlot
/-! The recursive design in wire order: all liveness and state games, any slot with its duties. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX extS)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (cS o P Hs low)}
def fifteen : List Game := eleven ++ [.prune, .canon, .deleg, .sync]
variable (E w) in
def wireC (G : Ghost (cS o P Hs low)) (S : SC o P Hs) : Game → List (Safe.Call W)
  | .sync | .syncList => syncC E w S
  | .agg => aggAll w lvS S
  | .prune | .canon | .deleg | .order => []
  | g => allC E w G lvS S g
theorem live_wire [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) {ms} (r : run E (World.start (cS o P Hs low)) ms = some w) {g} (hg : g ∈ fifteen)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w lvS) (k : wireC E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn d.pub vp c.ok law.toSound r
  rcases mem_append.1 hg with h | h
  · refine live_like lvS law d.decl pv.n pv.win ek ix c r h tmp ?_
    simp only [eleven, lively, mem_append, mem_cons, not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact run_prune lvS c.ok law d.prune d.pub vp kn r
  · exact no_canon ek i
  · exact no_deleg kn d.pub vp c.ok law.toSound i cl
  · exact no_sync lvS kn d.pub d.sync ek law d.decl vp pv.dI pv.n pv.win c i cl k
/-- the fifteen games of allLive -/
theorem live_anyS [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) {ms} (r : run E (World.start (cS o P Hs low)) ms = some w) {g} (hg : g ∈ allLive)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w lvS)
    (k : wireC E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  by_cases e : g = .agg
  · subst e; exact no_aggS law (virtPub_nat pv.vt) d.pub d.sync.kept.1 kn r ⟨c.nc.mono k, c.num, c.ok⟩
  · exact live_wire law d pv ek kn ix c r (by revert hg e; cases g <;> decide) tmp k
variable {two : Bool} {R : Nat}
theorem meets_wire (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] : ∀ g ∈ fifteen, LedgerRules.Solo (designS P two R) mde g :=
  fun _ hg lt _ _ _ _ t r => have ev := envOk_sym t
  live_wire (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [pv.vt]; rfl)) _
    (duties_hGap hP pv hl (ord_of ev.ord) ev.num) ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r hg
    (fun _ => tmp_sym _ hP (run_inv r)) (Subset.refl _)
theorem meets_allS (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] :
    ∀ g ∈ allLive, LedgerRules.Solo (designS P two R) mde g := fun g hg => by
  by_cases e : g = .agg
  · exact e ▸ meets_aggS hP pv.vt hl
  · exact meets_wire hP pv hl mde g (by revert hg e; cases g <;> decide)
/-- canon and prune with no call at all -/
theorem meets_canonS : MeetsNC (designS P two R) mde .canon fun _ _ _ _ _ => [] := fun _ _ _ _ k _ _ r _ => no_canon k (run_inv r)
theorem meets_pruneS (hP : P.Ok) (hl : two = true → P.lag = 0) (hv : P.vt = .empty) :
    MeetsK (designS P two R) mde .prune fun _ _ _ _ _ => [] := fun _ _ _ _ _ e k _ _ r _ =>
  run_prune lvS hP _ (hGap_prune hP (ordOf e.ord) e.num hl) (hGap_pub ..) (virtPub_empty hv) k r
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.live_anyS
#print axioms LedgerRules.ChainCircuits.Variants.meets_wire
