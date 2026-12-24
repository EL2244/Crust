import LedgerRules.RecursiveNode
/-! Of a memo, the rules read only the length and the root. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (f : Body W → List W)
/-- each body gets the memo f -/
def Body.swap (b : Body W) : Body W := { b with memo := f b }
def Pack.swap (k : Pack W) : Pack W := k.map fun y => (y.1.swap f, y.2)
variable {f} (h : ∀ b, (f b).length = b.memo.length ∧ memoRoot o (f b) = memoRoot o b.memo)
include h
theorem swap_m (b : Body W) : (b.swap f).m o P = b.m o P := by simp only [Hd.m, Body.swap, (h b).1, (h b).2]
/-- Other memos of the same lengths and roots change no verdict, no state, and no item that a stamp must prove. -/
theorem memo_blind (Ln : Lane W) (s) (b : Blk W) (ms) :
    applyL o P Hs Ln s (b.map (Pack.swap f)) ms = applyL o P Hs Ln s b ms ∧ ∀ k : Pack W, (k.swap f).facts o P = k.facts o P := by
  have fl : List.flatten (b.map (Pack.swap f)) = b.flatten.map fun y => (y.1.swap f, y.2) := by rw [List.map_flatten]; rfl
  have lv : Blk.leaves (b.map (Pack.swap f)) = b.leaves := by simp only [Blk.leaves, fl, List.flatMap_map]; rfl
  have vw : ∀ m, Blk.view o P (b.map (Pack.swap f)) m = b.view o P m := fun m => by simp only [Blk.view, fl, lv, List.flatMap_map]; rfl
  have on : (b.map (Pack.swap f)).all Pack.one = b.all Pack.one := by
    rw [List.all_map]; congr 1; funext k; cases k <;> simp [Pack.swap, Pack.one, List.all_map, Function.comp_def]
  have ck : ∀ (t : St W (Hs.S W)) (y : Body W × Nat × W), t.cks P Hs.exp (y.1.swap f, y.2) = t.cks P Hs.exp y := fun t y => by
    have sh : (y.1.swap f).short = y.1.short := by
      show (_ && decide ((f y.1).length < 65536) && _) = _
      rw [show decide ((f y.1).length < 65536) = decide (y.1.memo.length < 65536) by rw [(h y.1).1]]; rfl
    simp only [St.cks, sh]; rfl
  refine ⟨?_, fun k => ?_⟩
  · simp only [applyL, apply, fl, lv, vw, on, List.flatMap_map, ck, List.foldlM_map, swap_m o P h]; rfl
  · simp only [Pack.facts, Pack.swap, List.flatMap_map, Body.facts, Hd.spub, swap_m o P h]; rfl
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.memo_blind
