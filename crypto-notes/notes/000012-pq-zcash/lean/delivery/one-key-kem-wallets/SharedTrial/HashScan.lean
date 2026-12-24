import SharedTrial.FastScan
/-! The shared trial over a whole chain, which may carry both eight-key memos (.inl) and one-key memos (.inr). -/
namespace LedgerRules.ChainCircuits.DefaultFormat
open List PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (A : Tab W) (D : PS W → W × W → List W → W) (vrs : List W)
  (ch : List (Blk W)) (ms : List (Nat × Nat × W × U)) (a : Arch W (Hs.S W)) (au vr : W)
def scanHOneKey (b : Body W) : Vs W → List (Got W)
  | .inl X => X.scanF o P (D X) (fun e => (X.keys (vrs.map (X.key o · 0 0))).find? (X.pre o (D X) b.pairs.length e)) au vr b
  | .inr X => X.scanF o P (fun e => (vrs.map (X.s.key o · 0 0)).find? (X.pre o b.pairs.length (X.lab o b.toHd) e)) au vr b
def foundHOneKey : List (Got W) := ch.flatMap (·.flatten.flatMap fun y => (all A).flatMap (scanHOneKey o P D vrs au vr y.1)) ++ ms.filterMap (A.m.minted o P au vr)
def Tw (b : Body W) : Vs W → Prop
  | .inl X => X.Twin o (D X) (vrs.map (X.key o · 0 0)) b (X.key o vr 0 0) | .inr X => X.Twin o P (vrs.map (X.s.key o · 0 0)) b (X.s.key o vr 0 0)
variable {o P Hs A D vrs ch ms a au vr} (on : ∀ c, P.off c = false) (hD : ∀ X, .inl X ∈ all A → ∀ s c, X.re s c = true → D X s c = X.dec s c)
include on hD
theorem foundHOneKey_eq : foundHOneKey o P A D vrs ch ms au vr ⊆ found o P A ch ms au vr ∧ (vr ∈ vrs → found o P A ch ms au vr ⊆ foundHOneKey o P A D vrs ch ms au vr ∨
    ∃ bl ∈ ch, ∃ y ∈ bl.flatten, ∃ V ∈ all A, Tw o P D vrs vr y.1 V) := by
  refine ⟨fun g h => ?_, fun u => (Classical.em _).symm.imp_left fun n g h => ?_⟩ <;>
    simp only [foundHOneKey, found, foundD, flatMap_nil, append_nil, mem_append, mem_flatMap] at h ⊢ <;>
    refine h.imp_left fun ⟨bl, x, y, z, V, m, h⟩ => ⟨bl, x, y, z, V, m, ?_⟩ <;> obtain X | X := V
  · exact (PS.scanF_eq (iks := []) on (hD X m)).1 h
  · exact (PD.scanF_eq (iks := []) on).1 h
  · exact ((PS.scanF_eq on (hD X m)).2 (PS.picks_first _ _ _ _ _) (mem_map_of_mem (f := (X.key o · 0 0)) u)).resolve_right (fun t => n ⟨bl, x, y, z, _, m, t⟩) h
  · exact ((PD.scanF_eq on).2 (PD.picks_first _ _ _ _ _) (mem_map_of_mem (f := (X.s.key o · 0 0)) u)).resolve_right (fun t => n ⟨bl, x, y, z, _, m, t⟩) h
end LedgerRules.ChainCircuits.DefaultFormat
#print axioms LedgerRules.ChainCircuits.DefaultFormat.foundHOneKey_eq
