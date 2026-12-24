import LedgerRules.RejectKeyGuard
/-! The fast scan over a chain and all versions: the same credit, or two keys pass on a mined entry. -/
namespace LedgerRules.ChainCircuits.DefaultFormat
open List PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (A : Tab W) (D : PS W → W × W → List W → W) (vrs : List W)
  (ch : List (Blk W)) (ms : List (Nat × Nat × W × U)) (a : Arch W (Hs.S W)) (au vr : W)
def scanH (b : Body W) : Vs W → List (Got W)
  | .inl X => X.scanF o P (D X) (fun e => (X.keys (vrs.map (X.key o · 0 0))).find? (X.pre o (D X) b.pairs.length e)) au vr b | .inr X => X.scan o P au vr b
/-- vrs: the view roots that the host scans -/
def foundH : List (Got W) := ch.flatMap (·.flatten.flatMap fun y => (all A).flatMap (scanH o P D vrs au vr y.1)) ++ ms.filterMap (A.m.minted o P au vr)
def creditH : List (Note W) := (((foundH o P A D vrs ch ms au vr).filter fun y => accept o P Hs a (pakV o au vr y.j) y.nt).map (·.nt)).eraseDups
variable {o P Hs A D vrs ch ms a au vr} (on : ∀ c, P.off c = false) (hD : ∀ X, .inl X ∈ all A → ∀ s c, X.re s c = true → D X s c = X.dec s c)
include on hD
theorem foundH_eq : foundH o P A D vrs ch ms au vr ⊆ found o P A ch ms au vr ∧ (vr ∈ vrs → found o P A ch ms au vr ⊆ foundH o P A D vrs ch ms au vr ∨
    ∃ bl ∈ ch, ∃ y ∈ bl.flatten, ∃ X, .inl X ∈ all A ∧ X.Twin o (D X) (vrs.map (X.key o · 0 0)) y.1 (X.key o vr 0 0)) := by
  refine ⟨fun g h => ?_, fun u => (Classical.em _).symm.imp_left fun n g h => ?_⟩ <;>
    simp only [foundH, found, foundD, flatMap_nil, append_nil, mem_append, mem_flatMap] at h ⊢ <;>
    refine h.imp_left fun ⟨bl, x, y, z, V, m, h⟩ => ⟨bl, x, y, z, V, m, ?_⟩ <;> obtain X | X := V <;> try exact h
  · exact (scanF_eq (iks := []) on (hD X m)).1 h
  · exact ((scanF_eq on (hD X m)).2 (picks_first _ _ _ _ _) (mem_map_of_mem (f := (X.key o · 0 0)) u)).resolve_right (fun t => n ⟨bl, x, y, z, X, m, t⟩) h
theorem creditH_eq : creditH o P Hs A D vrs ch ms a au vr ⊆ credit o P Hs A ch ms a au vr ∧ (vr ∈ vrs → credit o P Hs A ch ms a au vr ⊆ creditH o P Hs A D vrs ch ms a au vr ∨
    ∃ bl ∈ ch, ∃ y ∈ bl.flatten, ∃ X, .inl X ∈ all A ∧ X.Twin o (D X) (vrs.map (X.key o · 0 0)) y.1 (X.key o vr 0 0)) := by
  have k {l l' : List (Got W)} {f} (s : l ⊆ l') : ((l.filter f).map (·.nt)).eraseDups ⊆ ((l'.filter f).map (·.nt)).eraseDups :=
    fun _ m => mem_eraseDups.2 (map_subset _ (filter_subset _ s) (mem_eraseDups.1 m))
  exact ⟨k (foundH_eq on hD).1, fun u => ((foundH_eq on hD).2 u).imp_left k⟩
end LedgerRules.ChainCircuits.DefaultFormat
#print axioms LedgerRules.ChainCircuits.DefaultFormat.creditH_eq
