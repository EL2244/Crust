import GradedBounds
import HidingJoin.ImageHiding
import LedgerRules.OneAttackerSpread
import TowerBytes.EndTheoremBounds
import TowerBytes.LeafFormatMenu
import TowerBytes.LevelMargins
import TowerBytes.NarrowSliceEnd
import TowerBytes.QuantumFunctionSteps
import TowerProofs.SearchMassBound
import TowerZeroKnowledge.LeafZkRepeated
import TowerZeroKnowledge.StratumShapeConstants
/-! End statements of the graded tower, in which each level has its own round error. ../README.md says what each is for. -/
#print axioms TowerProofs.ByteImages.FTwoLanes.FinGraded
#print axioms TowerProofs.ByteImages.FTwoLanes.FinGradedN
#print axioms TowerProofs.ByteImages.FTwoLanes.EndTheorem.FinYGradedN
#print axioms TowerProofs.ByteImages.FTwoLanes.EndTheorem.FinQThree
#print axioms TowerProofs.mass_bound_search
#print axioms TowerProofs.SliceQuantum.Lf.menu
#print axioms TowerProofs.ByteImages.FTwoLanes.bitsGraded
#print axioms TowerProofs.ByteImages.FTwoLanes.bitsGradedQ
#print axioms CompiledCircuits.Cfg.imageSpread_end
#print axioms CompiledCircuits.Cfg.imageSpread_one
#print axioms TowerProofs.CellTableRel.nlZ
#print axioms TowerProofs.CellTableRel.nlK
#print axioms TowerProofs.CellTableRel.nlR
#print axioms TowerProofs.ByteImages.FTwoLanes.Im.hide_img
#print axioms shp_strata
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
attribute [local irreducible] margins gapped imageSpread okGraded in
/-- The test relSpread, run on the graded files, contains the file checks okGraded, margins and imageSpread that the theorems above assume. -/
theorem relSpread_graded {σ τ ρ : Type} {c : Cfg} (Ln : Lane W4) {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : c.relSpread m d μ g a f aL row pin = true) :
    okGraded (opn m) a f aL row pin = true ∧ margins (opn m) = true ∧ c.imageSpread m d μ g a f aL row pin = true :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨_, _, ⟨p, _⟩, _⟩ := imageSpread_end Ln o; ⟨p.2, (Bool.and_eq_true_iff.1 s).1, o⟩
#print axioms relSpread_graded
end CompiledCircuits.Cfg
