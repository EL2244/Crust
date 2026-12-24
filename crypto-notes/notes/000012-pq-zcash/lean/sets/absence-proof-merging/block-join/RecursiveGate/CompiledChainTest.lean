import RecursiveGate.StampTest
import LedgerRules.RegistryEndService
import ServiceChild.PortStepsTest
/-! The registry test joined to rec_all: raw blocks, the compiled verifier, one set Cs of real calls. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC)
/-- The test: mixS, and on each recursive-design row the rest of recAll, the node's record, the order of the service child -/
def mixAll : Bool := mixS b l g sh ex m cap cbLn L S z ct sv && (b :: l).all fun x => let p := x.2.1.pin; let k := decW ⟨p.a, p.b, p.c, p.d⟩; let _ := S p
  !isC ex x || (fitB && (gtH x.2.1.c (z p) (ct p) (ad p) k).ok && RootCheck.topB k (reg (z p).b) (rgy sh p) 65 (rk 65) && ((RootCheck.rootB k (z p).k (reg (z p).b) 65 11 7 && MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP x.2.1.c.chid)) 62) &&
    (IndexedVerifierText.firstOk (HiddenChildVerifier.text (HiddenChildVerifier.SP x.2.1.c.chid)) 29 && let f := fun r : Rgy => [r.n, r.rk, r.pool, r.blk]; f (sh p) = f (RootCheck.rgy k (z p).k (reg (z p).b) 65 11))))
end CompiledCircuits.Cfg
