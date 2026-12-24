import CompactSync.SealSyncEnd
import LedgerRules.SealPerBlock
/-! relY_end for the node that syncs from compact seals with a bound on each cell. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-- the node's rule closedTop on block1 gives ChainQa's premise (CovA: SynA.cov) -/
theorem CovA.one {I P Hs Ln ch s A cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : CovA I P Hs Ln (fun q => closedTop cap (sealBlock J p) (q.1, bl q.2)) ch s A) : CovA I P Hs Ln (stampQ J (cutQ J bl) p) ch s A := h.sealed fun _ _ _ => Im.block1_B _
attribute [local irreducible] opn Im.okX Im.mX Cfg.relY Cfg.RelE StepQa ChainQa Down1 Cfg.LastE Cfg.StepE Cfg.EndX QGB sec in
theorem Cfg.relY_syncA {τ ρ : Type} {c : Cfg} {d y f ct pin} {aL : ℕ → AdL τ ρ} (Ln : Lane W4) (o : c.relY d y f ct aL pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true),
    let I := c.instQ n c.chid QuadByteHash.p12; let E := EndX d (c.dcK d.μ) n h; let Φ := LastE (sec y 7) (sec y 18) n Ln E
    TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB y = pin ∧ ∃ i : (famX τ ρ fun _ => (f, ct)).ι, i.1 = y ∧ c.RelE I Ln i Φ (StepE (sec y 7) (sec y 18) n Ln E) ∧
      (∀ Q : ℕ, TowerProofs.GSeal.ideal.Rare (¬ StepQa I c.P c.Hs Ln i ·) ∅ Q (cG 4 Q)) ∧ (∀ T, QGB T (¬ StepQa I c.P c.Hs Ln i ·) (1 / 2 ^ 132)) ∧ ChainQa I c.P c.Hs Ln i Φ :=
  have ⟨n, h, u, i, e, s⟩ := (relY_end Ln o).2.2; have v := FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) 4
  ⟨n, h, u, i, e, s, fun Q => (v.1 Q).imp fun _ => mt fun z => stepQa (z i (mX4 i)), fun T => (v.2 T).imp fun _ => mt fun z => stepQa (z i (mX4 i)), chainQa⟩
#print axioms CovA.one
#print axioms Cfg.relY_syncA
end CompiledCircuits
