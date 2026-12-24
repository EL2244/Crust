import LedgerRules.SealPerBlock
/-! What relY gives with no bound in it: any bound on the events of the tower and of the child passes to the three steps of relY_end. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
attribute [local irreducible] FTwoLanes.opn Im.gsX Im.tX Im.gdX Im.okX Im.disjSeal Im.mX mK cellsX checkCWide StepGQ StepKQ Down1 LeafDown LastE StepE EndX DownCChild sec in
theorem relY_down {τ ρ : Type} {c : Cfg} {d f ct pin} {aL : ℕ → AdL τ ρ} (Ln : Lane W4) (i : (famX τ ρ fun _ => (f, ct)).ι) (o : c.relY d i.1 f ct aL pin = true) (n : c.ts = 1) (h : c.ok = true) :
    let I := c.instQ n c.chid QuadByteHash.p12; let E := EndX d (c.dcK d.μ) n h; let t := (famX τ ρ fun _ => (f, ct)).t i
    (4 ≤ (FTwoLanes.opn i.1).mX ∧ t.nL = 2 ∧ (t.lf 0).cid ≠ (t.lf 1).cid ∧ ∀ j < 2, 8 ≤ 4 + (t.lf j).nl.mx) ∧ (HiddenChild.okAll (HiddenChild.chid c.chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP c.chid) = true) ∧
    (∀ D, Down1 τ ρ _ D i → StepGQ I c.P c.Hs Ln i D) ∧ (∀ D, (∀ j u, Lf.KnowU ((hkX i).2 j u).1 D) → StepKQ I c.P c.Hs Ln i (LastE (sec i.1 7) (sec i.1 18) n Ln E) D) ∧
    ∀ D, AllK c.chid D → StepE (sec i.1 7) (sec i.1 18) n Ln E D := by
  simp only [relY, relX, imageX, marginsX, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨-, ⟨g, s⟩, k, o⟩ := o; obtain ⟨v, r, -, k, -⟩ := partX k; have w := kidWide v
  exact ⟨⟨g, tSeal_k.1, (okX_all o).2.1.2.2, fun j l => s.trans (mK_seal j l)⟩, ⟨w.2.1, w.2.2.1⟩, fun _ => stepGQ, fun D z => stepKE Ln (file_q w.1).2.1 (exactG k) D (leafDown z), fun _ z => stepX Ln k r (downKAll n v z)⟩
#print axioms relY_down
end CompiledCircuits.Cfg
