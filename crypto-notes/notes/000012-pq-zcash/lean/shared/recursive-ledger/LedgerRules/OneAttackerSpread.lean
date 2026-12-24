import LedgerRules.OneAttackerGraded
import LedgerRules.SpreadQuorumEnd
/-! The one end for the spread images: an accepted imageSpread gives One, and an accepted relSpread gives OneR. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
attribute [local irreducible] opn Im.gs Im.tLanes pinF okBase okGraded cids setB tie check checkP checkS sec tagLift leafOf HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk EndT One StepsX TowerProofs.ByteImages.FTwoLanes.Cel in
theorem imageSpread_one {σ τ ρ : Type} {c : Cfg} (Ln) {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : c.imageSpread m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true),
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.One (c.instQ n c.chid QuadByteHash.p12) Ln i (EndT d μ n h) := by
  obtain ⟨n, h, ⟨e, i, z, -⟩, -⟩ := imageSpread_end Ln o
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨v, rl⟩ := Bool.and_eq_true_iff.1 v
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [checkC, Bool.and_eq_true, and_assoc] at u; exact u.1
  have _ : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP (fitInst n (okP k) c.chid QuadByteHash.p12) k).2.1).1
  have j := u; unfold checkC at j; simp only [Bool.and_eq_true] at j; have y := (CompiledPolyTest.omOk_eq _).symm.trans j.2; have t := fun D => stepS (n := n) (D := D) Ln v (of_decide_eq_true rl) u
  subst z
  exact ⟨n, h, e, i, rfl, one_of ⟨(Bool.and_eq_true_iff.1 w).1, (fitInst n h c.chid QuadByteHash.p12).cv ▸ tagS (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 v).1).1), ⟨j.1.2, y⟩, fun _ _ _ D z r p => flo_of (Φ := LastT i.1 d μ Ln n h)
    ((Bool.forall_bool (p := fun b => exact (aB i.1 b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (partS v).2).1, x⟩) (fun ch st W y D r s => s ch st W (y.mono fun _ => .mono (by
      rintro (_ | _) y ⟨w, e, z⟩; exact ⟨w, e, z⟩
      unfold leafOf at z; have t := (cell_bytes x).1 z
      exact ⟨w, e, ⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩))) z D (fun w m => r w (mem0 m)) (t D p)⟩⟩
attribute [local irreducible] margins gapped imageSpread One OneR okGraded in
theorem relSpread_one {σ τ ρ : Type} {c : Cfg} (Ln) {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : c.relSpread m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true),
    TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.OneR (c.instQ n c.chid QuadByteHash.p12) Ln i (EndT d μ n h) :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, h, p, i, e, x⟩ := imageSpread_one Ln o; ⟨n, h, p.1, i, e, x.rel (e ▸ s)⟩
#print axioms imageSpread_one
#print axioms relSpread_one
end CompiledCircuits.Cfg
