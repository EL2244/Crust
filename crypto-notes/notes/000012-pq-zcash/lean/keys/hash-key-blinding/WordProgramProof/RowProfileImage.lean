import WordProgramProof.ImageTest
import WordProgramProof.RowLaneNode
import LedgerRules.ChildStepFree
/-! THE ROW PROFILE ON ONE IMAGE: bytes > top > batch > (V; L, r rows, the SHA3 call) > V's hidden child > ledger on words. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.SlotPrograms (file shOf prOf cidR rxOf okE okE_ok OkS Lk FinE SetK label)
variable {σ τ ρ : Type} {c : Cfg} {k : Lk} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {d : AdE}
variable (d) (n : c.ts = 1) (h : c.ok = true) {i : (fam1 adv).ι} (r : Rf ((tH i).vk 0)) (b : ByteArray) (s : OkS (lV i) (((fam1 adv).t i).lf 1) k (rxOf (shOf b) (prOf b) (cidR b)).toRw c.r (label c.nt c.chid)) in
/-- four steps, each with its one primitive ideal (one also against quantum queries; set-up calls D0 given for two others), and their chain under the real functions -/
def StepsE : Prop := let π := (tH i).π
  (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ OneAttackerJoin.DownG adv ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
  (∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] (T : ℕ), QG Hs T (¬ OneAttackerJoin.DownG adv ·) (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256))) ∧
  (∀ D0 Q, (∀ e ∈ D0, ¬ TowerProofs.BlakeCipher.IsG e.1.ct ∧ ¬ TowerProofs.BlakeCipher.Zero π e) → ¬ (TowerProofs.BlakeCipher.sig π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
    (TowerProofs.BlakeCipher.ideal π (OneAttackerJoin.hJ i)).Rare (¬ OneAttackerJoin.DownH r ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  (∀ D0 Q, ∀ ω ∈ (lV i).I.con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf (lV i).κ e.1) → D0.card + Q ≤ 2 ^ 130 →
    (lV i).I.Rare (¬ TowerProofs.SlotPrograms.DownE s ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC (sec i.1 7) d.L d.gh · n) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
  ChainR r b s d n h (DownC (sec i.1 7) d.L d.gh · n) fun D w => c.DecC D (ev w (d.gh.2.var 247))
attribute [local irreducible] coreE checkC okE ChainGeneric LastGeneric opn Im.gs Im.tLanes t1 pinF Cel okA file cidR prOf shOf OneAttackerJoin.DownG OneAttackerJoin.DownH DownC
/-- END (adv: any advice; one image: a constant) -/
theorem imageE_end {m} {aL : ℕ → AdL τ ρ} {row GC kv pin} (o : c.imageE m d (adv m).1 (adv m).2 aL row GC k kv pin = true) : let b := file m "row"; TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ (setB (opn m) = true ∧ SetK b (opn m)) ∧
    ∃ n h, ∃ i : (fam1 adv).ι, i.1 = m ∧ ∃ (u : Gd i) (s : _), StepsE (c := c) (k := k) (i := i) d n h (Rf.plain u) b s := by
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace u := (Bool.and_eq_true_iff.1 u).2; obtain ⟨⟨n, h, -⟩, y⟩ := core_el u
  obtain ⟨p, q, sf, -, i, rfl, w, s⟩ := okE_ok v
  obtain ⟨-, g1, g2, g3⟩ := OneFin (τ := τ) (ρ := ρ) (adv := adv)
  exact ⟨p, q, n, h, i, rfl, (okA_el w).1, s, g1, g2, ((g3 i).2.2 (Rf.plain (okA_el w).1)).1 _ w rfl, (FinE s sf).1, fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepKid n y mca l A b), image_chain u h (lawE _ _ s) lawC⟩
#print axioms imageE_end
end CompiledCircuits.Cfg
