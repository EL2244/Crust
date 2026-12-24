import ServiceChild.AnyRunExtractor
import ListChild.ChildStepWithExtractor
/-! The extractor may take any accepted run on the witness's words; off collisions the trees are read by look-ups (Fmt.tab_iff). -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace CompiledCircuits.HiddenChildVerifier
open TowerField TowerProofs LedgerRules.ChainCircuits.ChildRowRelation
open CompiledCircuits.IndexedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4) (D : Finset (Rows.In × TowerProofs.CellExtract.Cell))
/-- tr is an accepted run of the log on the words σ -/
def RunOn (σ : ℕ → K) (tr : (IndexedVerifierText.hf (text (SP pk))).fmt.Tr) : Prop := let t := text (SP pk); ∃ a, (IndexedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (IndexedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a
def DownX : Prop := let N := IndexedVerifierText.hf (text (SP pk)); ¬ N.sig.Col (· ∈ D) ∧ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → ∀ w, Tb (Hy (TowerProofs.CellExtract.prim (· ∈ D))) T cap w →
  let σ := w ∘ m.c; let x := (pc (text (SP pk))).map σ; pv.map w = shown (SP pk) σ ∧ (∀ j < 55, σ (193 + j) = x.getD j 0) ∧ (∃ tr, RunOn pk D σ tr) ∧ ∀ tr, RunOn pk D σ tr →
    ∃ f, (∀ g, DecW pk σ (N.fmt.tabs (· ∈ D) () tr) g ↔ g = f) ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 12 pk x ((RH pk).W f)).Holds)
variable {pk}
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check OpeningSideTests.okH BinaryPolyCompare.omOk OpeningSideTests.recOf DecW in
theorem child_extract (k : okAll (chid pk) = true) (o : BinaryPolyCompare.omOk (SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.CellExtract.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.CellExtract.bun.ideal.Pr (fun ω => ¬ DownX pk (TowerProofs.CellExtract.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d => ⟨d.1, fun h w x => ?_⟩).trans (TowerProofs.CellExtract.knowA (N := IndexedVerifierText.hf (text (SP pk))) (know_sound k o) (by norm_num) q P hQ)
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  exact ⟨e.2, (fol k o e.1).1, (d.2.2 a z).imp fun _ n => ⟨a, n, y.1⟩, fun tr ⟨b, n, u⟩ => (d.2.1 tr b n _ ⟨u, y.2⟩).imp fun f r => ⟨fun g => ⟨(·.one r.1), (· ▸ r.1)⟩, fun be => holds HiddenChildVerifier.gen (fun _ _ => AgreeCount.cd_ex.choose_spec.1 _ _) be r.2⟩⟩
#print axioms child_extract
end CompiledCircuits.HiddenChildVerifier
