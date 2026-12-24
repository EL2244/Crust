import ListChild.RecordCarryingOpening
/-! The step with its extractor: the table is the backward erasure decode of the witness's own run. -/
namespace CompiledCircuits.HiddenChildVerifier
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildRowRelation
open TowerProofs.AgreeCount (u0 u1 s2)
open CompiledCircuits.IndexedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4)
/-- f is decoded from the trees U with the port words, fold coins and last message that the words σ hold -/
def DecW (σ : ℕ → K) (U : List (TowerProofs.Tab (List K))) (f : ℕ → FF) : Prop := let t := text (SP pk); IndexedVerifierText.DecU [u1, s2] u0 64 6 54 U ((pc t).map σ, OpeningSideTests.recOf σ (rounds t.sp [])) f
/-- .. from the logged trees of an accepted run whose words are those of σ -/
def Got (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) (σ : ℕ → K) (f : ℕ → FF) : Prop := let t := text (SP pk)
  ∃ tr a, (IndexedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (IndexedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a ∧ DecW pk σ ((IndexedVerifierText.hf t).fmt.tabs (· ∈ D) () tr) f
def DownK (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (pv : List ℕ) (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) : Prop := let B := TowerProofs.CellExtract.prim (· ∈ D); (∀ z y y', B (z, y) → B (z, y') → y = y') ∧
  ∀ w, Tb (Hy B) T cap w → let x := (pc (text (SP pk))).map (w ∘ m.c); pv.map w = shown (SP pk) (w ∘ m.c) ∧ (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    ∃ f, Got pk D (w ∘ m.c) f ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 12 pk x ((RH pk).W f)).Holds)
variable {pk}
/-- no list: one output -/
theorem DecW.one {σ U f g} (a : DecW pk σ U f) (b : DecW pk σ U g) : f = g := IndexedVerifierText.DecU.one 64 6 54 AgreeCount.hcs AgreeCount.mca_hcs a b
variable (k : okAll (chid pk) = true) (o : BinaryPolyCompare.omOk (SP pk) = true)
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check OpeningSideTests.okH BinaryPolyCompare.omOk OpeningSideTests.recOf
include k o
/-- no hash in it: every round errs at most 2^-140 -/
theorem know_sound : IndexedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => ∃ f, DecW pk σ U f ∧ (RH pk).Rows ((pc (text (SP pk))).map σ) ((RH pk).W f)) (1 / 2 ^ 140) :=
  have e := Bool.and_eq_true_iff.1 k
  IndexedVerifierText.link (by positivity) (mi8 k) (φ := fun σ x => x = ((pc (text (SP pk))).map σ, OpeningSideTests.recOf σ (rounds (text (SP pk)).sp []))) (Φ := fun U w => ∃ f, IndexedVerifierText.DecU [u1, s2] u0 64 6 54 U w f ∧ (RH pk).Rows w.1 ((RH pk).W f))
    (fun _ _ x σ y => by obtain ⟨_, rfl, b⟩ := x σ y.1 y.2; exact b) _ _ _ _ _ _ fun σ _ y => ⟨IndexedVerifierText.VS_know 64 6 54 (num HiddenChildVerifier.gen (.inl rfl)) ⟨rfl, rfl, (by decide : 12 ≤ 20)⟩ AgreeCount.hcs AgreeCount.mca_hcs,
      (followsK (num HiddenChildVerifier.gen (.inl rfl)) e.1 (fun ρ => ⟨ht_ok HiddenChildVerifier.gen pk, ho pk o, OpeningSideTests.hqK e.2⟩) σ fun x m => ev_zero (y.2 _ x m)).2 y.1⟩
/-- End: one event for all files, no coding premise -/
theorem child_know {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.CellExtract.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.CellExtract.bun.ideal.Pr (fun ω => ¬ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → DownK pk T cap m pv (TowerProofs.CellExtract.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩).trans (TowerProofs.CellExtract.knowH (N := IndexedVerifierText.hf (text (SP pk))) (know_sound k o) (by norm_num) q P hQ)
  · have g := TowerProofs.CellExtract.bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
    cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨f, b, r⟩ := r _ y
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, b⟩, fun be => holds HiddenChildVerifier.gen (fun _ _ => AgreeCount.cd_ex.choose_spec.1 _ _) be r⟩
#print axioms DecW.one
#print axioms know_sound
#print axioms child_know
end CompiledCircuits.HiddenChildVerifier
