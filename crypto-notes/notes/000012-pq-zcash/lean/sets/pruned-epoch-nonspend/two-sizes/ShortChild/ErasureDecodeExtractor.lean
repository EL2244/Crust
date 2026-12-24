import ShortChild.OpeningProofWithRecord
import ShortChild.ShortChildDecodedTables
/-! THE STEP WITH ITS EXTRACTOR: the table is the backward erasure decode of the witness's own run. -/
namespace CompiledCircuits.ShortChildVerifier
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildWeights
open TowerProofs.HiddenFolds (s0Short s1Short s2Short)
open CompiledCircuits.IndexedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4)
/-- f is decoded from the trees U with the port words, fold coins and last message that the words σ hold -/
def DecW (σ : ℕ → K) (U : List (TowerProofs.Tab (List K))) (f : ℕ → FF) : Prop := let t := text (SP pk); IndexedVerifierText.DecU [s1Short, s2Short] s0Short 64 6 54 U ((pc t).map σ, ShortOpeningTests.recOf σ (rounds t.sp [])) f
/-- .. from the logged trees of an accepted run whose words are those of σ -/
def Got (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) (σ : ℕ → K) (f : ℕ → FF) : Prop := let t := text (SP pk)
  ∃ tr a, (IndexedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (IndexedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a ∧ DecW pk σ ((IndexedVerifierText.hf t).fmt.tabs (· ∈ D) () tr) f
def DownK (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (pv : List ℕ) (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) : Prop := let B := TowerProofs.CellExtract.prim (· ∈ D); (∀ z y y', B (z, y) → B (z, y') → y = y') ∧
  ∀ w, Tb (Hy B) T cap w → let x := (pc (text (SP pk))).map (w ∘ m.c); pv.map w = shown (SP pk) (w ∘ m.c) ∧ (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    ∃ f, Got pk D (w ∘ m.c) f ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 12 pk x ((RH pk).W f)).Holds)
variable {pk}
/-- no list: one output -/
theorem DecW.one {σ U f g} (a : DecW pk σ U f) (b : DecW pk σ U g) : f = g := IndexedVerifierText.DecU.one 64 6 54 HiddenFolds.hcShort HiddenFolds.mca_hcShort a b
variable (k : okAll (chid pk) = true) (o : ShortOmPolys.omOk (SP pk) = true)
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check ShortOpeningTests.okH ShortOmPolys.omOk ShortOpeningTests.recOf
include k o
/-- no hash in it: every round errs at most 2^-140 -/
theorem know_sound : IndexedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => ∃ f, DecW pk σ U f ∧ (RH pk).Rows ((pc (text (SP pk))).map σ) ((RH pk).W f)) (1 / 2 ^ 140) :=
  have e := Bool.and_eq_true_iff.1 k
  IndexedVerifierText.link (by positivity) (mi8 k) (φ := fun σ x => x = ((pc (text (SP pk))).map σ, ShortOpeningTests.recOf σ (rounds (text (SP pk)).sp []))) (Φ := fun U w => ∃ f, IndexedVerifierText.DecU [s1Short, s2Short] s0Short 64 6 54 U w f ∧ (RH pk).Rows w.1 ((RH pk).W f))
    (fun _ _ x σ y => by obtain ⟨_, rfl, b⟩ := x σ y.1 y.2; exact b) _ _ _ _ _ _ fun σ _ y => ⟨IndexedVerifierText.VH_know 64 6 54 (num ShortChildVerifier.gen (.inl rfl)) ⟨rfl, rfl, (by decide : 12 ≤ 20)⟩ HiddenFolds.hcShort HiddenFolds.mca_hcShort,
      (followsK (num ShortChildVerifier.gen (.inl rfl)) e.1 (fun ρ => ⟨ht_ok ShortChildVerifier.gen pk, ho pk o, ShortOpeningTests.hqK e.2⟩) σ fun x m => ev_zero (y.2 _ x m)).2 y.1⟩
/-- Main statement: given the checks okAll and omOk, one bad event covers all circuit files. -/
theorem child_know {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.CellExtract.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.CellExtract.bun.ideal.Pr (fun ω => ¬ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → DownK pk T cap m pv (TowerProofs.CellExtract.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩).trans (TowerProofs.CellExtract.knowH (N := IndexedVerifierText.hf (text (SP pk))) (know_sound k o) (by norm_num) q P hQ)
  · have g := TowerProofs.CellExtract.bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
    cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨f, b, r⟩ := r _ y
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, b⟩, fun be => holds ShortChildVerifier.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩
#print axioms DecW.one
#print axioms know_sound
#print axioms child_know
end CompiledCircuits.ShortChildVerifier
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
/-- T = the bits of the decode of σ's own run -/
def DecKShort (c : Cfg) (D : Lg) (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := ∃ f, ShortChildVerifier.Got c.chid D σ f ∧ T = (ChildWeights.tabOf 12 c.chid [] ((ShortChildVerifier.RH c.chid).W f)).T
def AllKShort (pk : W4) (D : Lg) : Prop := ∀ {T cap find pv m p L}, ShortChildVerifier.checkAsk (ShortChildVerifier.SP pk) T cap find pv m p L = true → ShortChildVerifier.DownK pk T cap m pv D
variable {c : Cfg} {c0 ex : ByteArray} {p : Prog} {L : Lay} {gh g : Prog × Lay} {x : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
attribute [local irreducible] ShortChildVerifier.text ShortChildVerifier.checkAsk ShortChildVerifier.okAll ShortOmPolys.omOk ShortPolyTest.omOk checkPShort ShortChildVerifier.Got in
theorem kid_knowShort (k : c.checkCShort c0 ex p L gh x m g = true) (d : AllKShort c.chid D) (y w) (z : Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ex (encW y) w) : ∃ T, c.DecKShort D (w ∘ m.c) T ∧
    VOk (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs c.Au y (unitP c.cut L (fun _ => (c.tabShort QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) w) := by
  simp only [checkCShort, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, -⟩, -⟩ := k
  replace d := d k3
  obtain ⟨-, ab, f, ca, H⟩ := d.2 w z.1
  generalize List.map _ (ShortChildVerifier.pc _) = x at ab H
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have o := okPShort k; obtain ⟨n, k, -⟩ := partsPShort (fitInst h o c.chid QuadByteHash.p12) k
  simp only [List.cons.injEq, and_true] at n
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, ⟨b1, b2, rfl⟩, b3, b4⟩ := relL_sound (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ k z.1.1 z.1.2.1 z.1.2.2
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  refine ⟨_, ⟨f, ca, rfl⟩, _, _, rfl, b2.trans (congrArg decW z.2), ?_⟩
  rw [show c.Hs = _ from if_neg (by omega)]
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 b1) (inn_ofShort h n o b3 H)
#print axioms kid_knowShort
end CompiledCircuits.Cfg
