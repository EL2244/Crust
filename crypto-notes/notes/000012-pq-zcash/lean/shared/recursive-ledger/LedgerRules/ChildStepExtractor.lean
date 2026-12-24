import LedgerRules.TextFollowsOracle
import LedgerRules.ChildSchedule
/-! The step with its extractor: the table is the backward erasure decode of the witness's own run. -/
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildWeights
open TowerProofs.HiddenFolds (s0 s1 s2)
open CompiledCircuits.MaskedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4)
/-- f is decoded from the trees U with the port words, fold coins and last message that the words σ hold -/
def DecW (σ : ℕ → K) (U : List (TowerProofs.Tab (List K))) (f : ℕ → FF) : Prop := let t := text (SP pk); MaskedVerifierText.DecU [s1, s2] s0 64 8 54 U ((pc t).map σ, ChildOpening.recOf σ (rounds t.sp [])) f
/-- .. from the logged trees of an accepted run whose words are those of σ -/
def Got (D : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell)) (σ : ℕ → K) (f : ℕ → FF) : Prop := let t := text (SP pk)
  ∃ tr a, (MaskedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.ChildLayoutSteps.norm (MaskedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a ∧ DecW pk σ ((MaskedVerifierText.hf t).fmt.tabs (· ∈ D) () tr) f
def DownK (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (pv : List ℕ) (D : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := let B := TowerProofs.ChildLayoutSteps.prim (· ∈ D); (∀ z y y', B (z, y) → B (z, y') → y = y') ∧
  ∀ w, Tb (Hy B) T cap w → let x := (pc (text (SP pk))).map (w ∘ m.c); pv.map w = shown (SP pk) (w ∘ m.c) ∧ (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    ∃ f, Got pk D (w ∘ m.c) f ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 14 pk x ((RH pk).W f)).Holds)
variable {pk}
/-- no list: one output -/
theorem DecW.one {σ U f g} (a : DecW pk σ U f) (b : DecW pk σ U g) : f = g := MaskedVerifierText.DecU.one 64 8 54 HiddenFolds.hcChild HiddenFolds.mca_hcChild a b
variable (k : okAll (chid pk) = true) (o : OmPolyForm.omOk (SP pk) = true)
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk ChildOpening.recOf
include k o
/-- no hash in it: every round errs at most 2^-160 -/
theorem know_sound : MaskedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => ∃ f, DecW pk σ U f ∧ (RH pk).Rows ((pc (text (SP pk))).map σ) ((RH pk).W f)) (1 / 2 ^ 160) :=
  have e := Bool.and_eq_true_iff.1 k
  MaskedVerifierText.link (by positivity) (mi8 k) (φ := fun σ x => x = ((pc (text (SP pk))).map σ, ChildOpening.recOf σ (rounds (text (SP pk)).sp []))) (Φ := fun U w => ∃ f, MaskedVerifierText.DecU [s1, s2] s0 64 8 54 U w f ∧ (RH pk).Rows w.1 ((RH pk).W f))
    (fun _ _ x σ y => by obtain ⟨_, rfl, b⟩ := x σ y.1 y.2; exact b) _ _ _ _ _ _ fun σ _ y => ⟨MaskedVerifierText.VH_know 64 8 54 (num HiddenChild.gen (.inr rfl)) ⟨rfl, rfl, (by decide : 14 ≤ 20)⟩ HiddenFolds.hcChild HiddenFolds.mca_hcChild,
      (followsK (num HiddenChild.gen (.inr rfl)) e.1 (fun ρ => ⟨ht_ok HiddenChild.gen pk, ho pk o, ChildOpening.hqK e.2⟩) σ fun x m => ev_zero (y.2 _ x m)).2 y.1⟩
/-- End: one event for all files, no coding premise -/
theorem child_know {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → DownK pk T cap m pv (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩).trans (TowerProofs.ChildLayoutSteps.knowH (N := MaskedVerifierText.hf (text (SP pk))) (know_sound k o) (by norm_num) q P hQ)
  · have g := TowerProofs.ChildLayoutSteps.bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
    cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨f, b, r⟩ := r _ y
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, b⟩, fun be => holds HiddenChild.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩
#print axioms DecW.one
#print axioms know_sound
#print axioms child_know
end CompiledCircuits.HiddenChild
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
/-- T = the bits of the decode of σ's own run -/
def DecK (c : Cfg) (D : Lg) (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := ∃ f, HiddenChild.Got c.chid D σ f ∧ T = (ChildWeights.tabOf 14 c.chid [] ((HiddenChild.RH c.chid).W f)).T
def AllK (pk : W4) (D : Lg) : Prop := ∀ {T cap find pv m p L}, HiddenChild.checkAsk (HiddenChild.SP pk) T cap find pv m p L = true → HiddenChild.DownK pk T cap m pv D
variable {c : Cfg} {c0 ex : ByteArray} {p : Prog} {L : Lay} {gh g : Prog × Lay} {x : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk checkP HiddenChild.Got in
theorem kid_know (k : c.checkC c0 ex p L gh x m g = true) (d : AllK c.chid D) (y w) (z : Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ex (encW y) w) : ∃ T, c.DecK D (w ∘ m.c) T ∧
    VOk (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs c.Au y (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) w) := by
  simp only [checkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, -⟩, -⟩ := k
  replace d := d k3
  obtain ⟨-, ab, f, ca, H⟩ := d.2 w z.1
  generalize List.map _ (HiddenChild.pc _) = x at ab H
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have o := okP k; obtain ⟨n, k, -⟩ := partsP (fitInst h o c.chid QuadByteHash.p12) k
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
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 b1) (inn_of h n o b3 H)
/-- sched_kid, each V assignment with the decode of its run -/
theorem sched_know {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true) (o : CompiledPolyTest.omOk (HiddenChild.SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; ¬ ∀ (cs : ℕ → Cfg) h (fs : ℕ → Fl), (cs 0).chid = pk → (∀ t, (fs t).okV (cs t) = true ∧ (fs t).okS (cs t) = true) →
      EndS (cs := cs) h fs D fun t w r => ∃ T, (cs t).DecK D (w ∘ (fs t).m.c) T ∧ r = ((cs t).tab QuadByteHash.p12 (fun i => ev w ((fs t).gh.2.var i)) T).rows) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun d _ h _ e t => endS h (fun n => (t n).2) fun n y w z =>
    have ⟨T, a, b⟩ := kid_know (next_el h n).2.1 (t n).1 (((next_el h n).2.2.2.2.2.2.1.trans e).symm ▸ d) y w z; ⟨_, ⟨T, a, rfl⟩, b⟩).trans (HiddenChild.child_know k ((CompiledPolyTest.omOk_eq _).symm.trans o) q A hQ)
#print axioms kid_know
#print axioms sched_know
end CompiledCircuits.Cfg
