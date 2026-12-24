import ServiceChild.WitnessDecode
import ListChild.ServiceJoinStepBelow
import ListChild.WitnessRunUniqueness
import LedgerRules.ConfigEventAll
import LedgerRules.UniqueRun
/-! hv with the decode of the witness's own run; one table a witness, for both children. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.AgreeCount CompiledCircuits.IndexedVerifierText LedgerRules.ChainCircuits.CachedHistory
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
def DecJK (c : Cfg) (D : Lg) (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := ∃ f, HiddenChildVerifier.Got c.chid D σ f ∧ T = (ChildRowRelation.tabOf 12 c.chid [] ((HiddenChildVerifier.RH c.chid).W f)).T
def AllJK (pk : W4) (D : Lg) : Prop := ∀ {T cap find pv m p L}, HiddenChildVerifier.checkAsk (HiddenChildVerifier.SP pk) T cap find pv m p L = true → HiddenChildVerifier.DownK pk T cap m pv D
variable (b cap L D m) in
open RowChecker Leaf in
def DownJK (R : Rel Ck) : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → ∃ T, c.DecJK D (w ∘ m.c) T ∧ ChainsJ (oj h) (R.port (LedgerRules.ChainCircuits.val (oj h)) (wit L decW w)) (c.tabJ T)
attribute [local irreducible] HiddenChildVerifier.text HiddenChildVerifier.checkAsk HiddenChildVerifier.okAll BinaryPolyCompare.omOk BinaryPolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL HiddenChildVerifier.Got HiddenChild.Got
omit h in
theorem ChainsJ.tab {o q} {t u : ChildRowRelation.Tab} (r : t.R = u.R) (e : t.T = u.T) (a : ChainsJ o q t) : ChainsJ o q u := by
  obtain ⟨_, _, _, _, _⟩ := t; obtain ⟨_, _, _, _, _⟩ := u; cases r; cases e; exact a
theorem j_know {R : Rel Ck} (hN : R.Natural) (k : c.checkJ R b cap j p L gh m g = true) (d : AllJK c.chid D) : DownJK b cap L m D h R := fun w z1 z2 z3 => by
  simp only [checkJ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨⟨k, kc⟩, k3⟩, sv⟩, -⟩, -⟩ := k
  have d := d k3
  obtain ⟨-, ab, f, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  generalize List.map _ (HiddenChildVerifier.pc _) = x at ab H
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildRowRelation.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  exact ⟨_, ⟨f, ca, rfl⟩, (chainsJ_of h kc (t := ChildRowRelation.tabOf 12 c.chid x _) (σ := fun i => ev w (gh.2.var i)) ⟨rfl, rfl⟩ px b3 H :)⟩
/-- on the log of any cipher and adversary a witness has one decoded table -/
theorem dec_oneJ {γ σ T T'} {A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ} {ω} : let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; (c.DecK D σ T → c.DecK D σ T' → T = T') ∧ (c.DecJK D σ T → c.DecJK D σ T' → T = T') :=
  ⟨fun ⟨_, a, u⟩ ⟨_, b, v⟩ => by rw [u, v, HiddenChild.got_one a b], fun ⟨_, a, u⟩ ⟨_, b, v⟩ => by rw [u, v, HiddenChildVerifier.got_one a b]⟩
variable (pk : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
include q hQ
/-- the service child alone -/
theorem allJK : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkJ R b cap j p L gh m g = true → DownJK b cap L m (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have ρ : 0 ≤ BlakeCipher.ρ := (by norm_num [BlakeCipher.ρ]); (Ideal.Pr_mono _ fun _ => mt fun d c h e _ _ _ _ _ _ _ _ _ n k => by subst e; exact have u := Bool.and_eq_true_iff.1 k; j_know h n k (d ⟨(Bool.and_eq_true_iff.1 u.1).2, u.2⟩)).trans
    (pr_imp (p := HiddenChildVerifier.okAll (HiddenChildVerifier.chid pk) = true ∧ BinaryPolyTest.omOk (HiddenChildVerifier.SP pk) = true) (by positivity) fun y => HiddenChildVerifier.child_know y.1 ((BinaryPolyTest.omOk_eq _).symm.trans y.2) q A hQ)
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.allJK
#print axioms CompiledCircuits.Cfg.j_know
#print axioms CompiledCircuits.Cfg.dec_oneJ
