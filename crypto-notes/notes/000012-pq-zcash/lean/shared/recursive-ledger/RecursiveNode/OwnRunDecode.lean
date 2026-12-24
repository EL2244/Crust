import RecursiveNode.LogBridge
import ServiceChild.WitnessDecode
/-! pay, hs, hv on the decode of the object's own run (no list, no choice of tables: dec_one). G = log of the history child, G' = log of the service child; one event and one bound each. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (G G' : Lg) (D : Cs W4)
def GoodQ (pk : W4) (G : Lg) : Prop := Con G ∧ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkQ R b cap j p L gh m g = true → DownQK b cap L gh m G h R
def GoodS (pk : W4) (G : Lg) : Prop := Con G ∧ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkSv R b cap j p L gh m g = true → DownSK b cap L m G h R
/-- x is filled on G, file R is checked on it, D holds the calls of its decode -/
def KqK (o : LedgerRules.Ops W4) (R : Rel Ck) (x : Ob) (p : Prog) (L : Lay) : Prop := OnG G x ∧ ∃ j gh m g, c.checkQ R x.1.b x.1.cap j p L gh m g = true ∧ ∀ T, c.DecK G (x.2 ∘ m.c) T → rowsC o 13 (c.tab QuadByteHash.p12 (fun i => ev x.2 (gh.2.var i)) T).rows ⊆ D
def KsK (x : Ob) (p : Prog) (L : Lay) : Prop := OnG G x ∧ ∃ j gh m g, c.checkSv (hR true) x.1.b x.1.cap j p L gh m g = true ∧ ∀ T, c.DecSK G (x.2 ∘ m.c) T → c.rtS h ((c.tabSv T).calls (ox h)) ⊆ D
def PayK (y : O2) : Prop := ∃ p L, c.KqK G D (c.IQ h).o c.cut.R y.1 p L ∧ (p.port.map (·.2)).take 4 = y.1.1.F.take 4 ∧ let i := c.cut.inp (wit L decW y.1.2); y.2.2 = [.baseStep (.v i.1 i.2)]
def HsK (x : Ob) : Prop := ∃ p L, c.KqK G D (c.IQ h).x.o (hR false) x p L ∧ Bot x (c.IQ h).x D c.P c.Eb false ((p.port.map (·.2)).take 4) (wit L decW x.2)
def HvK (x : Ob) : Prop := ∃ p L, c.KsK h G D x p L ∧ Bot x (c.IQ h).x D c.P c.Eb true ((p.port.map (·.2)).take 4) (wit L decW x.2)
def BtK (x : Ob) : Prop := c.HsK h G D x ∨ c.HvK h G' D x
variable {c h G G' D} {pk : W4} (t : GoodQ pk G) (t' : GoodS pk G') (e : c.chid = pk) (tw : c.two = 0)
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
include e tw
include t in
theorem PayK.loc {y} (f : Fk y) : c.PayK h G D y → c.PayL h D y := fun ⟨p, L, ⟨o, _, _, _, _, k, u⟩, a, r⟩ => by
  have s := t.1.fill o; obtain ⟨T, z, -, i⟩ := t.2 c h e c.cut.R _ _ _ _ _ _ _ _ (cutQuad_ok (o := (c.IQ h).o) c.vt_nat).natural k _ o.1 o.2.1 o.2.2; replace u := u T z
  obtain ⟨e1, e2, e3, _, _, _, b⟩ := CkQ.cut tw ⟨_, _, _, _, k⟩
  refine ⟨s, p, L, ⟨_, _, _, _, k⟩, a, r, ?_⟩
  replace i := e3 _ _ _ i; generalize ChildWeights.Tab.rows _ = rs at i u
  rw [e1] at b i; rw [e2]
  exact (s.pay (I := c.IQ h) (D := D) (sg := fun _ _ => true) (lk := fun _ _ => true) (rr := fun _ _ => true) (a := 0) (alg := 1) (s.frm f.1 f.2.1) c.vt_nat b a).2 rs i u
include t in
theorem HsK.loc {x} : c.HsK h G D x → c.BtL h D x := fun ⟨p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => have ⟨T, z, _, i⟩ := t.2 c h e _ _ _ _ _ _ _ _ _ (h_nat false) k _ o.1 o.2.1 o.2.2
  ⟨t.1.fill o, false, p, L, ⟨_, _, _, _, k⟩, b, _, (inn_x ((CkQ.cut tw ⟨_, _, _, _, k⟩).2.2.1 _ _ _ i)).2 _ _ rfl rfl, rows_rt (u T z)⟩
omit tw in
include t' in
theorem HvK.loc {x} : c.HvK h G' D x → c.BtL h D x := fun ⟨p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => have ⟨T, z, i⟩ := t'.2 c h e _ _ _ _ _ _ _ _ _ (h_nat true) k _ o.1 o.2.1 o.2.2
  ⟨t'.1.fill o, true, p, L, ⟨_, _, _, _, k⟩, b, i.kid (rt_rt (u T z))⟩
include t t' in
theorem BtK.loc {x} (b : c.BtK h G G' D x) : c.BtL h D x := b.elim (HsK.loc t e tw) (HvK.loc t' e)
omit e tw
variable (pk) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
theorem conK (ω) : Con (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) := fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by
  have g := TowerProofs.ChildLayoutSteps.bun.ideal.log_gr ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim
  cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
/-- the demand on D is met by one table's calls -/
theorem met {ω σ} (f : (ℕ → ℕ → UInt64) → Cs W4) : let G := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; (∃ T0, ∀ T, c.DecK G σ T → f T ⊆ f T0) ∧ ∃ T0, ∀ T, c.DecSK G σ T → f T ⊆ f T0 :=
  have z : ∀ {p : _ → Prop}, (∀ T T', p T → p T' → T = T') → ∃ T0, ∀ T, p T → f T ⊆ f T0 := fun {p} u => (em (∃ T, p T)).elim (fun ⟨T, a⟩ => ⟨T, fun _ b => u _ _ a b ▸ Subset.refl _⟩) fun n => ⟨fun _ _ => 0, fun T a => (n ⟨T, a⟩).elim⟩
  ⟨z fun _ _ => dec_one.1, z fun _ _ => dec_one.2⟩
include q hQ
theorem goodQ : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ GoodQ pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := (Ideal.Pr_mono _ fun ω => mt fun d => ⟨conK A ω, d⟩).trans (allQK pk q A hQ)
theorem goodS : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ GoodS pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := (Ideal.Pr_mono _ fun ω => mt fun d => ⟨conK A ω, d⟩).trans (allSK pk q A hQ)
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.PayK.loc
#print axioms CompiledCircuits.Cfg.BtK.loc
#print axioms CompiledCircuits.Cfg.met
#print axioms CompiledCircuits.Cfg.goodQ
#print axioms CompiledCircuits.Cfg.goodS
