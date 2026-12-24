import RecursiveNode.LocalEnds
import ServiceChild.ServiceJoin
/-! The bridge: on a good log G each object with a child has one table, decoded from G; with its calls the object is of the local kind. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (G : Lg) (D : Cs W4)
def Con : Prop := ∀ z y y', TowerProofs.ChildLayoutSteps.prim (· ∈ G) (z, y) → TowerProofs.ChildLayoutSteps.prim (· ∈ G) (z, y') → y = y'
/-- the good event for the history child: all checked files at once -/
def AllQ : Prop := ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkQ R b cap j p L gh m g = true → DownQ b cap L gh G h R
abbrev OnG (x : Ob) : Prop := x.Sat (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G)))
def AllS : Prop := ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkSv R b cap j p L gh m g = true → DownSv b cap L gh G h R
/-- the good event of the log: all files and dials under the chain id pk -/
def Both (pk : W4) (G : Lg) : Prop := Con G ∧ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → c.AllQ h G ∧ c.AllS h G
/-- a table for each child (true = service), file and assignment -/
abbrev Tbs := Bool → Cfg → Rel Ck → Ob → Lay → Prog × Lay → ℕ → ℕ → UInt64
variable (tb : Tbs)
abbrev rowsQ (R : Rel Ck) (x : Ob) (L : Lay) (gh : Prog × Lay) := (c.tab QuadByteHash.p12 (fun i => ev x.2 (gh.2.var i)) (tb false c R x L gh)).rows
/-- the tables are decoded from G and meet the children's relations -/
def Tabs (pk : W4) (G : Lg) (tb : Tbs) : Prop := Con G ∧ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) (x : Ob) L gh j p m g, R.Natural → OnG G x → let μ := ev x.2 (gh.2.var 247); let u := wit L decW x.2
  (c.checkQ R x.1.b x.1.cap j p L gh m g = true → c.DecC G μ (tb false c R x L gh) ∧ c.cut.inn (c.IQ h).o (R.port (val (c.IQ h).o) u) (c.rowsQ tb R x L gh)) ∧
  (c.checkSv R x.1.b x.1.cap j p L gh m g = true → c.DecSv G μ (tb true c R x L gh) ∧ Chains (ox h) (R.port (val (ox h)) u) (c.tabSv (tb true c R x L gh)))
/-- x is filled on G, file R is checked on it, D holds the calls of its table -/
def Kq (o : LedgerRules.Ops W4) (R : Rel Ck) (x : Ob) (p : Prog) (L : Lay) : Prop := OnG G x ∧ ∃ j gh m g, c.checkQ R x.1.b x.1.cap j p L gh m g = true ∧ rowsC o 13 (c.rowsQ tb R x L gh) ⊆ D
def Ks (x : Ob) (p : Prog) (L : Lay) : Prop := OnG G x ∧ ∃ j gh m g, c.checkSv (hR true) x.1.b x.1.cap j p L gh m g = true ∧ c.rtS h ((c.tabSv (tb true c (hR true) x L gh)).calls (ox h)) ⊆ D
def PayJ (y : O2) : Prop := ∃ p L, c.Kq G D tb (c.IQ h).o c.cut.R y.1 p L ∧ (p.port.map (·.2)).take 4 = y.1.1.F.take 4 ∧ let i := c.cut.inp (wit L decW y.1.2); y.2.2 = [.baseStep (.v i.1 i.2)]
def BtJ (x : Ob) : Prop := ∃ (sv : Bool) (p : Prog) (L : Lay), (if sv then c.Ks h G D tb else c.Kq G D tb (c.IQ h).x.o (hR false)) x p L ∧ Bot x (c.IQ h).x D c.P c.Eb sv ((p.port.map (·.2)).take 4) (wit L decW x.2)
variable {c h G D tb}
theorem Con.fill (k : Con G) {x} (s : OnG G x) : FrameRows.Fill x := let ⟨f, a, b⟩ := hy_fun k
  ⟨_, f, fun t lf n => by funext k p q; exact (real_graph _ _ _ _ _ _ _ (b _ _ _ _ _ fun s => n.elim (· s.1) fun e => absurd (e ▸ s.2) (by decide))).symm, a, s⟩
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem Both.tabs {pk} (b : Both pk G) : ∃ tb, Tabs pk G tb := by
  choose! q u using fun (c : Cfg) (R : Rel Ck) (x : Ob) L gh (z : c.ts = 1 ∧ c.chid = pk ∧ R.Natural ∧ OnG G x ∧ ∃ j p m g, c.checkQ R x.1.b x.1.cap j p L gh m g = true) =>
    z.2.2.2.2.elim fun _ ⟨_, _, _, k⟩ => (b.2 c z.1 z.2.1).1 _ _ _ _ _ _ _ _ _ z.2.2.1 k _ z.2.2.2.1.1 z.2.2.2.1.2.1 z.2.2.2.1.2.2
  choose! s v using fun (c : Cfg) (R : Rel Ck) (x : Ob) L gh (z : c.ts = 1 ∧ c.chid = pk ∧ R.Natural ∧ OnG G x ∧ ∃ j p m g, c.checkSv R x.1.b x.1.cap j p L gh m g = true) =>
    z.2.2.2.2.elim fun _ ⟨_, _, _, k⟩ => (b.2 c z.1 z.2.1).2 _ _ _ _ _ _ _ _ _ z.2.2.1 k _ z.2.2.2.1.1 z.2.2.2.1.2.1 z.2.2.2.1.2.2
  exact ⟨fun | false => q | true => s, b.1, fun c h e R x L gh j p m g n o => ⟨fun k => (u c R x L gh ⟨h, e, n, o, _, _, _, _, k⟩).imp_right (·.2), fun k => v c R x L gh ⟨h, e, n, o, _, _, _, _, k⟩⟩⟩
theorem Chains.kid {o : LedgerRules.Ops W4} {P u t} (a : Chains o ((hR true).port (val o) u) t) (r : rt o ChildRows.KA0 (t.calls o) ⊆ D) : CachedHistory.Kid o P true 13 D (u.w 0) ((range 8).map (frow u)) true :=
  fun y m b => ⟨_, ((a _ _ rfl rfl _ (Subset.refl _) y m b).rt .top).mono r⟩
/-- the table of the service child, for one file -/
theorem tabS_of {b cap j p L gh m g} (d : c.AllS h G) (k : c.checkSv (hR true) b cap j p L gh m g = true) : ∃ tb : Asg → ℕ → ℕ → UInt64, ∀ w, w 168 = 1#64 → (∀ i < cap, Leaf.BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk w i)) → (glueC b).Sat w → let u := wit L decW w
    c.DecSv G (ev w (gh.2.var 247)) (tb w) ∧ ∀ D, c.rtS h ((c.tabSv (tb w)).calls (ox h)) ⊆ D → CachedHistory.Kid (ox h) c.P true 13 D (u.w 0) ((range 8).map (frow u)) true := by
  choose! tb t using d _ _ _ _ _ _ _ _ _ (h_nat true) k
  exact ⟨tb, fun w a b e => (t w a b e).imp_right fun y _ => y.kid⟩
variable {pk} (t : Tabs pk G tb) (e : c.chid = pk) (tw : c.two = 0)
include t e tw
theorem PayJ.loc {y} (f : Fk y) : c.PayJ h G D tb y → c.PayL h D y := fun ⟨p, L, ⟨o, _, _, _, _, k, u⟩, a, r⟩ => by
  have s := t.1.fill o; have i := ((t.2 c h e c.cut.R _ _ _ _ _ _ _ (cutQuad_ok (o := (c.IQ h).o) c.vt_nat).natural o).1 k).2
  obtain ⟨e1, e2, e3, _, _, _, b⟩ := CkQ.cut tw ⟨_, _, _, _, k⟩
  refine ⟨s, p, L, ⟨_, _, _, _, k⟩, a, r, ?_⟩
  replace i := e3 _ _ _ i; generalize c.rowsQ .. = rs at i u
  rw [e1] at b i; rw [e2]
  exact (s.pay (I := c.IQ h) (D := D) (sg := fun _ _ => true) (lk := fun _ _ => true) (rr := fun _ _ => true) (a := 0) (alg := 1) (s.frm f.1 f.2.1) c.vt_nat b a).2 rs i u
theorem BtJ.loc {x} : c.BtJ h G D tb x → c.BtL h D x
  | ⟨false, p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => ⟨t.1.fill o, false, p, L, ⟨_, _, _, _, k⟩, b, _, (inn_x ((CkQ.cut tw ⟨_, _, _, _, k⟩).2.2.1 _ _ _ ((t.2 c h e _ _ _ _ _ _ _ _ (h_nat false) o).1 k).2)).2 _ _ rfl rfl, rows_rt u⟩
  | ⟨true, p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => ⟨t.1.fill o, true, p, L, ⟨_, _, _, _, k⟩, b, ((t.2 c h e _ _ _ _ _ _ _ _ (h_nat true) o).2 k).2.kid (rt_rt u)⟩
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.Both.tabs
#print axioms CompiledCircuits.Cfg.BtJ.loc
