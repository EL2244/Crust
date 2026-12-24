import LedgerRules.RecursiveOnTower
import LedgerRules.ClosedEndStatements
/-! One image for the merging profile: the pin binds both circuit files, their expansions and leaf programs, batch, nodes, wraps and tag blocks; all tests read the same bytes. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (a : Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (pin : Rows.D) (p p' : Prog) (L L' : Lay) (gh : Prog × Lay) (gs : List (Prog × Lay)) (x x' : Adv)
def adM (j : ℕ) : AdF := plain { f j with ex := sec m (7 + 11 * j) }
def tagsM (J : Im) : Bool := (hw J.m 8 = c.net ∧ hw J.m 9 = c.branch) ∧ [0, 1, 2].map (fun j => SlotProgramsModel.dg (J.cv j).1 (J.cv j).2) = [c.cv DomainTagNumber.it, c.cv DomainTagNumber.sp, c.cv DomainTagNumber.an] ∧ [DomainTagNumber.it, DomainTagNumber.sp, DomainTagNumber.an].all (std c.cv) ∧ hw J.s 4 = c.P.lgE + 2
/-- The test: tower, tags, V with its child's verifier, S -/
def imageM : Bool := let J := MergeTowerImage.opn m
  (J.ok a (adM m f) aL pin && c.tagsM J) && (c.checkP (sec m 6) (sec m 7) p L gh x && c.check .s (sec m 17) (sec m 18) p' L' gs x')
def vM (b : Bool) : ByteArray := sec m (16 - (!b).toNat)
def eM (b : Bool) : ByteArray := sec m (6 + 11 * (!b).toNat)
def aM (b : Bool) : AdF := { f (!b).toNat with sh := (MergeTowerImage.opn m).sh (!b).toNat, ex := sec m (7 + 11 * (!b).toNat) }
theorem m_opn : (MergeTowerImage.opn m).m = m := rfl
variable {c m a f aL pin p p' L L' gh gs x x'}
theorem lfM (b : Bool) : ((MergeTowerImage.opn m).lf (adM m f) (!b).toNat).norm = leafOf (vM m b) (eM m b) (aM m f b) := rfl
theorem fitM {I : Inst} (F : c.Fit I) {J : Im} {u : SlotProgramsModel.UK} (g : c.tagsM J = true) (e : (u.hI, u.hS, u.hA, u.spd) = (J.cv 0, J.cv 1, J.cv 2, hw J.s 4)) : FitU I c.P u := by
  simp only [tagsM, List.map, List.all, List.cons.injEq, Bool.and_eq_true, decide_eq_true_eq, and_true] at g
  simp only [Prod.mk.injEq] at e
  rw [FitU, F.cv, e.1, e.2.1, e.2.2.1, e.2.2.2]; exact g.2
attribute [local irreducible] Im.ok Im.wrap Im.lf tagsM checkP leafOf checkM asked calls kc lanes Wits Cuts.runs Runs.stm Runs.calls Lf.Cell OP.run instQ slot Kids sec MergeTowerImage.opn ByteImages.hash unitP unit2 in
/-- The merging profile, end. TU.ladder (on t.OkW) bounds the failure of DownW, Down, DownB, DownP for one ideal primitive each; Kids is the child's step. -/
theorem imageM_end (h : c.ts = 1) (Kp) (o : c.imageM m a f aL pin p p' L L' gh gs x x' = true) : let I := c.instQ h c.chid Kp
    ByteImages.hash m = pin ∧ ∃ (k : c.ok = true) (t : TU) (z : (MergeTowerImage.opn m).Sound (adM m f) t), ∀ (M : Lim), M.two = true → ∀ Ln xs ch s pf (adv : ℕ → List W4 → LedgerRules.Bytes → Cuts W4),
      AcceptedO I.o c.P c.Hs (fun _ => (c.P, c.Hs)) (fun _ => M) Ln (fun n => checkM I.o (adv n) fun l ev => (wrapM (MergeTowerImage.opn m) pf l ev).run Rows.E) xs ch s → ∀ D, t.DownW D →
      let A := asked I.o (fun _ => c.P) (fun _ => M) xs ch; let w := fun q : ℕ × List W4 × LedgerRules.Bytes => wrapM (MergeTowerImage.opn m) pf ((adv q.1 q.2.1 q.2.2).runs.stm I.o) q.2.2
      (∀ q ∈ A, (w q).run Rows.E = true → (w q).Runs (BlakeCipher.prim t.π (· ∈ D)) true) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ m ∈ V, t.DecW D m ∧ ∃ q ∈ A, m.2.2 ∈ ((adv q.1 q.2.1 q.2.2).runs.stm I.o).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W => ∀ tb, c.Kids gh (vM m) (eM m) (aM m f) (lanes W) Kp tb →
        End (fitInst h k c.chid Kp) ch k true (.inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab Kp (fun i => ev w (gh.2.var i)) (tb w)).rows)) (sigs gs ·.2)
          (A.flatMap (fun q => (adv q.1 q.2.1 q.2.2).runs.calls I.o) ++ kc (calls t X)) (lanes W) := by
  intro I
  obtain ⟨o, k2⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨o, g⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨kv, ks⟩ := Bool.and_eq_true_iff.1 k2
  obtain ⟨e, t, z⟩ := Im.ok_all o
  have k : c.ok = true := by simp only [check, Bool.and_eq_true] at ks; exact ks.1.1.1.1
  have F := fitInst h k c.chid Kp
  refine ⟨m_opn m ▸ e, k, t, z, fun M two Ln xs ch s pf adv acc D d => ?_⟩
  intro A w top
  obtain ⟨V, x1, x2⟩ := nodeM (v := vM m) (c := eM m) (a := aM m f) (c.ok_P k) (slot F k) z c.au_nat (parts F ks).2.2.1 (fitM F g z.par.2.2.2)
    (fun b => (z.par.2.2.1 _ (by cases b <;> decide)).trans (lfM b)) (gives k) two acc d top
  refine ⟨V, x1, x2.mono fun _ _ y D1 d1 e1 => (y D1 d1 e1).imp fun _ y => ⟨y.1, fun D0 d0 e0 => (y.2 D0 d0 e0).imp fun W y => ⟨y.1, fun tb kid => ?_⟩⟩⟩
  exact y.2 _ fun y w q => reads_p (v := vM m) (e := eM m) (a := aM m f) kv k kid w q y
#print axioms imageM_end
end CompiledCircuits.Cfg
