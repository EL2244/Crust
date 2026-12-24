import RecursiveGate.OneCallListInstance
import RecursiveGate.ChainEndCaseTests
/-! On the tested log the end can list no table but the listed ones, and the children decode to the listed tables. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
theorem Rg.only {R : Rg} {T : Rd} {B} {X Y : Nm → Asg} (k : R.Ok) (l : ¬ sig.Col B) {a x : ℕ × Asg} (g : R.Gd T B X a.1 a.2)
    (h : Relation.ReflTransGen (fun a b => ∃ y ∈ T.kd a.1 a.2, b = (y.id, T.nar y.id (Y y)) ∧ R.Acc B y ∧ R.Named B y (Y y)) a x) : R.Gd T B X x.1 x.2 ∧ (x = a ∨ ∃ y, x = (y.id, T.nar y.id (X y))) := by
  induction h with
  | refl => exact ⟨g, .inl rfl⟩
  | @tail b _ _ s i => obtain ⟨y, m, rfl, c, d⟩ := s; obtain ⟨b, w⟩ := b; obtain ⟨⟨-, -, p, q⟩, -⟩ := i; rw [d.one l k (p y m c)]; exact ⟨q y m c, .inr ⟨y, rfl⟩⟩
variable (g : Gt) (n : ℕ) (F : ℕ → Fil)
def Gt.nr (i : ℕ) (v : Asg) : Asg := if g.wd i then LedgerRules.BackendDecider.CarryBlocks.rdW (g.xb i) (g.ct i) v else v
/-- the listed tables, each under every id whose reading shows that id -/
def onFile : List (ℕ × Asg) := (range n).flatMap fun j => (g.R.ids.map fun i => (i, g.nr i (obW g.R F j).w)).filter fun x => (x.2 173).toNat = x.1
variable {g n F} {E : Array Cx} {find : UInt64 → ℕ} {ix : K → ℕ}
attribute [local irreducible] shOf nodeOk txt _root_.GenericNodeText.kd _root_.GenericNodeText.hd slots LedgerRules.BackendDecider.CarryBlocks.rdW CompiledCircuits.tableC CompiledCircuits.glueC instOk honJ name RootCheck.calls Obj.nm Obj.pre Obj.m RootCheck.head walkX forR Calls inE Gt.V vrA treeW asg xof cF Rg.Named Rg.Acc in
/-- the proof of forW_loc, keeping the tables -/
theorem only_file (t : g.ok = true) (h : forW g n F E find (ix · % n) = true) {r o one many blk a ws j} (q : rootW g n F r o one many blk a ws j = true) {Ex l} : let Cs := Calls (treeW g.R F) E find
    g.Lists Ex (WB realC Cs) (name (xof realC) g.R g.V (F j).e o r one many blk a ws) l → l ⊆ onFile g n F := by
  intro Cs; replace h : forR g n F E find (ix · % n) g.R = true := by simp only [forW, memo_eq] at h; exact h
  simp only [forR, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at h
  obtain ⟨⟨np, i⟩, h⟩ := h; obtain ⟨p, z, e1, e2, e3, e4⟩ := of_decide_eq_true q; have k := (Gt.sp t).1; replace h := fun j u => hon_j (okR_ok k) np (h j u)
  have b : ∀ {c w u}, On (Blk c w) u → u ∈ blkC c w := fun ⟨_, _, _, j, l, p, q⟩ => mem_filterMap.2 ⟨j, mem_range.2 l, (if_pos p).trans (congrArg some q.symm)⟩
  obtain ⟨q1, -, q2, q3, -⟩ := inst (Cl := Cs) (mem := fun u => inE E find (ofCu u)) (cap := g.cap) (c := cF) (fun u h => cu_of u ▸ inE_ok h) (Gt.reads (fun _ _ => True) t) rfl (fun i w e m => m.imp_right fun m u v => b (m u v)) (slots_g t)
    (congrArg _ cF_eq) (fun _ _ => by rw [cF_eq]) hon_nc (hon_np (k := uD g.R.key) np) i (fun j u => ⟨have ⟨s, m, e, _⟩ := Gt.row t (h j u).1; (show s.id = (obW g.R F j).id from e) ▸ ⟨(fine k m).1, fineA k m _⟩, (h j u).2, trivial⟩) j p
  obtain ⟨u, -⟩ := name_eq (h := xof cF) (V := g.V) (x := obW g.R F j) e1 e2 e3 e4; obtain ⟨c, -⟩ := nm_cg (R := g.R) (h := xof cF) (X := g.X) (x := obW g.R F j) (va_eq z _)
  rw [c, ← u, cF_eq] at q1 q2
  rintro ⟨v, Y, L, -, ⟨w, -⟩, -, m⟩ x y; cases (w _).1 q2; have s := (m x y).1
  have f : ∀ k < n, x.2 = g.nr x.1 (obW g.R F k).w → x ∈ onFile g n F := fun k u e => mem_flatMap.2 ⟨k, mem_range.2 u, mem_filter.2 ⟨mem_map.2 ⟨_, s.2.1, Prod.ext rfl e.symm⟩, decide_eq_true s.2.2.2.1⟩⟩
  have z' : g.nr (F j).id (obW g.R F j).w = (obW g.R F j).w := if_neg (Bool.eq_false_iff.1 z)
  obtain rfl | ⟨y, rfl⟩ := (Rg.only (T := g.rd fun _ _ => True) (a := (_, _)) (okR_ok k) hon_nc ((congrArg₂ _ q1.symm z').mp q3) s.1).2
  exacts [f j p (z'.symm.trans (congrArg (g.nr · _) q1.symm)), f _ (Nat.mod_lt _ (by omega)) rfl]
#print axioms only_file
end RecursiveGate
namespace CompiledCircuits.HistoryLog
open TowerField TowerProofs TowerProofs.ChildLayoutSteps CompiledCircuits.MaskedVerifierText RecursiveGate LedgerRules.ChainCircuits List
open CompiledCircuits.HiddenChild hiding In
variable {E : Array Cx} {find : UInt64 → ℕ} {pk : W4} {σ : ℕ → K}
theorem one_dec {t p a D cl} (H : Lst E find D cl) (h : oneB E find pk t p = true) (b : bndX t.sp p.c.reverse ⊆ a) (o : HiddenVerifierText.On σ a) :
    DecU [HiddenFolds.s1, HiddenFolds.s2] HiddenFolds.s0 64 8 54 ((rts (hf t) (p.c.map zc)).mapIdx ((hf t).fmt.tab D ())) ((pc t).map σ, ChildOpening.recOf σ (rounds t.sp [])) (lift p.e fun i => HonestCodewords.eu (tw (sy p.e p.S i))) := by
  simp only [oneB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, forall_mem_append] at h
  obtain ⟨⟨⟨⟨-, u, v⟩, m⟩, d⟩, -⟩ := h; replace o : HiddenVerifierText.On σ _ := fun e m => o e (b m)
  have g : Ag σ _ ((rounds t.sp []).drop 370) := fun x m c n => look_eq o (v c (mem_flatMap.2 ⟨x, m, n⟩))
  rw [map_congr_left fun c n => look_eq o (u c n), ChildOpening.recOf, cvX_eq (r := HiddenChild.sl ..) fun x m => g x (mem_of_mem_drop (mem_of_mem_take m))]
  erw [rcX_eq _ [_] _ fun x m => g x (mem_of_mem_drop m)]; exact decB_ok H d m
attribute [local irreducible] text MaskedVerifierText.go ChildOpening.recOf DecU TX lift in
/-- what the end decodes is a listed table -/
theorem dec_file {P F G f} (h : allB E find pk P = true) (s : Same (Calls F E find) G) (d : Got pk G σ f) : ∃ p ∈ P, (ChildWeights.tabOf 14 pk [] ((RH pk).W f)).T = TX p.e p.S := by
  obtain ⟨tr, a, n, o, d⟩ := d; obtain ⟨l, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨cl, H⟩ := lst_of s l
  simp only [allT, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, all_eq_true, any_eq_true] at h
  obtain ⟨p, m, r, b⟩ := run_listed H h.1.1 h.1.2 (fun p m => by have := h.2 p m; simp only [oneB, Bool.and_eq_true] at this; exact this.1.1.1.1) n
  exact ⟨p, m, by rw [d.one (by rw [DecW, Fmt.tabs, r]; exact one_dec H (h.2 p m) b o), tab_eq]⟩
#print axioms dec_file
end CompiledCircuits.HistoryLog
namespace CompiledCircuits.ServiceLog
open TowerField TowerProofs TowerProofs.CellExtract CompiledCircuits.IndexedVerifierText RecursiveGate LedgerRules.ChainCircuits List
open CompiledCircuits.ServiceTables hiding In
variable {E : Array Cx} {find : UInt64 → ℕ} {pk : W4} {σ : ℕ → K}
theorem one_dec {t p a D cl} (H : Lst E find D cl) (h : oneB E find pk t p = true) (b : bndX t.sp p.c.reverse ⊆ a) (o : HiddenVerifierText.On σ a) :
    DecU [AgreeCount.u1, AgreeCount.s2] AgreeCount.u0 64 6 54 ((rts (hf t) (p.c.map zc)).mapIdx ((hf t).fmt.tab D ())) ((pc t).map σ, ServiceOpening.recOf σ (rounds t.sp [])) (lift p.e fun i => HonestCodewords.eu (tw (sy p.e p.S i))) := by
  simp only [oneB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, forall_mem_append] at h
  obtain ⟨⟨⟨⟨-, u, v⟩, m⟩, d⟩, -⟩ := h; replace o : HiddenVerifierText.On σ _ := fun e m => o e (b m)
  have g : Ag σ _ ((rounds t.sp []).drop 345) := fun x m c n => look_eq o (v c (mem_flatMap.2 ⟨x, m, n⟩))
  rw [map_congr_left fun c n => look_eq o (u c n), ServiceOpening.recOf, cvX_eq (r := ServiceTables.sl ..) fun x m => g x (mem_of_mem_drop (mem_of_mem_take m))]
  erw [rcX_eq _ [_] _ fun x m => g x (mem_of_mem_drop m)]; exact decB_ok H d m
attribute [local irreducible] text IndexedVerifierText.go ServiceOpening.recOf DecU TX lift in
/-- what the end decodes is a listed table -/
theorem dec_file {P F G f} (h : allB E find pk P = true) (s : Same (Calls F E find) G) (d : Got pk G σ f) : ∃ p ∈ P, (ChildRows.tabOf 12 pk [] ((RH pk).W f)).T = TX p.e p.S := by
  obtain ⟨tr, a, n, o, d⟩ := d; obtain ⟨l, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨cl, H⟩ := lst_of s l
  simp only [allT, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, all_eq_true, any_eq_true] at h
  obtain ⟨p, m, r, b⟩ := run_listed H h.1.1 h.1.2 (fun p m => by have := h.2 p m; simp only [oneB, Bool.and_eq_true] at this; exact this.1.1.1.1) n
  exact ⟨p, m, by rw [d.one (by rw [DecW, Fmt.tabs, r]; exact one_dec H (h.2 p m) b o), tab_eq]⟩
#print axioms dec_file
end CompiledCircuits.ServiceLog
