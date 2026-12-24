import TwinCircuits.ChildPorts
import RecursiveGate.RareStep
/-! From a derivation (rows of the views, slots filled by id and root, tables for the children's statements) to the ledger model's premises. No header is hashed, no log is read. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (z : Fs) (r : ℕ → ℕ → ℕ) (sv : AdQ) (tb : ℕ → Asg → ℕ → ℕ → UInt64)
def RowsT (i : ℕ) (w : Asg) : Prop := if wide i then SatT RealLg (tabT z r i) (ob c z.b z.d.f true (i, w)) else Rows z.b z.d.xb i w
/-- T meets the history relation, the service relation, at the statement words σ -/
def HasQ (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := (∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tab QuadByteHash.p12 σ T).Holds
def HasS (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := ∃ X : ℕ → UInt64, (∀ i < 55, X i = ⟨σ (193 + i)⟩) ∧ ((∀ j < 8, X (11 + 6 * j) = 0 ∨ X (11 + 6 * j) = 1) → ChildRows.Tab.Holds ⟨4096, T, X, c.chid, QuadByteHash.p12⟩)
def His (i : ℕ) (w : Asg) (T : ℕ → ℕ → UInt64) : Prop := (i = 5 → HasQ c (w ∘ z.d.q.hm.c) T) ∧ (i = 1 → HasQ c (w ∘ z.e.h.hm.c) T) ∧ (i = 3 → HasS c (w ∘ sv.hm.c) T)
/-- four port words: 0 the application's root, 4 + 10 j the root of slot j -/
def rootP (x : ℕ × Asg) (o : ℕ) : Dg := dg ((pc (z.d.f x.1)).map x.2) o
def Fills (x : ℕ × Asg) (l : List (ℕ × Asg)) : Prop := ∀ j < (kids x.1).length, ∃ y ∈ l, y.1 ∈ (kids x.1).getD j [] ∧ rootP z x (4 + 10 * j) = rootP z y 0
def RL : List (ℕ × Asg) → Prop
  | [] => True
  | x :: l => Fills z x l ∧ RL l
/-- A derivation of the root y -/
def Der (l : List (ℕ × Asg)) (y : Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ RowsT c z r x.1 x.2) ∧ His c z sv x.1 x.2 (tb x.1 x.2)) ∧ RL z l ∧ ∃ x ∈ l, 4 < x.1 ∧ y = rootP z x 0
variable {c z r sv tb} {i : ℕ} {w : Asg} {p : Bool}
theorem RL.mem : ∀ {l x}, RL z l → x ∈ l → Fills z x l
  | _ :: _, _, k, .head _ => fun j m => (k.1 j m).imp fun _ y => ⟨.tail _ y.1, y.2⟩
  | _ :: _, _, k, .tail _ u => fun j m => (RL.mem k.2 u j m).imp fun _ y => ⟨.tail _ y.1, y.2⟩
theorem RowsT.rows (q : RowsT c z r i w) (n : wide i = false) : Rows z.b z.d.xb i w := (if_neg (by simp [n])).mp q
theorem dg_at {α} {a : Dg} {f : α → Dg} {g : α → List K} {l : List α} {j x} (h : ∀ x, (g x).length = 6) (e : l[j]? = some x) : dg (a.l ++ l.flatMap fun o => (f o).l ++ g o) (4 + 10 * j) = f x := by
  obtain ⟨q, e⟩ := RecursiveGate.RareEvents.flat_at (f := fun o => (f o).l ++ g o) (c := 10) [] l j x (fun y _ => by rw [length_append, h]; rfl) e
  have : ∀ l : List K, dg (a.l ++ l) (4 + 10 * j) = dg (l.drop (10 * j)) 0 := fun l => by simp only [dg, D.l, cons_append, nil_append, getD_eq_getElem?_getD, getElem?_drop, Nat.add_comm 4, Nat.add_right_comm _ 4, getElem?_cons_succ, Nat.zero_add, Nat.add_zero]
  rw [this, ← append_nil (flatMap ..), e]; rfl
attribute [local irreducible] CompiledCircuits.check FrameRows.check checkK wideC tabT hsT cacOk relQ appOk rowsOk glueC kA kT trap in
theorem frameV (t : oneT c z r i = true) (q : RowsT c z r i w) : let x := ob c z.b z.d.f p (i, w); (4 < i → Frm x (kn i)) ∧ (i < 5 → FrameRows.check (fr c i) (z.b i) (cap i) (z.d.f i).1 (z.d.f i).2 = true) ∧
    rootP z (i, w) 0 = d4 (x.σ 0) 300 ∧ ∀ j < (kids i).length, rootP z (i, w) (4 + 10 * j) = d4 (x.σ (1000 * j + 1000)) 6 := by
  intro x; have l : 16 < hn i := by unfold hn; split; exacts [S.ok.1.1, S.ok.1.2]
  have k : ∀ {g : ℕ → Dg}, x.1.F.map w = (d4 (x.σ 0) 300).l ++ x.1.g.ks.flatMap (fun o => (d4 (x.σ o) 6).l ++ (g o).l ++ [x.σ o 0, x.σ o 1]) → rootP z (i, w) 0 = d4 (x.σ 0) 300 ∧ ∀ j < (kids i).length, rootP z (i, w) (4 + 10 * j) = d4 (x.σ (1000 * j + 1000)) 6 := fun e =>
    ⟨congrArg (dg · 0) e, fun j m => (congrArg (dg · _) (e.trans (by simp only [append_assoc]; rfl))).trans (dg_at (f := fun o => d4 (x.σ o) 6) (fun _ => rfl) (by simp [x, ob, fr, FrameRows.Cfg.ks, FrameRows.Cfg.kids, m]))⟩
  unfold oneT at t; cases n : wide i <;> simp only [n, Bool.false_eq_true, ite_true, ite_false] at t <;> replace t := (Bool.and_eq_true_iff.1 t).1
  · have s := (q.rows n).sat (c := c) (f := z.d.f) (p := p) n; unfold frOk at t; split at t
    · exact ⟨by omega, fun _ => t, k (FrameRows.fr real_graph s t).2.2⟩
    · have f := frm real_graph s t l; exact ⟨fun _ => f, by omega, k f.2.2⟩
  · have f := (frmW (x := x) real_graph ((if_pos n).mp q) t l).1; exact ⟨fun _ => f, fun _ => by simp only [wide, decide_eq_true_eq] at n; omega, k f.2.2⟩
section
variable {I : Inst} (cv : c.cv = I.cv) {D : List (Call W4)} (nc : NC I.o.H (zero I.o) D) {sg lk rr : W4 → W4 → Bool} {T : ℕ → ℕ → UInt64} (g8 : c.G.port.length = 8)
include cv nc g8
attribute [local irreducible] CompiledCircuits.check Rel.checkCL Rel.checkC Rel.checkD frOk wideC tabT words rowsOk glueC kA kT trap HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk wSt calP FrameRows.Frm in
theorem appT (two : c.two = 0) (ts : c.ts = 1) (m : i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19]) (t : oneT c z r i = true) (q : RowsT c z r i w) (k : calP c z.d I.o T i w ⊆ D) (h : ∀ σ ∈ sgs c z.d i w, ∀ y, c.Ver σ y → sg y.1 y.2 = true) :
    App2 I c.P (CachedHistory.outQuad c.P true c.dQuad c.m) sg lk rr c.d 1 (ob c z.b z.d.f true (i, w)) (stP c z.d I.o i w) ∧ (i = 5 → c.cut.inn I.o (c.cut.R.port (val I.o) (wit z.d.q.p.2 decW w)) (rowsT c z.d.q T w) →
      CachedHistory.Kid I.o c.P true c.dQuad D (pin c z.d w).2.hr ((pin c z.d w).2.hist.take c.m) false) := by
  have f := (frameV (p := true) t q).1 (by simp only [mem_cons, not_mem_nil, or_false] at m; omega)
  have s := fun n => (q.rows n).sat (c := c) (f := z.d.f) (p := true) n; have s' := fun n => (if_pos n).mp q; have F := f; unfold FrameRows.Frm at F; replace F := F.2.2
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [oneT, wide, appOk, wideT, relQ, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, or_true, true_or, and_true, and_false, false_and, and_self, le_refl, lt_self_iff_false] at t
  · rw [(cut_eq two ts).1] at t ⊢; rw [(cut_eq two ts).2]; have z := pay_app2 (sg := sg) (lk := lk) (rr := rr) (d := c.d) (alg := 1) real_graph (s rfl) f c.vt_nat t.2.1.1.1.2 t.2.1.2
    exact ⟨z.1, fun _ u => z.2 _ _ u fun _ q => k (by unfold calP; exact mem_append_right _ q)⟩
  · obtain ⟨rs, e, y⟩ := mg_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mg_nat _) t.2.1)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · obtain ⟨rs, e, y⟩ := mv_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mv_nat _ _) t.2.1)
    rw [map_take] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := []) nofun).2
    rw [show map _ (z.d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e
    exact ⟨one (cons.inj e).1 fun _ _ => (g_ok u nofun).1 (rows_sg cv nc g8 (s rfl) t.2.2 k h (cons.inj e).2), nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := [_]) fun _ => .head _).2
    rw [show map _ (z.d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ y => (g_ok u fun _ => e'.1 ▸ y rfl 1000 (.head _)).1 (rows_sg cv nc g8 (s rfl) t.2.2 k h e'.2), nofun⟩
  · obtain ⟨y, e⟩ := rl_ok (sg := sg) (Hs := CachedHistory.outQuad c.P true c.dQuad c.m) (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (rl_nat _ _ _ _) t.2.1)
    rw [map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ z => Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (e'.1 ▸ z rfl 1000 (.head _)), y (rows_sg cv nc g8 (s rfl) t.2.2 k h e'.2 _ (.head _))⟩, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inl rfl) t.2, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inr ⟨length_replicate.symm, S.ok.2.2.2.2.1.trans_eq length_replicate.symm, S.ok.2.2.2.2.2⟩) t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
end
variable (n : c.ts = 1)
attribute [local irreducible] Rel.checkCL glueC in
theorem innT {R j a T} (hN : R.Natural) (k : relQ c R (z.b i) j a = true) (e : cap i = cap 5 ∧ wide i = false) (q : RowsT c z r i w) (h : HasQ c (w ∘ a.hm.c) T) : let o := (c.instQ n c.chid QuadByteHash.p12).o
    c.cut.inn o (R.port (val o) (wit a.p.2 decW w)) (rowsT c a T w) := by
  simp only [relQ, words, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range, cons.injEq, and_true] at k; obtain ⟨⟨⟨o, m⟩, k⟩, v⟩ := k; have q := q.rows e.2
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows real_graph (c.instQ n c.chid QuadByteHash.p12).real q.1 (fun j l => q.2.1 j (e.1 ▸ l)) (by simpa [e.2] using q.2.2) hN k
  rw [take_of_length_le (drop_eq_nil_iff.1 b4)] at b3
  replace v : ∀ j < 55, CompiledCircuits.ev w (a.gh.2.var (193 + j)) = w (a.hm.c (193 + j)) := fun j l => by rw [v j l, ev_vr]
  exact Cfg.inn_bare n m o b3 fun b => Cfg.holds_congr (fun j l => congrArg UInt64.ofBitVec (v j (by omega)).symm) (h fun j l => by have := b j l; rw [show 204 + 6 * j = 193 + (11 + 6 * j) by omega] at this ⊢; rwa [v _ (by omega)] at this)
attribute [local irreducible] Rel.checkCL cE glueC Cfg.Chains rt CachedHistory.Kid in
theorem svcT {T} (k : relS c z sv = true) (q : RowsT c z r 3 w) (h : HasS c (w ∘ sv.hm.c) T) {D} : let I := c.instQ n c.chid QuadByteHash.p12; rt I.x.o ChildRows.KA0 ((c.tabSv T).calls I.x.o) ⊆ D → Svc c z.e I (rt I.x.o (cE c 9) D) w := fun u => by
  simp only [relS, words, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at k; obtain ⟨⟨k, v⟩, e1, e2, e3⟩ := k; have q := q.rows rfl; obtain ⟨X, x, h⟩ := h
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows real_graph (c.instQ n c.chid QuadByteHash.p12).x.real q.1 (fun j l => q.2.1 j (e1 ▸ l)) q.2.2 (h_nat true) k
  rw [take_of_length_le (drop_eq_nil_iff.1 b4)] at b3; rw [Svc, e2, e3]
  exact Cfg.kid_rt ((Cfg.chains_bare n (t := ⟨4096, T, X, c.chid, QuadByteHash.p12⟩) (σ := fun i => CompiledCircuits.ev w (sv.gh.2.var i)) ⟨rfl, rfl⟩ (fun j l => by rw [v j l, ev_vr]; exact x j l) b3 h).tab rfl rfl) u
attribute [local irreducible] Rel.checkC Rel.checkCL Rel.checkX Rel.checkY glueC FrameRows.check relQ cE hsR bdR upR valR hsL bdL upL valL nlift in
theorem keeps1 {D T} (ok : c.ok = true) (d : c.m = 8) : let I := c.instQ n c.chid QuadByteHash.p12; NC I.x.o.H (zero I.x.o) D → Rows z.b z.d.xb 1 w → FrameRows.check (fr c 1) (z.b 1) (cap 1) (z.d.f 1).1 (z.d.f 1).2 = true → hsT c z = true → calC c z.e I T 1 w ⊆ D →
    c.cut.inn I.o ((hR false).port (val I.o) (wit z.e.h.p.2 decW w)) (rowsT c z.e.h T w) → (ob c z.b z.d.f true (1, w)).Keeps (CachedHistory.Der I.x.o c.P true c.dQuad 5 D) := fun nx q fr k u h1 => by
  have s : (ob c z.b z.d.f true (1, w)).Sat Leaf.RealLg := q.sat rfl
  have kid : CachedHistory.Kid _ c.P true c.dQuad D (gq z.e 1 w).1 (gq z.e 1 w).2 false := ⟨_, by
    have := h1.2 _ _ (by rw [d]; rfl) rfl; rw [show (c.ts == 1) = true from beq_iff_eq.2 n] at this; exact (congrArg c.P.ok inner_px).trans this, fun _ z => u (.tail _ (.tail _ (.tail _ (mem_append_right _ z))))⟩
  simp only [hsT, calC, glR, Nat.reduceEqDiff, ite_false, Bool.and_eq_true, decide_eq_true_eq, cons_subset, append_subset] at k u
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, -⟩ := k; obtain ⟨u1, u2, u3, u4, -⟩ := u
  obtain ⟨y, bit⟩ := fil_ok n (l := [(gq z.e 1 w).1]) (hr := (gq z.e 1 w).1) (ports := (gq z.e 1 w).2) s (h_nat _) k2 (by decide) nx u1 rfl u3 (h_out ..)
  have h := relX («I» := (c.instQ n c.chid QuadByteHash.p12).x) real_graph (hs_nat c.P (cE c) false (nlift 1)) s bit (freeQuad c n _ _) k1
  rw [show map _ (z.e.g 1).1.port = _ from k3] at h
  exact hs_gen (J := (c.instQ n c.chid QuadByteHash.p12).x) (u := wit (file z.e 1).2 decW w) s fr (cE_ok n) (c.ok_P ok) rfl nx h u2 u3 y kid (hs_of u4)
theorem partsT (t : ledOk c z r sv = true) : (c.next c = true ∧ c.G.port.length = 8) ∧ (relS c z sv = true ∧ fB 0 33 27 Leaf.Z kT ⟨255, 0, 0, 0⟩ ≠ trap c.nt c.chid 0) ∧ ∀ i ∈ ids, oneT c z r i = true := by
  simpa only [ledOk, par, Bool.and_eq_true, decide_eq_true_eq, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id, and_assoc] using t
theorem side {x y : ℕ × Asg} {j} (a : x.1 ∈ ids) (b : y.1 ∈ ids) (l : j < (kids x.1).length) (m : y.1 ∈ (kids x.1).getD j []) : y.1 < 5 ↔ x.1 < 5 ∨ x.1 = 10 :=
  sides _ a _ (getElem_mem l) _ b (mem_map_of_mem (by rwa [getD_eq_getElem?_getD, getElem?_eq_getElem l] at m))
theorem ks_mem {o} (m : o ∈ (ob c z.b z.d.f p (i, w)).1.g.ks) : ∃ j < (kids i).length, o = 1000 * j + 1000 := by
  obtain ⟨j, u, rfl⟩ := mem_map.1 m; exact ⟨j, by simpa [ob, fr, FrameRows.Cfg.kids] using u, rfl⟩
attribute [local irreducible] frOk cacOk rowsOk relQ relS wideT appOk FrameRows.Frm CachedHistory.Val CachedHistory.Kid Sem calC calP stP vin kA kT trap Rows RowsT Svc rt cE HasQ HasS rootP kids Rel.checkX filOk RecursiveSoundness.valid in
/-- goodH with direct links -/
theorem goodT (t : ledOk c z r sv = true) {l y} (e : Der c z r sv tb l y) : let I := c.instQ n c.chid QuadByteHash.p12; Fine I.x.o (cE c 9) (cal c z I tb l) ∧ ∀ D vs as sg lk rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D →
    Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → rt I.x.o ChildRows.KA0 ((c.tabSv (tb 3 w)).calls I.x.o) ⊆ D) → (∀ x ∈ l, ∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, c.Ver σ u → sg u.1 u.2 = true) →
    let st := (pool c z I l).flatMap (·.2.2); let H := outQuad c.P true c.dQuad c.m; (∀ us, RecursiveSoundness.valid I.o c.P H sg c.d 1 lk rr us → RecursiveSoundness.valid I.o c.P H sg c.d 1 lk rr (st ++ us) ∧ decW y ∈ (st ++ us).map (·.root I.o)) ∧
      Files I.o c.P H sg c.d 1 [] st ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as (st.flatMap (·.base)) := by
  intro I; obtain ⟨⟨nx0, g8⟩, ⟨sk, -⟩, a⟩ := partsT t; obtain ⟨q, k, x0, m0, p0, rfl⟩ := e
  have a1 : hsT c z = true := (Bool.and_eq_true_iff.1 (a 1 (by decide))).2
  have a5 : relQ c c.cut.R (z.b 5) z.d.j z.d.q = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (a 5 (by decide))).2).1).1
  have ac : ∀ i ∈ [2, 3, 4, 10], cacOk c z.b z.d.f z.e i = true := fun i m => by
    have := a i ((by decide : [2, 3, 4, 10] ⊆ ids) m); simp only [mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> exact (Bool.and_eq_true_iff.1 this).2
  obtain ⟨ok, two, m8⟩ : c.ok = true ∧ c.two = 0 ∧ c.m = 8 := by unfold relQ at a5; simp only [Cfg.next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at nx0 a5; exact ⟨nx0.1.1, nx0.1.2.2, a5.1.1.2.2.2.1⟩
  have h1 := fun w (m : (1, w) ∈ l) => innT n (h_nat false) (Bool.and_eq_true_iff.1 a1).2 ⟨S.ok.2.1, rfl⟩ (q _ m).1.2 ((q _ m).2.2.1 rfl)
  have h5 := fun w (m : (5, w) ∈ l) => innT n (cutQuad_ok (o := I.o) c.vt_nat).natural a5 ⟨rfl, rfl⟩ (q _ m).1.2 ((q _ m).2.1 rfl)
  have fi : Fine I.x.o (cE c 9) (cal c z I tb l) := (lift_dom _).fine.app (.flat fun ⟨i, w⟩ m => by
    dsimp only; split; exacts [calC_fine ok two m8 fun q => by subst q; exact h1 w m, Dom.fine <| calP_dom ok two fun q => by subst q; exact h5 w m])
  refine ⟨fi, fun D vs as sg lk rr nc nx u cx sv s => ?_⟩
  have u1 := (append_subset.1 u).1; replace u := (append_subset.1 (List.Subset.trans fi.2 (rt_mono u))).2; replace u := fun x (m : x ∈ l) => forall_mem_flatMap.1 (fun _ q => u q) x m; have r' := fun x m => (q x m).1
  have c4 : ∀ i ∈ ids, i < 5 → i ∈ [1, 2, 3, 4] ∧ wide i = false ∧ (i ≠ 1 → i ∈ [2, 3, 4, 10]) := by decide
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19] := by decide
  have F := fun p x (m : x ∈ l) => frameV (p := p) (a _ (r' x m).1) (r' x m).2
  have P : ∀ x ∈ l, 4 < x.1 → x.1 ≠ 10 → _ := fun x m p q => appT (I := I) (lk := lk) (rr := rr) rfl nc g8 two n (c5 _ (r' x m).1 p q) (a _ (r' x m).1) (r' x m).2 (by have := u x m; rw [if_neg (by omega)] at this; exact fun _ q => rt_sub (this _ q)) (s x m)
  have V : ∀ w, (10, w) ∈ l → _ := fun w m => valC n ok nx m8 (nc.mono rt_sub) (sg := sg) (lk := lk) (rr := rr) (a := c.d) (alg := 1) ((r' _ m).2.rows rfl) (by have := (F false _ m).1 (by decide : 4 < 10); unfold kn kids at this; exact this) (ac _ (by decide)) (u _ m)
  have e : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)) → ∀ x ∈ pool c z I l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  have A : ∀ x ∈ l, 4 < x.1 → App2 I c.P (outQuad c.P true c.dQuad c.m) sg lk rr c.d 1 (ob c z.b z.d.f (x.1 != 10) x) (stp c z I x) := fun ⟨i, w⟩ m p => by
    by_cases q : i = 10
    · subst q; exact (V w m).1
    · rw [stp, if_neg q, bne_iff_ne.2 q]; exact (P _ m p q).1
  have C : ∀ v ⊆ l, RL z v → ∀ x ∈ v, x.1 < 5 → CachedHistory.Der I.x.o c.P true c.dQuad 5 (rt I.x.o (cE c 9) D) (decW (rootP z x 0)) := fun v => by
    induction v with
    | nil => exact fun _ _ => nofun
    | cons x v ih =>
      intro b k; obtain ⟨m, b⟩ := cons_subset.1 b; refine forall_mem_cons.2 ⟨fun p => ?_, ih b k.2⟩
      have j := r' x m; have i := c4 _ j.1 p; have f := F true x m; have u := u x m; rw [if_pos (.inl p)] at u; rw [f.2.2.1]
      refine (show (ob c z.b z.d.f true x).Keeps _ from ?_) fun o g0 => ?_
      · obtain ⟨i0, w⟩ := x; by_cases q1 : i0 = 1; subst q1; exact keeps1 n ok m8 nx (j.2.rows rfl) (f.2.1 p) a1 u (h1 w m)
        exact keepsC n ok nx m8 i.1 (j.2.rows i.2.1) (f.2.1 p) (ac _ (i.2.2 q1)) u (absurd · q1) fun q3 => by cases q3; exact svcT n sk j.2 ((q _ m).2.2.2 rfl) (sv _ m)
      obtain ⟨d, g, rfl⟩ := ks_mem g0; obtain ⟨y, v, y1, y2⟩ := k.1 d g; rw [← f.2.2.2 d g, y2]; exact ih b k.2 y v ((side j.1 (r' y (b v)).1 g y1).2 (.inl p))
  refine ⟨fun us v => ?_, fun p q v => ?_, u1, fun p q v => ?_⟩
  · suffices ∀ s ⊆ l, RL z s → RecursiveSoundness.valid I.o c.P _ sg c.d 1 lk rr ((pool c z I s).flatMap (·.2.2) ++ us) ∧ ∀ x ∈ s, 4 < x.1 → decW (rootP z x 0) ∈ ((pool c z I s).flatMap (·.2.2) ++ us).map (·.root I.o) from (this l (Subset.refl _) k).imp_right (· x0 m0 p0)
    intro s; induction s with
    | nil => exact fun _ _ => ⟨v, nofun⟩
    | cons x s ih =>
      intro b k; obtain ⟨m, b⟩ := cons_subset.1 b; replace ih := ih b k.2; rw [pool, filter_cons]; split; swap; · exact ⟨ih.1, forall_mem_cons.2 ⟨fun p => by simp_all, ih.2⟩⟩
      have p := of_decide_eq_true ‹_›; have f := F (x.1 != 10) x m; rw [map_cons, flatMap_cons, append_assoc]
      have a := A x m p _ ih.1 fun g o d0 => by
        obtain ⟨d, j, rfl⟩ := ks_mem d0; obtain ⟨y, v, y1, y2⟩ := k.1 d j; have := side (r' x m).1 (r' y (b v)).1 j y1; have := bne_iff_ne.1 g; rw [← f.2.2.2 d j, y2]; exact ih.2 y v (by omega)
      exact ⟨a.1, forall_mem_cons.2 ⟨fun _ => f.2.2.1 ▸ a.2, fun y u e => map_subset _ (subset_append_right ..) (ih.2 y u e)⟩⟩
  · obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2 → _) (fun x _ _ v => ?_) x m
    unfold stp at v; split at v; cases mem_singleton.1 v; exact (stP_kind.1 _ _ v).elim
  rw [flatMap_assoc] at v; obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2.flatMap _ → _) (fun ⟨i, w⟩ m p v => ?_) x m
  unfold stp at v; split at v
  · next q =>
    cases q; cases mem_singleton.1 v; have g : 0 < (kids 10).length := by unfold kids; exact Nat.one_pos
    obtain ⟨y, v, y1, y2⟩ := k.mem m 0 g
    exact .inr (.inr (sem_x (opsQuad_ord ..) (opsQuad_ends _ _ _ _) cx.rt (fun _ q => cx.rt.2.2.2.1 (files_px (o := I.o) _ _ _ ▸ q)) nx ((V w m).2 (((F false _ m).2.2.2 0 g).symm.trans y2 ▸ C l (Subset.refl _) k y v ((side (r' _ m).1 (r' y v).1 g y1).2 (.inr rfl))))))
  · next q =>
    obtain ⟨⟨⟩, ⟨⟩⟩ := stP_kind.2 _ _ v
    exact .inr (.inl ((P _ m p q).2 rfl (h5 w m)))
#print axioms goodT
end CompiledCircuits.DerivationTables
