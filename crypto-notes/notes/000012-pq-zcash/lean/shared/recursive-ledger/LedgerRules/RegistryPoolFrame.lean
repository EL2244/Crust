import LedgerRules.RegistryTests
import LedgerRules.RegistryWideSteps
/-! The registry rows of the pool: rows give the frame and the ids, and, at ids 5, 6, 7, 65, 8, 9, 11 and 16 to 19, true steps that are FUNCTIONS of the assignment. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (d : AdP) (o : LedgerRules.Ops W4)
def kidR (i : ℕ) (w : Asg) (j : ℕ) : W4 := decW (d4 (fun n => CompiledCircuits.ev w ((d.f i).2.var (1000 * j + n))) 6)
def pin (w : Asg) := (cutQuad c.P false true c.dQuad c.m c.K).inp (wit d.q.p.2 decW w)
def stP (i : ℕ) (w : Asg) : List (StStep W4) := let v := wit (d.a i).2 decW w; let r := kidR d i w; let P := c.P; let u := fun j => wit (d.part i j).2 decW w; let k := (kids i).length
  if i = 5 then [.baseStep (.v (pin c d w).1 (pin c d w).2)] else if i = 6 then [.baseStep (.n mg [r 1, r 2] (mgW P v))] else if i = 7 then [.baseStep (.n (mv (S.mw + 1) true) [r 1] (mvW P v (S.mw + 1)))]
  else if i = 11 then [.r (o.H DomainTagNumber.it [v.w 5, v.w 6]) (rlW P v c.d S.one) (RecursiveSoundness.runA (val o) (sh v (P.lgE + 43)) c.d 1 [8]).2]
  else if i = 8 ∨ i = 9 then [.g (gw v c.d (i = 9) (if decide (i = 9) then v.w 2 else zero o) (os c i)) (RecursiveSoundness.runA (val o) v c.d 1 (os c i)).2]
  else if i = 16 ∨ i = 17 then wSt o P k (wm i) S.sn S.sd r (decW (mapD w (c4 (d.part i 0) 0))) u (fun j => u (k + 2 + j)) (u 0) (u (k + 1)) else []
/-- the signatures in the row files -/
def sgs (i : ℕ) (w : Asg) : List Asg := (range (os c i).length).map fun n j => CompiledCircuits.ev w ((d.w i n).2.2.var j)
/-- both openings of each row word; the rows of pay's child -/
def calP (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : List (Call W4) := let v := wit (d.a i).2 decW w
  (os c i).map (fun j => (1033, [v.w j, v.w (j + 2)])) ++ (range (os c i).length).map (fun n => let u := wit (d.w i n).1.2 decW w; (1033, [u.w 0, u.w 1])) ++ if i = 5 then rowsC o c.dQuad (rowsT c d.q T w) else []
/-- id word, and the ids that a child slot may show -/
def Ids (x : Ob) : Prop := x.2 173 = x.1.g.id ∧ ∀ j ∈ x.1.g.ks, x.σ j 0 ∈ x.1.g.ids.getD (j / 1000 - 1) []
variable {c b d o} {i : ℕ} {w : Asg} {p : Bool} {ca : ℕ → Bool}
theorem cut_eq (two : c.two = 0) (ts : c.ts = 1) : let u := cutQuad c.P false true c.dQuad c.m c.K; c.cut.R = u.R ∧ c.cut.inn = u.inn := by cases c; cases two; cases ts; exact ⟨rfl, rfl⟩
theorem satW (r : Rows b d.xb i w) (n : wide i = true) : SatT RealLg (tabW b d i) (ob c b d.f p (i, w)) := ⟨r.1, r.2.1, fun _ m => by
  obtain ⟨q, u, rfl⟩ := Array.mem_map.1 m
  refine (if_pos n).mp r.2.2 q ?_
  simp only [tableF, tableC, List.mem_toArray, List.mem_cons, List.mem_flatMap, List.mem_filter] at u ⊢; exact u.imp_right fun ⟨⟨a, p, q⟩, _⟩ => ⟨a, p.1, q⟩⟩
attribute [local irreducible] CompiledCircuits.check FrameRows.check checkK wideC tabW shOk txOk appOk rowsOk glueC kA kT trap in
theorem frame (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) : Ids (ob c b d.f p (i, w)) ∧ (4 < i → Frm (ob c b d.f p (i, w)) (kn i)) ∧ (i < 5 → FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 = true) := by
  replace t := (Bool.and_eq_true_iff.1 t).2; have l : 16 < hn i := by unfold hn; split; exacts [S.ok.1.1, S.ok.1.2]
  cases n : wide i <;> simp only [n, Bool.false_eq_true, ite_true, ite_false] at t
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := r.sat (c := c) (f := d.f) (p := p) n; unfold frOk at t; split at t
    · have z := frame_rows real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, by omega, fun _ => t⟩
    · have z := frame_rowsK real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, fun _ => frm real_graph s t l, by omega⟩
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := satW (c := c) (p := p) r n; have z := frmW real_graph s t l
    exact ⟨⟨idW real_graph s t, z.2⟩, fun _ => z.1, fun _ => by simp only [wide, decide_eq_true_eq] at n; omega⟩
variable {I : Inst} (cv : c.cv = I.cv) {D : List (Call W4)} (nc : NC I.o.H (zero I.o) D) {sg lk rr : W4 → W4 → Bool} {T : ℕ → ℕ → UInt64} (g8 : c.G.port.length = 8)
include cv nc g8
attribute [local irreducible] Rel.checkCL Cfg.Ver in
theorem rows_sg (s : (ob c b d.f p (i, w)).Sat RealLg) (t : rowsOk c b d i = true) (k : calP c d I.o T i w ⊆ D) (h : ∀ σ ∈ sgs c d i w, ∀ y, c.Ver σ y → sg y.1 y.2 = true) : let v := wit (d.a i).2 decW w
    (grp ((rq c d i).map w)).map decW = (os c i).map (fun j => I.o.H 1033 [v.w j, v.w (j + 2)]) → ∀ j ∈ os c i, sg (v.w j) (v.w (j + 2)) = true := fun e j m => by
  obtain ⟨n, l, rfl⟩ := getElem_of_mem m
  have t := Bool.and_eq_true_iff.1 (all_eq_true.1 t n (mem_range.2 l)); rw [cv] at t
  rw [rq, ← flatMap_map (fun n => c4 (d.w i n).1 0) Leaf.D.l, grpFlat] at e
  have e := congrArg (·[n]?) e; simp only [getElem?_map, getElem?_range l, getElem?_eq_getElem l, Option.map_some] at e
  have z := row_sg2 real_graph s t.1 (by rw [show map _ (d.w i n).1.1.port = _ from (take_append_drop 4 (pc (d.w i n).1)).symm, of_decide_eq_true t.2]; exact e) nc (k (mem_append_left _ (mem_append_left _ (mem_map_of_mem m))))
    (k (mem_append_left _ (mem_append_right _ (mem_map_of_mem (mem_range.2 l)))))
  obtain ⟨σ, u, z⟩ := Cfg.ver (c := c) (forall_mem_singleton.2 ⟨_, mem_singleton_self _, by have := z.1; rw [g8] at this; exact this⟩ : CompiledCircuits.Signed c.G [_] [(_, _)])
  exact h _ (mem_singleton.1 u ▸ mem_map_of_mem (mem_range.2 l)) _ z
attribute [local irreducible] CompiledCircuits.check Rel.checkCL Rel.checkC Rel.checkD frOk wideC tabW shOk txOk rowsOk glueC kA kT trap HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk wSt calP FrameRows.Frm in
theorem appP (two : c.two = 0) (ts : c.ts = 1) (m : i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19]) (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (k : calP c d I.o T i w ⊆ D) (h : ∀ σ ∈ sgs c d i w, ∀ y, c.Ver σ y → sg y.1 y.2 = true) :
    App2 I c.P (CachedHistory.outQuad c.P true c.dQuad c.m) sg lk rr c.d 1 (ob c b d.f true (i, w)) (stP c d I.o i w) ∧ (i = 5 → c.cut.inn I.o (c.cut.R.port (val I.o) (wit d.q.p.2 decW w)) (rowsT c d.q T w) →
      CachedHistory.Kid I.o c.P true c.dQuad D (pin c d w).2.hr ((pin c d w).2.hist.take c.m) false) := by
  have f := (frame (p := true) t r).2.1 (by simp only [mem_cons, not_mem_nil, or_false] at m; omega); replace t := (Bool.and_eq_true_iff.1 t).2
  have s := r.sat (c := c) (f := d.f) (p := true); have s' := satW (c := c) (p := true) r; have F := f; unfold FrameRows.Frm at F; replace F := F.2.2
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wide, appOk, wideOk, okQ, Cfg.checkQ, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, or_true, true_or, and_true, and_false, false_and, and_self, le_refl, lt_self_iff_false] at t
  · rw [(cut_eq two ts).1] at t ⊢; rw [(cut_eq two ts).2]; have z := pay_app2 (sg := sg) (lk := lk) (rr := rr) (d := c.d) (alg := 1) real_graph (s rfl) f c.vt_nat t.2.1.1.1.1.1.1.2 t.2.1.2
    exact ⟨z.1, fun _ u => z.2 _ _ u fun _ q => k (by unfold calP; exact mem_append_right _ q)⟩
  · obtain ⟨rs, e, y⟩ := mg_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mg_nat _) t.2.1)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · obtain ⟨rs, e, y⟩ := mv_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mv_nat _ _) t.2.1)
    rw [map_take] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := []) nofun).2
    rw [show map _ (d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e
    exact ⟨one (cons.inj e).1 fun _ _ => (g_ok u nofun).1 (rows_sg cv nc g8 (s rfl) t.2.2 k h (cons.inj e).2), nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := [_]) fun _ => .head _).2
    rw [show map _ (d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ y => (g_ok u fun _ => e'.1 ▸ y rfl 1000 (.head _)).1 (rows_sg cv nc g8 (s rfl) t.2.2 k h e'.2), nofun⟩
  · obtain ⟨y, e⟩ := rl_ok (sg := sg) (Hs := CachedHistory.outQuad c.P true c.dQuad c.m) (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (rl_nat _ _ _ _) t.2.1)
    rw [map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ z => Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (e'.1 ▸ z rfl 1000 (.head _)), y (rows_sg cv nc g8 (s rfl) t.2.2 k h e'.2 _ (.head _))⟩, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inl rfl) t.2, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inr ⟨length_replicate.symm, S.ok.2.2.2.2.1.trans_eq length_replicate.symm, S.ok.2.2.2.2.2⟩) t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
omit cv nc g8 in
/-- no step of kind s; v leaves come only from pay -/
theorem stP_kind : (∀ y u, .baseStep (.s y u) ∉ stP c d o i w) ∧ ∀ y u, .v y u ∈ (stP c d o i w).flatMap (·.base) → i = 5 ∧ (y, u) = ((pin c d w).1, (pin c d w).2) := by
  unfold stP; dsimp only; split_ifs <;> simp [StStep.base, wSt, flatMap_map, *]
#print axioms appP
end CompiledCircuits.DerivationTables
