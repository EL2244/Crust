import RecursiveGate.RegistryGate
/-! The registry test for any compression function c: node, root and join. No chance is stated. The opening premise holds at the accepted runs of the log only (asked of all tables it would force c = BLAKE3); no block file test, no named table.
    Words that are BLAKE3 values are free: ctx, cls (Lit), ka, kp, kc, kt, t0, t1 (Fx), the keys kk of Check, the registry key. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren LedgerRules.RecursiveRows RecursiveGate.RootCheck List
open CompiledCircuits hiding Rg
open Leaf (Dg d4)
namespace Rg
variable (R : Rg) (T : Rd) (B : Log Wi ChildLayoutSteps.Cell) (W : Nm → Asg)
/-- W n = a table for the run n -/
def Opens (n : Nm) : Prop := R.Acc B n → T.Rows n.id (W n) ∧ Shows n (W n)
/-- as Gd -/
inductive Go : ℕ → Asg → Prop
  | mk {i w} : (∀ e, T.Ms i w e → B e) ∧ T.Ex i w → (Forall₂ (R.Kid B) (R.kids i) (T.kd i w) → R.Fold B i (T.kd i w) (T.hd i w) → R.Dec i (T.hd i w) → ∀ y ∈ T.kd i w, R.Dec y.id y.m ∧ R.Tru y) →
      (∀ y ∈ T.kd i w, R.Opens T B W y) → (∀ y ∈ T.kd i w, R.Acc B y → Go y.id (W y)) → Go i w
/-- The tree: accepted runs below n, each with its table; each slot is shown further down -/
def Tree (n : Nm) : Prop := ∃ L, T.Lk ((n :: L).map fun y => (y.id, W y)) ∧ ∀ y ∈ n :: L, Relation.ReflTransGen (fun a b => b ∈ T.kd a.id (W a)) n y ∧ R.Acc B y ∧ T.Rows y.id (W y) ∧ Shows y (W y) ∧ T.Ex y.id (W y)
variable {R T B W}
theorem joinO (o : R.Ok) (r : ∀ i ∈ R.ids, ∀ w, T.Rows i w → R.Node (T.Ms i w) i (T.kd i w) (T.F i) w (T.hd i w)) (l : ¬ sig.Col B) {i w} (u : R.Go T B W i w) : ∀ n, n.id = i → W n = w → R.Acc B n → R.Opens T B W n → R.Tree T B W n := by
  induction u with | mk h z f _ ih =>
  rintro n rfl rfl a e; replace e := e a
  obtain ⟨p, x, q⟩ := r _ a.1 _ e.1; rw [← a.2.2.1.uniq l (p.mono h.1) e.2.d.symm] at q z; obtain ⟨q1, q2, q3⟩ := q a.2.1
  have A : ∀ y ∈ T.kd n.id (W n), R.Acc B y := fun y u => by
    have z := z (q1.imp fun _ _ => Kid.mono h.1) ((q3 (ne_nil_of_mem u)).mono h.1) a.2.2.2.1 y u
    obtain ⟨j, v, rfl⟩ := getElem_of_mem u; have g := q1.get (i := j) (q1.length_eq ▸ v) v
    exact ⟨((o.2.2 _ a.1).2.2.2.2 _ (get_mem ..) _ g.1).1, (q2 _ u).1, g.2.1.mono h.1, z.1, have ⟨e, s, f⟩ := (q2 _ u).2 z.2; ⟨e, s, f.mono h.1⟩⟩
  choose! L k t using fun y m => ih y m (A y m) y rfl rfl (A y m) (f y m)
  refine ⟨(T.kd n.id (W n)).flatMap fun y => y :: L y, ⟨fun s v => ?_, ?_⟩, forall_mem_cons.2 ⟨⟨.refl, a, e.1, e.2, h.2⟩, forall_mem_flatMap.2 fun y m _ v => (t y m _ v).imp_left (.head m)⟩⟩
  · obtain ⟨y, m, rfl⟩ := mem_map.1 (x ▸ v); have e := (f y m (A y m)).2
    exact ⟨_, mem_map_of_mem (mem_flatMap.2 ⟨y, m, .head _⟩), by rw [← e.d]; exact congrArg₂ (_ ++ [·, ·]) (e 5 (by omega)).symm (e 6 (by omega)).symm⟩
  generalize T.kd n.id (W n) = ks at k; induction ks with
  | nil => trivial
  | cons y ks j => rw [flatMap_cons, map_append]; exact (j fun y m => k y (.tail _ m)).app (k y (.head _))
end Rg
/-- context key and class words -/
abbrev Lit := Dg × (ℕ → Dg)
@[reducible] def hpL (x : Lit) (o : ℕ) (tw : Tm) : Hp := { hpC o tw with keys := fun ky => do
  let y ← call o (cs 0) 40 75 true (mapD cs x.1) (q4 (tw :: ky.l) 0) (q4 (tw :: ky.l) 4); pure (fun i => zip FrameRows.xr (q4 y 0) (mapD cs (x.2 i)), fun i => zip FrameRows.xr (q4 y 4) (mapD cs (x.2 i))) }
def tvL (x : Lit) : GenericNodeText.Tv := ⟨hpL x, fun s d o rk => s.elim (fun S => let p := NodeText.sp S d; verN (fun _ => hpL x o (twP p rk)) p) fun w => let p := NodeText.sp w.s d; verWT p (lq w.l0) (w.ls.map lq) fun _ => hpL x o (twP p rk), tv.fit⟩
def litPlain : Lit := (LedgerRules.ChainCircuits.encW ctx, fun i => LedgerRules.ChainCircuits.encW (LedgerRules.BackendDecider.cls .z i))
theorem tvL0 : tvL litPlain = tv := rfl
/-- Ok does not read the keys -/
def Hp.Ok.withKeys {P : Hp} {ρ B Ms} (O : P.Ok ρ B Ms) (k) : Hp.Ok { P with keys := k } ρ B Ms := { O with }
theorem tvL_ok {R : Rg} (o : R.Ok) (x) : (tvL x).Ok R := fun ρ C => have O o t : (hpL x o t).Ok ρ (fun _ => C) (WB ρ.c C) := (hpOk (fun _ h => ⟨rfl, h⟩) t).withKeys _
  ⟨fun _ t => ⟨O _ t⟩, fun j m f _ _ _ => by
    have k := (o.2.2 j m).2.1
    generalize R.sh j = s at f k ⊢; cases s
    exacts [ver_n R (fun _ => O ..) (of_decide_eq_true f), ver_w R (fun _ => O ..) k]⟩
def gr (c : Cf) : Leaf.Calls := fun t l k p q a b => c t l k p q = (a, b)
/-- registry, words, frame data; by id: second halves, blocks, ports, advice -/
structure Gc where
  R : Rg
  x : Lit
  X : GenericNodeText.Fx
  xb : ℕ → ℕ → Bool
  cap : ℕ → ℕ
  F : ℕ → List ℕ
  a : ℕ → S → GenericNodeText.AdC
namespace Gc
variable (g : Gc) (c : Cf) (Ex : ℕ → Asg → Prop) (i : ℕ) (w : Asg)
def Ok : Prop := g.R.Ok ∧ ∀ i ∈ g.R.ids, GenericNodeText.nodeOk (tvL g.x) g.R g.X i (g.xb i) (g.cap i) (g.F i) (g.a i) = true
/-- selects and adders hold, switched-on blocks agree with c, the file's rows hold -/
def Rows : Prop := w 168 = 1#64 ∧ (∀ j < g.cap i, Leaf.BK (gr c) (RowChecker.blk w j)) ∧ ∀ r ∈ tableC (g.R.C i), (LedgerRules.BackendDecider.WideChildrenModel.ren (g.xb i) r).Holds w
/-- the inputs of the switched-on blocks -/
def Calls (u : Cu) : Prop := ∃ j < g.cap i, let z := RowChecker.blk w j; (z 167).getLsbD 56 = true ∧ u = (z 166, z 167 &&& 0xff000000ff, d4 z 176, d4 z 168, d4 z 172)
noncomputable def rd : Rd := ⟨g.Rows c, fun _ v => v, fun i w => WB c (g.Calls i w), Ex, g.F, fun i => GenericNodeText.hd (tvL g.x) g.R g.X i (g.a i) c, fun i w => GenericNodeText.kd (tvL g.x) g.R g.X i (g.a i) c w (g.Calls i w)⟩
/-- D holds the block calls of the table and of W's tables below it: it ends -/
inductive Un (D : Finset (Rows.In × ChildLayoutSteps.Cell)) (W : Nm → Asg) : ℕ → Asg → Prop
  | mk {j v} : (∀ u, g.Calls j v u → CipherLift.Has D u) ∧ Ex j v → (∀ y ∈ (g.rd c Ex).kd j v, Un D W y.id (W y)) → Un D W j v
variable {g c Ex} (t : g.Ok)
/-- only the values at the table's own calls count -/
theorem Rows.cg {c'} (r : g.Rows c i w) (e : ∀ t l k p q, g.Calls i w (t, l, k, p, q) → c' t l k p q = c t l k p q) : g.Rows c' i w :=
  ⟨r.1, fun j l => ⟨fun o => ((r.2.1 j l).1 o).imp fun _ y => ⟨(e _ _ _ _ _ ⟨j, l, o, rfl⟩).trans y.1, y.2⟩, (r.2.1 j l).2⟩, r.2.2⟩
include t
theorem node (m : i ∈ g.R.ids) (w) (r : g.Rows c i w) : let T := g.rd c Ex; g.R.Node (T.Ms i w) i (T.kd i w) (T.F i) w (T.hd i w) := by
  have := GenericNodeText.node_end (Lg := fun t l k p q a b => gr c t l k p q a b ∧ g.Calls i w (t, l, k, p, q)) (tvL_ok t.1 _) (fun _ _ _ _ _ _ _ h => h.1) (t.2 i m) r.1 (fun j l => ⟨fun o => ((r.2.1 j l).1 o).imp fun _ y => ⟨⟨y.1, j, l, o, rfl⟩, y.2⟩, (r.2.1 j l).2⟩) r.2.2
  rwa [show GenericNodeText.On _ = g.Calls i w from funext fun _ => propext ⟨fun ⟨_, _, h⟩ => h.2, fun h => ⟨_, _, rfl, h⟩⟩] at this
variable {V r o e one many blk s} (f : ∀ i ∈ [r.top, one, many], Top g.R V r i) (k : check (xof c) e o r one many (Vf (xof c) g.R V) blk s = true)
include f k
/-- JOIN on bytes, good events at the visited nodes only -/
theorem bytes : ∃ a ws, parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name (xof c) g.R V e o r one many blk a ws; ∀ B W, ¬ sig.Col B → (∀ x ∈ calls (xof c) g.R V e o r one many blk a ws, B (wi x, xo c (wi x))) →
    g.R.Opens (g.rd c Ex) B W n → g.R.Go (g.rd c Ex) B W n.id (W n) → n.id = idH r one many blk ws ∧ g.R.Tree (g.rd c Ex) B W n :=
  have ⟨a, ws, p, q, u⟩ := check_ok f k; ⟨a, ws, p, q, fun B _ l b x y => (u B b).imp_right fun u => Rg.joinO t.1 (node · t) l y _ rfl rfl u.1 x⟩
/-- JOIN on a log D of single calls that shows c -/
theorem join : ∃ a ws, parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name (xof c) g.R V e o r one many blk a ws; ∀ D W, let B := (· ∈ CipherLift.W D); CipherLift.Shows D c → g.R.Last B → (∀ y, g.R.Opens (g.rd c Ex) B W y) →
    (∀ x ∈ calls (xof c) g.R V e o r one many blk a ws, WB c (CipherLift.Has D) (wi x, xo c (wi x))) → g.Un c Ex D W n.id (W n) → n.id = idH r one many blk ws ∧ g.R.Tree (g.rd c Ex) B W n := by
  obtain ⟨a, ws, p, q, u⟩ := check_ok f k; refine ⟨a, ws, p, q, fun D W h l x b y => (u _ fun x m => CipherLift.holds h (b x m)).imp_right fun u => Rg.joinO t.1 (node · t) l.1 ?_ _ rfl rfl u.1 (x _)⟩
  have := u.1.1; generalize Nm.id _ = i, W _ = w at y this; induction y with | mk a _ ih => exact .mk ⟨CipherLift.holdsB h a.1, a.2⟩ (l.2 _ this _ _) (fun y _ => x y) fun y m c => ih y m c.1
end Gc
namespace Gt
variable (g : Gt)
def gc : Gc := ⟨g.R, litPlain, g.X, fun i => if g.wd i then g.xb i else fun _ => false, g.cap, g.F, g.a⟩
variable {g} (t : g.ok = true)
include t
/-- The registry's test suffices for the form with any compression function c. Check's keys are free, and at c = BLAKE3 the hypothesis Opens is the good event of the step. -/
theorem gc_ok : g.gc.Ok := ⟨okR_ok (sp t).1, fun i m => (Bool.and_eq_true_iff.1 ((sp t).2.2 i m)).1⟩
theorem gc_top {r i} (h : g.top r i = true) (kk : ℕ → ℕ → ℕ → ℕ → Dg) : Top g.R (fun i j => let e := (spec g.S i).e; narrow g.k (text (kk i j) (spOf e)) e[0]!) r i := by
  obtain ⟨m, u, -⟩ := of_decide_eq_true h; obtain ⟨s, n, rfl, e⟩ := row t m; obtain ⟨-, -, -, N, x, y, z, -⟩ := okR_root (sp t).1 n (e ▸ u); have a := (tops (fun _ _ => True) t h).1
  exact ⟨a.1, fun _ => by simp only [e]; rw [← z, ← show N.nb = s.e[0]! from congrArg (·.nb) z]; exact narrow_ok (R := g.R) x y a.1.2.1 _ _, a.2.2⟩
theorem gc_opens {Ex B n} {X : Nm → Asg} (x : g.R.Acc B n → g.R.Named B n (X n)) : g.R.Opens (g.gc.rd realC Ex) B (fun n => (g.rd Ex).nar n.id (X n)) n := fun a => (Rg.opens (reads Ex t) a.1 (x a)).imp_left fun r =>
  ⟨r.1, fun j l => ⟨fun o => ((r.2.1 j l).1 o).imp fun _ y => ⟨real_graph _ _ _ _ _ _ _ y.1, y.2⟩, (r.2.1 j l).2⟩, by have := r.2.2; dsimp only [gc]; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]⟩
end Gt
#print axioms Gc.bytes
#print axioms Gc.join
#print axioms Gt.gc_top
#print axioms Gt.gc_opens
end RecursiveGate
