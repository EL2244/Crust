import RecursiveGate.NodeRowsTest
import RecursiveGate.RootCheck
import RecursiveGate.KeyRegistry
import RecursiveGate.WideOpening
import RecursiveGate.ClosedLift
import RecursiveGate.OneTable
/-! One test on the files of a registry, and the ends step and join under it. No chance crosses a node. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.RecursiveRows CompiledCircuits RecursiveGate.RootCheck
open LedgerRules.ChainCircuits (W4 encW)
/-- key, block file, rows with circuit files; advice: slots, frame data, reading of wide files, port columns, layouts -/
structure Gt where
  key : W4
  k : ByteArray
  S : Array Sp
  kids : ℕ → List (List ℕ)
  X : GenericNodeText.Fx
  xb : ℕ → ℕ → Bool
  ct : ℕ → CarryBlocks.Ct
  F : ℕ → List ℕ
  a : ℕ → NodeText.S → GenericNodeText.AdC
namespace Gt
variable (g : Gt) (i : ℕ) (w : Asg) (Ex : ℕ → Asg → Prop)
def R : Rg := rgOf g.key g.k g.S g.kids
def cap : ℕ := capE (spec g.S i).e - zbE (spec g.S i).e
def wd : Bool := (spec g.S i).wide
def one (R : Rg) (i : ℕ) : Bool := GenericNodeText.nodeOk tv R g.X i (if g.wd i then g.xb i else fun _ => false) (g.cap i) (g.F i) (g.a i) && (!g.wd i || CarryBlocks.wideOk (g.xb i) (g.ct i) (R.C i) (g.cap i))
/-- The test: key, files, shapes; both block matrices; the text of each node; its band and domain are the hashed ones -/
def ok : Bool := (g.S.all fun s => g.X.lo s.id = s.r0 ∧ g.X.hi s.id = s.r1 ∧ g.X.dom s.id = s.e[6]! / 2 ^ 32) && okR g.key g.k g.S g.kids && (blkEq g.k && CarryBlocks.wideEq g.k) && let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); let R := Rg.of g.key g.k g.S g.kids (memo t shOf); R.ids.all (g.one R)
/-- blocks are true BLAKE3 calls, the file's rows hold -/
def Rows : Prop := w 168 = 1#64 ∧ (∀ j < g.cap i, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) ∧ if g.wd i then ∀ r ∈ tableC (g.R.C i), (WideChildrenModel.ren (g.xb i) r).Holds w else (glueC (g.R.C i)).Sat w
def Calls : Cu → Prop := GenericNodeText.On (Blk (g.cap i) w)
noncomputable def rd : Rd := ⟨g.Rows, fun i v => if g.wd i then CarryBlocks.rdW (g.xb i) (g.ct i) v else v, fun i w => WB realC (g.Calls i w), Ex, g.F, fun i => GenericNodeText.hd tv g.R g.X i (g.a i) realC, fun i w => GenericNodeText.kd tv g.R g.X i (g.a i) realC w (g.Calls i w)⟩
/-- the compiled verifier of a narrow id -/
def V (i rank : ℕ) : Vr := let e := (spec g.S i).e; narrow g.k (prep (encW g.key) rank (spOf e)) e[0]!
def top (r : Rgy) (i : ℕ) : Bool := i ∈ g.R.ids ∧ g.wd i = false ∧ r.key = encW g.key ∧ r.n = 10 + 3 * (g.R.np i + 1) ∧ 128 < r.n ∧ r.n ≤ 256
/-- D holds the block calls of the table and of X's tables below it: it ends -/
inductive Un (D : Finset (Rows.In × ChildLayoutSteps.Cell)) (X : Nm → Asg) : ℕ → Asg → Prop
  | mk {j v} : (∀ u, g.Calls j v u → CipherLift.Has D u) ∧ Ex j v → (∀ y ∈ (g.rd Ex).kd j v, Un D X y.id ((g.rd Ex).nar y.id (X y))) → Un D X j v
/-- The tree: the head shows n's statement, each slot is shown further down, each member is named and meets its rows -/
def End (B : Log Wi ChildLayoutSteps.Cell) (X : Nm → Asg) (n : Nm) (v : Asg) : Prop := Rg.Shows n v ∧ ∃ L, (g.rd Ex).Lk ((n.id, v) :: L) ∧ ∀ y ∈ (n.id, v) :: L, g.R.In (g.rd Ex) B X (n.id, v) y
/-- the frame of each table with rows: id, hashed band, header under ka, root or trapdoor call, children's ids, keys and ranks; public words; ports -/
def Frame : Prop := let ρ := GenericNodeText.env tv g.R g.X i (g.a i) realC w; let y := (GenericNodeText.txt tv g.R g.X i).1; (g.X.lo i = (spec g.S i).r0 ∧ g.X.hi i = (spec g.S i).r1) ∧
    GenericNodeText.NodeOk ρ (g.Calls i w) g.R i (GenericNodeText.nd tv g.R g.X i) y.1 y.2 ∧ (Leaf.d4 w 169 = NodeText.V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ NodeText.vk ρ (GenericNodeText.ports y.2) = (g.F i).map w
variable {g i w} (t : g.ok = true)
include t
theorem sp : okR g.key g.k g.S g.kids = true ∧ (blkEq g.k = true ∧ CarryBlocks.wideEq g.k = true) ∧ ∀ i ∈ g.R.ids, g.one g.R i = true := by simp only [ok, memo_eq, Bool.and_eq_true, List.all_eq_true] at t; exact ⟨t.1.1.2, t.1.2, t.2⟩
theorem row (m : i ∈ g.R.ids) : ∃ s ∈ g.S, s.id = i ∧ spec g.S i = s := have ⟨s, a, b⟩ := ids_mem.1 m; ⟨s, a, b, b ▸ spec_mem (regOk_sp (okB_sp (okR_b (sp t).1)).1).2.2.2 a⟩
attribute [local irreducible] GenericNodeText.nodeOk CarryBlocks.wideOk CarryBlocks.wideEq blkEq tableC glueC CarryBlocks.rdW GenericNodeText.kd GenericNodeText.hd shOf
theorem reads : g.R.Reads (g.rd Ex) := fun i m => by
  obtain ⟨a, b, c⟩ := sp t; have o : g.R.Ok := okR_ok a; obtain ⟨c, d⟩ := Bool.and_eq_true_iff.1 (c i m); obtain ⟨s, n, rfl, e⟩ := row t m; obtain ⟨p, q, -⟩ := okB_id (okR_b a) n
  refine ⟨fun w r => GenericNodeText.node_end (tv_ok o) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) c r.1 (blk_bk r.2.1) (by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]), fun n v r => ?_⟩
  have l : ∀ j < g.cap s.id, j + (g.R.s s.id).zb < 2 ^ (g.R.s s.id).nb := fun j l => by rw [cap, e, ← q.2.2.2] at l; exact (Nat.add_lt_of_lt_sub l).trans_le q.2.2.1
  have k := (o.2.2 _ m).2.2.1; have u : (g.R.sh s.id).isRight = g.wd s.id := by rw [wd, e]; exact p.2.2.2.2.1
  unfold Rg.kl at r; simp only [rd, Rows]; cases y : g.R.sh s.id <;> rw [y] at r u <;> simp only [← u, Sum.isRight, Bool.false_eq_true, if_true, if_false] at d ⊢
  · have := rows_end b.1 k r; exact ⟨⟨r.1 0 (by omega), fun j x => this.2.1 j (l j x), this.2.2⟩, r.1⟩
  · exact open_wide b.2 o.2.1 k d (by have z := (o.2.2 _ m).2.1; rw [y] at z; rw [show (g.R.s s.id).zb = 0 by simp only [Rg.s, y, Shp.zb, Sum.elim_inr, z.2.2.2.1.1]; rfl, cap, e]; exact (Nat.sub_le ..).trans q.2.2.1) r rfl
theorem frames (m : i ∈ g.R.ids) (r : g.Rows i w) : g.Frame i w := by
  refine ⟨?_, GenericNodeText.node_ok (tv_ok (okR_ok (sp t).1)) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (Bool.and_eq_true_iff.1 ((sp t).2.2 i m)).1 r.1 (blk_bk r.2.1) (by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this])⟩
  obtain ⟨s, n, rfl, e⟩ := row t m; simp only [ok, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at t; rw [e]; exact (t.1.1.1 s n).imp_right (·.1)
theorem tops {r} (h : g.top r i = true) : Top g.R g.V r i ∧ (g.rd Ex).nar i = id := by
  obtain ⟨m, u, a, b, -, c⟩ := of_decide_eq_true h; obtain ⟨s, n, rfl, e⟩ := row t m; obtain ⟨-, q, p, -⟩ := okB_id (okR_b (sp t).1) n; have k := okB_k (okR_b (sp t).1)
  obtain ⟨-, -, -, N, x, y, z, -⟩ := okR_root (sp t).1 n (e ▸ u)
  exact ⟨⟨⟨⟨m, p.2.1, p.2.2.1⟩, k, q.1, fun j _ => q.2.1 j⟩, fun _ => by rw [V, e, ← z, ← show N.nb = s.e[0]! from congrArg (·.nb) z]; exact narrow_ok (R := g.R) x y k _ _, a, b, by omega⟩, funext fun _ => if_neg (by simp [u])⟩
/-- STEP: one ideal cipher, both ways, any Q -/
theorem step (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ¬ ((∃ X, g.R.Finds (· ∈ CipherLift.W D) X) ∧ g.R.Last (· ∈ CipherLift.W D))) ∅ Q (BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256)) :=
  CipherLift.Rare.imp (fun _ => mt (.imp_left Rg.finds)) (CipherLift.good_rare (okR_ok (sp t).1) Q)
variable {Ex} {r : Rgy} {o e} {X : Nm → Asg}
/-- JOIN on bytes, pool and block form, any oracle h for Check, good events at the visited nodes only -/
theorem bytesL {h one many blk s} (f : [r.top, one, many].all (g.top r) = true) (c : check h e o r one many (Vf h g.R g.V) blk s = true) : ∃ a ws, parse s = some (a, ws) ∧ form o r blk a ws e = true ∧
    let n := name h g.R g.V e o r one many blk a ws; ∀ B v, ¬ sig.Col B → (∀ x ∈ calls h g.R g.V e o r one many blk a ws, Has h B x) → g.R.Named B n v → g.R.Gd (g.rd Ex) B X n.id v → n.id = idH r one many blk ws ∧ g.End Ex B X n v := by
  have f := fun i m => tops Ex t (List.all_eq_true.1 f i m); obtain ⟨a, ws, p, q, u⟩ := check_ok (fun i m => (f i m).1) c
  refine ⟨a, ws, p, q, fun B v l b x y => ?_⟩; obtain ⟨j, u, -⟩ := u B b
  have z := (f (idH r one many blk ws) (by unfold idH; split_ifs <;> simp)).2; rw [← j] at z
  have := Rg.joinL (okR_ok (sp t).1) (reads Ex t) l u x (by rw [z]; exact y); rw [z] at this; exact ⟨j, this⟩
variable {P p} (f : g.top r r.top = true) (c : nodeR o P r true e (Vf (xof realC) g.R g.V) p = true)
include f c
local notation "n" => name (xof realC) g.R g.V e o r 0 0 true (anc o p) (opens o P p)
local notation "C" => calls (xof realC) g.R g.V e o r 0 0 true (anc o p) (opens o P p)
/-- the join in the design's node -/
theorem nodeL {B v} (l : ¬ sig.Col B) (b : ∀ x ∈ C, B (wi x, xo realC (wi x))) (x : g.R.Acc B n → g.R.Named B n v) (y : g.R.Gd (g.rd Ex) B X r.top v) : ((n).id = r.top ∧ uD (n).d = digest o r true (anc o p) (opens o P p) e) ∧ g.R.Named B n v ∧ g.End Ex B X n v := by
  obtain ⟨a, z⟩ := tops Ex t f; obtain ⟨j, d, u, -⟩ := nodeR_ok rfl a (of_decide_eq_true f).2.2.2.2 c b; rw [← j] at z y
  have := Rg.joinL (okR_ok (sp t).1) (reads Ex t) l u (x u) (by rw [z]; exact y); rw [z] at this; exact ⟨⟨j, d⟩, x u, this⟩
/-- JOIN: a log D of single calls that shows real BLAKE3, decodes (the event of step), holds Check's calls and the block calls of the tables, and unfolds finitely -/
theorem join {D} (s : CipherLift.Shows D realC) (x : g.R.Finds (· ∈ CipherLift.W D) X) (l : g.R.Last (· ∈ CipherLift.W D)) (b : ∀ x ∈ C, WB realC (CipherLift.Has D) (wi x, xo realC (wi x))) (y : g.Un Ex D X r.top (X n)) :
    ((n).id = r.top ∧ uD (n).d = digest o r true (anc o p) (opens o P p) e) ∧ g.R.Named (· ∈ CipherLift.W D) n (X n) ∧ g.End Ex (· ∈ CipherLift.W D) X n (X n) := by
  refine nodeL t f c l.1 (fun x m => CipherLift.holds s (b x m)) (x _) (Rg.Unf.gd l x ?_ (of_decide_eq_true f).1)
  generalize r.top = i, X n = w at y; induction y with | mk a _ ih => exact .mk ⟨CipherLift.holdsB s a.1, a.2⟩ ih
#print axioms frames
#print axioms step
#print axioms bytesL
#print axioms join
end Gt
open DerivationTables
variable [S : DerivationTables.Shp] (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (ct : ℕ → CarryBlocks.Ct) (a : ℕ → NodeText.S → GenericNodeText.AdC) (key : W4)
/-- the hash-signer registry, any numbers -/
def gtH : Gt := ⟨key, z.k, reg z.b, kids, { fxH c with lo := rk, hi := rk, dom := fun i => (shape i)[6]! / 2 ^ 32 }, z.d.xb, ct, fun i => pc (z.d.f i), a⟩
def fitB : Bool := ids.all fun i => decide ((shape i)[8]! = 7) = DerivationTables.wide i ∧ capE (shape i) - zbE (shape i) = cap i
/-- the design's Tree less its head; G holds the calls of each file of pay's size -/
def TrH (G : CompiledCircuits.Cfg.Lg) (l : List (ℕ × Asg)) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ (cap x.1 = cap 5 → Logs G x.2)) ∧ FrameRows.Links (l.map (ob c z.b z.d.f true))
variable {c z ct a key}
theorem TrH.tree {G v L} (h : TrH c z G ((65, v) :: L)) : Tree c z ((65, v) :: L) G (Leaf.d4 v 169) := ⟨fun x m => (h.1 x m).imp_right fun u j => u (by rcases j with j | j <;> rw [j]; exact S.ok.2.1), h.2, _, .head _, rfl⟩
theorem endH (f : fitB = true) (t : (gtH c z ct a key).ok = true) {G B X Ex b l} : let g := gtH c z ct a key; (∀ i w, g.cap i = cap 5 → Ex i w → Logs G w) → (g.rd Ex).Lk l → (∀ y ∈ l, g.R.In (g.rd Ex) B X b y) → TrH c z G l := by
  intro g lg k y
  have lk : ∀ {l : List _}, (g.rd Ex).Lk l → FrameRows.Links (l.map (ob c z.b z.d.f true)) := fun {l} h => by
    induction l with | nil => trivial | cons _ _ j => exact ⟨fun _ s m => have ⟨_, u, e⟩ := h.1 s m; ⟨_, List.mem_map_of_mem u, e⟩, j h.2⟩
  refine ⟨fun x m => ?_, lk k⟩
  obtain ⟨-, u, r, -, d⟩ := y x m; have u' : sp z.b x.1 ∈ g.S := List.mem_toArray.2 (List.mem_map_of_mem u); have e : spec g.S x.1 = sp z.b x.1 := spec_mem (regOk_sp (okB_sp (okR_b (Gt.sp t).1)).1).2.2.2 u'
  have q := of_decide_eq_true (List.all_eq_true.1 f _ u)
  refine ⟨⟨u, ?_⟩, fun j => lg _ _ (by rw [Gt.cap, e]; exact q.2.trans j) d.ex⟩; replace r : g.Rows _ _ := r; unfold Gt.Rows Gt.cap Gt.wd at r; rwa [e, show (sp z.b x.1).wide = _ from q.1, show capE (sp z.b x.1).e - zbE (sp z.b x.1).e = _ from q.2, show g.R.C x.1 = z.b x.1 from (okB_id (okR_b (Gt.sp t).1) u').1.1] at r
#print axioms endH
end RecursiveGate
