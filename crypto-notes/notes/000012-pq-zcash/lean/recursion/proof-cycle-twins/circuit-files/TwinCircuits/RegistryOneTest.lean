import TwinCircuits.StarProperty
import RecursiveGate.GateAnyCompression
/-! The twin registry under one test: openT, starT and joinT on a log of whole messages. No chance is stated. -/
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider LedgerRules.BackendDecider CompiledCircuits TwinCircuits
open RecursiveGate.RootCheck (wi)
variable (g : Gt) (kg : Bool) (O : Wi → ChildLayoutSteps.Cell) (Ex : ℕ → Asg → Prop) (B : Log Wi ChildLayoutSteps.Cell) (X : Nm → Asg) (i : ℕ) (w : Asg)
def oneT (R : Rg) (i : ℕ) : Bool := twinOk kg R g.X i (if g.wd i then g.xb i else fun _ => false) (g.cap i) (g.F i) (g.a i) && (!g.wd i || CarryBlocks.wideOk (g.xb i) (g.ct i) (R.C i) (g.cap i))
/-- The test of the twin files: Gt.ok with gates -/
def okT : Bool := (g.S.all fun s => g.X.lo s.id = s.r0 ∧ g.X.hi s.id = s.r1 ∧ g.X.dom s.id = s.e[6]! / 2 ^ 32) && okR g.key g.k g.S g.kids && (blkEq g.k && CarryBlocks.wideEq g.k) && let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); let R := Rg.of g.key g.k g.S g.kids (memo t shOf); R.ids.all (g.oneT kg R)
def prs := TwinCircuits.prs kg g.R g.X i (g.a i) w
def True' : Prop := ∀ p ∈ g.prs kg i w, p.md = false → p.Tru O
def nar (v : Asg) : Asg := if g.wd i then CarryBlocks.rdW (g.xb i) (g.ct i) v else v
noncomputable def rdT : Rd := let L := fun i w => Ls kg g.R g.X i (g.a i) w O
  ⟨fun i w => g.Rows i w ∧ g.True' kg O i w, fun _ v => v, L, Ex, g.F, fun i => GenericNodeText.hd (tvT kg) g.R g.X i (g.a i) realC, fun i w => kdT kg g.R g.X i (g.a i) w realC O (L i w)⟩
/-- the pairs of the table are true and in B -/
def Shown : Prop := (g.True' kg O i w ∧ ∀ e, (g.rdT kg O Ex).Ms i w e → B e) ∧ Ex i w
/-- and so for X's tables of accepted children: it ends -/
inductive UnT : ℕ → Asg → Prop
  | mk {j v} : g.Shown kg O Ex B j v → (∀ y ∈ (g.rdT kg O Ex).kd j v, g.R.Acc B y → UnT y.id (g.nar y.id (X y))) → UnT j v
variable {g kg O Ex B X i w} (t : g.okT kg = true)
include t
theorem spT : okR g.key g.k g.S g.kids = true ∧ (blkEq g.k = true ∧ CarryBlocks.wideEq g.k = true) ∧ ∀ i ∈ g.R.ids, g.oneT kg g.R i = true := by simp only [okT, memo_eq, Bool.and_eq_true, List.all_eq_true] at t; exact ⟨t.1.1.2, t.1.2, t.2⟩
attribute [local irreducible] twinOk CarryBlocks.wideOk CarryBlocks.wideEq blkEq tableC glueC CarryBlocks.rdW kdT GenericNodeText.hd shOf Ls TwinCircuits.prs
/-- As in Gt.reads: bit rows are kept, so a named table has true blocks -/
theorem openT {n v} (m : n.id ∈ g.R.ids) (x : g.R.Named B n v) : g.Rows n.id (g.nar n.id v) ∧ Rg.Shows n (g.nar n.id v) := by
  obtain ⟨_, _, -, e, r, -⟩ := x; rw [e] at r; generalize n.id = i at m r ⊢
  obtain ⟨a, b, c⟩ := spT t; have o : g.R.Ok := okR_ok a; obtain ⟨-, d⟩ := Bool.and_eq_true_iff.1 (c i m); obtain ⟨s, n, rfl⟩ := ids_mem.1 m; have e := spec_mem (regOk_sp (okB_sp (okR_b a)).1).2.2.2 n; obtain ⟨p, q, -⟩ := okB_id (okR_b a) n
  have l : ∀ j < g.cap s.id, j + (g.R.s s.id).zb < 2 ^ (g.R.s s.id).nb := fun j l => by rw [cap, e, ← q.2.2.2] at l; exact (Nat.add_lt_of_lt_sub l).trans_le q.2.2.1
  have k := (o.2.2 _ m).2.2.1; have u : (g.R.sh s.id).isRight = g.wd s.id := by rw [wd, e]; exact p.2.2.2.2.1
  unfold Rg.kl at r; simp only [nar, Rows]; cases y : g.R.sh s.id <;> rw [y] at r u <;> simp only [← u, Sum.isRight, Bool.false_eq_true, if_true, if_false] at d ⊢
  · have := rows_end b.1 k r; exact ⟨⟨r.1 0 (by omega), fun j x => this.2.1 j (l j x), this.2.2⟩, r.1⟩
  · exact open_wide b.2 o.2.1 k d (by have z := (o.2.2 _ m).2.1; rw [y] at z; rw [show (g.R.s s.id).zb = 0 by simp only [Rg.s, y, Shp.zb, Sum.elim_inr, z.2.2.2.1.1]; rfl, cap, e]; exact (Nat.sub_le ..).trans q.2.2.1) r rfl
/-- the star property under the test -/
theorem starT (m : i ∈ g.R.ids) (w) (r : (g.rdT kg O Ex).Rows i w) : let T := g.rdT kg O Ex; g.R.Node (T.Ms i w) i (T.kd i w) (T.F i) w (T.hd i w) :=
  star (Bool.and_eq_true_iff.1 ((spT t).2.2 i m)).1 (okR_ok (spT t).1) real_graph r.1.1 r.1.2.1 (by have := r.1.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]) r.2
/-- for the twin: on a log with the step events, an accepted run whose named tables show their pairs, down to an end, heads a tree -/
theorem joinT {n} (l : g.R.Last B) (f : g.R.Finds B X) (a : g.R.Acc B n) (u : g.UnT kg O Ex B X n.id (g.nar n.id (X n))) : g.R.Tree (g.rdT kg O Ex) B (fun y => g.nar y.id (X y)) n := by
  have p : ∀ y, (g.R.Acc B y → g.UnT kg O Ex B X y.id (g.nar y.id (X y))) → g.R.Opens (g.rdT kg O Ex) B (fun y => g.nar y.id (X y)) y := fun y u a => (openT t a.1 (f y a)).imp_left fun r => ⟨r, by cases u a with | mk h => exact h.1.1⟩
  refine Rg.joinO (okR_ok (spT t).1) (fun _ => starT t) l.1 ?_ n rfl rfl a (p n fun _ => u)
  have := a.1; generalize n.id = i, g.nar _ _ = w at u this; induction u with | mk h k ih => exact .mk ⟨h.1.2, h.2⟩ (l.2 _ this _ _) (fun y m => p y (k y m)) fun y m c => ih y m c c.1
#print axioms starT
#print axioms joinT
end RecursiveGate.Gt
