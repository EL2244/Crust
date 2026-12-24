import TwinCircuits.DerivationToLedger
import TwinCircuits.CheckOnBytes
import TwinCircuits.TwinFileMeaning
/-! A twin's tree is a derivation for the ledger, or one of its tables holds a preimage of tau, the public constant of the simulation trapdoor. No probability is involved. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf TwinCircuits.FileTests RecursiveVerifier.ProductDecider
open CompiledCircuits.Cfg (Asg)
section
variable {r u : ℕ → ℕ} {b b' : ByteArray} {w : Asg}
omit S
theorem fix_eq {x} (h : spCols x = false) : fix r w x = w x := by simp only [spCols, decide_eq_false_iff_not, not_or] at h; rw [fix, if_neg h.1, via, if_neg h.2]
theorem fix_bk {Lg j} (h : BK Lg (RowChecker.blk w j)) : BK Lg (RowChecker.blk (fix r w) j) := by
  cases j; swap; · rwa [show RowChecker.blk (fix r w) _ = RowChecker.blk w _ from funext fun _ => fix_eq (decide_eq_false (by omega))]
  have e : ∀ i, (RowChecker.blk (fix r w) 0 167).getLsbD i = false := fun _ => BitVec.getLsbD_zero
  exact ⟨fun o => (nomatch (e _).symm.trans o), fun _ _ o => (nomatch (e _).symm.trans o), h.2.2⟩
theorem lc_eq {v : Asg} {l : Lc} (h : ∀ e ∈ l, v e.1 = w e.1) : lcv v l = lcv w l := (congrArg _ (map_id' l).symm).trans (lcv_cg (ν := fun x => x) h)
theorem dot_eq {v : Asg} : ∀ {l : List (Lc × Lc)}, (∀ e ∈ l.flatMap fun p => p.1 ++ p.2, v e.1 = w e.1) → dotv v l = dotv w l
  | [], _ => rfl
  | _ :: _, h => by simp only [flatMap_cons, forall_mem_append] at h; rw [dotv, dotv, lc_eq h.1.1, lc_eq h.1.2, dot_eq h.2]
theorem tie_iff : (∀ x ∈ tie u, x.Holds w) ↔ ∀ j < 4, w (169 + j) = w (u j) := by simp only [tie, forall_mem_map, mem_range, holds_toRow, holds_eq, ev_vr]
attribute [local irreducible] tableC offs wd matC in
theorem view (h : viewOk r u b b' = true) (s : (glueC b').Sat w) : (glueC b).Sat (fix r w) := by
  simp only [viewOk, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, mem_range] at h; obtain ⟨⟨t, n⟩, h⟩ := h
  replace t := tie_iff.1 fun x m => tableC_holds s x (t x m)
  have e : ∀ q < 32, ∀ j, lcv (fix r w) (matC b (offs b) (nc b) q j) = lcv w (matC b' (offs b') (nc b') q j) := fun q l j => by
    have g : ∀ b, matC b (offs b) (nc b) q j = Gm b q j := fun _ => (if_pos l).symm
    obtain y | y := allM_ok h l j; swap; · rw [g, g, TwinCircuits.FileTests.Gm_nil y, TwinCircuits.FileTests.Gm_nil (n q l ▸ y)]; rfl
    simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at y
    rw [g b, ← lcv_cg (ν := via r) (v := w) fun e m => (if_neg (y.1 e m)).symm, ← RowChecker.lcv_norm, y.2, RowChecker.lcv_norm]
    exact lcv_cg fun e _ => by unfold via; split; exacts [(t _ (by omega)).symm.trans (congrArg w (by omega)), rfl]
  have f : ∀ l : List ℕ, (∀ q ∈ l, q < 32) → l.foldl (fun m s => max m (nr b (offs b) s)) 0 = l.foldl (fun m s => max m (nr b' (offs b') s)) 0 := fun l a => foldl_ext _ _ _ fun _ q m => by rw [n q (a q m)]
  simp only [glueC, Glue.Sat, forall_mem_map, nr, nc] at s f e ⊢
  rw [f _ (by decide), f _ (by decide), f _ (by decide)]; simp (disch := omega) only [e]
  refine ⟨s.1, s.2.1, fun j m => .trans ?_ (s.2.2 j m)⟩
  simp (disch := omega) only [range_succ, range_zero, nil_append, cons_append, map_cons, map_nil, dotv, e]
end
theorem dg4 (l : List K) (o) : dg l o = dg ((l.drop o).take 4) 0 := by simp [dg, getElem?_take]
variable {c : CompiledCircuits.Cfg} {z : Fs} {r u : ℕ → ℕ → ℕ} {y : ℕ → ByteArray} {F : ℕ → List ℕ} {i : ℕ} {w : Asg}
theorem RL.dedup [DecidableEq (ℕ × Asg)] : ∀ {l}, RL z l → RL z l.dedup
  | [], _ => trivial
  | x :: l, h => by
    by_cases m : x ∈ l; exact dedup_cons_of_mem m ▸ h.2.dedup
    rw [dedup_cons_of_notMem m]; exact ⟨fun s m => (h.1 s m).imp fun _ => .imp_left mem_dedup.2, h.2.dedup⟩
/-- the twin's files -/
def tw (z : Fs) (y : ℕ → ByteArray) : Fs := { z with b := fun i => if wide i then z.b i else y i }
variable (k : seeOk z r y u F = true) (m : i ∈ ids)
include k m
attribute [local irreducible] viewOk glueC tableC in
theorem see (q : Rows (tw z y).b z.d.xb i w) : RowsT c z r i (fix (r i) w) := by
  replace k := (Bool.and_eq_true_iff.1 (all_eq_true.1 k i m)).1; have a := fun j l => fix_bk (r := r i) (q.2.1 j l); unfold RowsT
  cases n : wide i <;> simp only [n, Bool.false_eq_true, ite_true, ite_false] at k ⊢
  · exact ⟨q.1, a, (if_neg (by simp [n])).mpr (view k (by simpa only [tw, n, Bool.false_eq_true, ite_false] using q.2.2))⟩
  have s := satW (c := c) (p := true) (b := z.b) ⟨q.1, q.2.1, by simpa only [tw, n, ite_true] using q.2.2⟩ n
  refine ⟨q.1, a, fun x v => (Array.mem_append.1 v).elim (fun v => ?_) fun v => tie_iff.2 (fun j l => ?_) x (mem_toArray.1 v)⟩
  · obtain ⟨v, o⟩ := Array.mem_filter.1 v; simp only [TwinCircuits.FileTests.cols, all_map, all_append, Bool.and_eq_true, all_eq_true, Function.comp, Bool.not_eq_true'] at o
    exact (dot_eq fun e m => fix_eq (o.2 e m)).trans ((s.2.2 x v).trans (lc_eq fun e m => (fix_eq (o.1 e m)).symm))
  have := of_decide_eq_true (all_eq_true.1 k j (mem_range.2 l)); show fix .. = fix ..
  rw [fix_eq (x := r i j) (decide_eq_false (by omega)), fix, if_neg (by omega), via, if_pos (by omega), Nat.add_sub_cancel_left]
theorem see_root {o} (h : o = 0 ∨ ∃ j < (kids i).length, o = 4 + 10 * j) : rootP z (i, fix (r i) w) o = dg ((F i).map w) o := by
  have := of_decide_eq_true (all_eq_true.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 k i m)).2 o (mem_cons.2 (h.imp_right fun ⟨j, l, e⟩ => mem_map.2 ⟨j, mem_range.2 l, e.symm⟩)))
  rw [rootP, dg4, dg4 (map w _), ← map_drop, ← map_take, ← map_drop, ← map_take, ← this.1]; exact congrArg (dg · 0) (map_congr_left fun x v => fix_eq (by simpa using all_eq_true.1 this.2 x v))
end CompiledCircuits.DerivationTables
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits List DerivationTables Finset
open ChildLayoutSteps (Cell)
variable (g : Gt) (kg : Bool) (O : Wi → Cell) (Ex : ℕ → Asg → Prop) (D : Finset (Wi × Cell))
/-- The table uses the simulation trapdoor: one of its hash calls, computed as code, returns the public constant tau. -/
def Tp (i : ℕ) (w : Asg) : Prop := ∃ s, g.Calls i w (0, NodeText.lfK 33 27, s, g.X.kt, ⟨255, 0, 0, 0⟩) ∧ realC 0 (NodeText.lfK 33 27) s g.X.kt ⟨255, 0, 0, 0⟩ = (g.X.t0, g.X.t1)
/-- each child is a later member -/
def NL : List Nm → Prop
  | [] => True
  | x :: l => (∀ y ∈ (g.rdT kg O Ex).kd x.id (g.tab D x), y ∈ l) ∧ NL l
variable {g kg O Ex D}
theorem NL.app {b} (h : g.NL kg O Ex D b) : ∀ {a}, g.NL kg O Ex D a → g.NL kg O Ex D (a ++ b)
  | [], _ => h
  | _ :: _, k => ⟨fun y m => mem_append_left _ (k.1 y m), h.app k.2⟩
attribute [local irreducible] Fine rdT tab Rg.Acc Shown in
theorem nms {S n} (s : g.Steps kg D) (c : g.Closed kg O Ex D S) (m : S n) (a : g.R.Acc (· ∈ D) n) : ∃ L, g.NL kg O Ex D (n :: L) ∧ ∀ y ∈ n :: L, Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg O Ex).kd a.id (g.tab D a)) n y ∧ g.Fine kg O Ex D y := by
  induction n using s.1.induction with | _ n i =>
  obtain ⟨h, k⟩ := c n m a; obtain ⟨f, e⟩ := (s.2 n a).2 O Ex h
  choose! L p q using fun y u => i y (e y u).2.2 (k y u) (e y u).1
  refine ⟨((g.rdT kg O Ex).kd n.id (g.tab D n)).flatMap fun y => y :: L y, ⟨fun y u => mem_flatMap.2 ⟨y, u, .head _⟩, ?_⟩, forall_mem_cons.2 ⟨⟨.refl, f⟩, forall_mem_flatMap.2 fun y u _ v => (q y u _ v).imp_left (.head u)⟩⟩
  generalize (g.rdT kg O Ex).kd n.id (g.tab D n) = ks at p; induction ks with
  | nil => trivial
  | cons y ks j => exact (j fun y m => p y (.tail _ m)).app (p y (.head _))
attribute [local irreducible] GenericNodeText.txt tab Rg.Acc Shown Rows Ls shOf in
/-- the ports show the root of the name, or the trapdoor call, and the roots of the children -/
theorem Fine.ports {n} (f : g.Fine kg O Ex D n) : let w := g.tab D n; let p := CompiledCircuits.dg ((g.F n.id).map w); (p 0 = CompiledCircuits.dg n.m 6 ∨ g.Tp n.id w) ∧
    ∀ j < (g.R.kids n.id).length, ∃ y ∈ (g.rdT kg O Ex).kd n.id w, y.id ∈ (g.R.kids n.id).getD j [] ∧ p (4 + 10 * j) = CompiledCircuits.dg y.m 6 := by
  obtain ⟨-, -, -, e, -, ⟨-, -, -, a, q, -⟩, -, p⟩ := f; dsimp only; rw [← p]
  refine ⟨a.imp (fun a => a.symm.trans ?_) fun a => ⟨_, a.2⟩, fun j l => ?_⟩; swap
  · rw [← e]; show _ = CompiledCircuits.dg (GenericNodeText.hd ..) 6; rw [GenericNodeText.hd, CompiledCircuits.dg, GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega)]; rfl
  have l1 : j < (GenericNodeText.nd (tvT kg) g.R g.X n.id).kids.length := by rwa [GenericNodeText.nd, length_map]
  have l2 := q.length_eq ▸ l1; have k := (q.get l1 l2).1.2.2.1
  refine ⟨_, mem_map_of_mem (get_mem _ ⟨j, l2⟩), by simpa [GenericNodeText.nd, l] using k, ?_⟩
  rw [GenericNodeText.ports, NodeText.vk, map_append, map_flatMap]; simp only [append_assoc, map_append]
  exact (dg_at (a := NodeText.V4 _ (FrameRows.v4 300)) (f := fun x : GenericNodeText.Kd => NodeText.V4 _ (NodeText.q4 x.m 6)) (fun _ => rfl) (getElem?_eq_getElem l2)).trans (NodeText.WideChildren.V4_q4 (fun _ => NodeText.v_gk ..) _)
variable [DerivationTables.Shp] (g D) (z : Fs) (y : ℕ → ByteArray) (r : ℕ → ℕ → ℕ)
/-- the ledger's view of the named table -/
noncomputable def seen (n : Nm) : ℕ × Asg := (n.id, fix (r n.id) (g.tab D n))
/-- g has the ids, slots and rows of the registry on the files y -/
def FitT : Prop := ∀ i ∈ g.R.ids, i ∈ ids ∧ g.kids i = DerivationTables.kids i ∧ ∀ w, g.Rows i w → DerivationTables.Rows (tw z y).b z.d.xb i w
variable {g D z y r} {c : CompiledCircuits.Cfg} {u sv tb}
theorem fitT (f : fitB = true) (t : g.okT kg = true) (e : g.S = reg (tw z y).b ∧ g.kids = DerivationTables.kids ∧ g.xb = z.d.xb) : g.FitT z y := fun i m => by
  have m : i ∈ ids := by obtain ⟨s, a, rfl⟩ := ids_mem.1 m; obtain ⟨j, b, rfl⟩ := List.mem_map.1 (mem_toArray.1 (e.1 ▸ a)); exact b
  have v : DerivationTables.sp (tw z y).b i ∈ g.S := e.1 ▸ mem_toArray.2 (mem_map_of_mem m); have s : spec g.S i = DerivationTables.sp (tw z y).b i := spec_mem (regOk_sp (okB_sp (okR_b (spT t).1)).1).2.2.2 v
  have q := of_decide_eq_true (all_eq_true.1 f _ m); refine ⟨m, congrFun e.2.1 i, fun w r => ?_⟩
  unfold Rows cap wd at r; rwa [s, show (DerivationTables.sp _ i).wide = _ from q.1, show capE (DerivationTables.sp _ i).e - zbE (DerivationTables.sp _ i).e = _ from q.2, show g.R.C i = _ from (okB_id (okR_b (spT t).1) v).1.1, e.2.2] at r
open Classical in
attribute [local irreducible] tab Tp RowsT His rootP DerivationTables.kids DerivationTables.fix okT seeOk Rows DerivationTables.Rows rdT in
/-- Derivation or trapdoor: the views of the distinct tables below an accepted stamp, no more of them than entries of the log, form a derivation of its root, or one of the tables uses the trapdoor -/
theorem der {S n} (f : g.FitT z y) (k : seeOk z r y u g.F = true) : g.Ends kg D → g.Closed kg O Ex D S → S n → g.R.Acc (· ∈ D) n → 4 < n.id → (∀ x, g.Fine kg O Ex D x → His c z sv x.id (g.seen D r x).2 (tb x.id (g.seen D r x).2)) →
    ∃ L : List Nm, (∀ x ∈ L, Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg O Ex).kd a.id (g.tab D a)) n x ∧ g.Fine kg O Ex D x) ∧ let l := (L.map (g.seen D r)).dedup; l.length ≤ #D ∧ ((∃ x ∈ L, g.Tp x.id (g.tab D x)) ∨ Der c z r sv tb l (CompiledCircuits.dg n.m 6)) := by
  intro ⟨⟨s, T, b, e⟩, _⟩ cl m ac p h; obtain ⟨L, q, v⟩ := nms s cl m ac; have i : ∀ x ∈ n :: L, x.id ∈ ids := fun x m => (f _ (v x m).2.1.1.1).1
  refine ⟨_, v, (card_toFinset _).ge.trans ((card_le_card (t := T.image fun x => (x.1, fix (r x.1) x.2)) fun x m => ?_).trans (card_image_le.trans b)), or_iff_not_imp_left.2 fun nt => ?_⟩
  · obtain ⟨x, j, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_image_of_mem _ (e x (v x j).2.1.1)
  have o : ∀ x ∈ n :: L, rootP z (g.seen D r x) 0 = CompiledCircuits.dg x.m 6 := fun x m => (see_root k (i x m) (.inl rfl)).trans ((v x m).2.ports.1.resolve_right fun j => nt ⟨x, m, j⟩)
  refine ⟨fun x m => ?_, RL.dedup ?_, _, mem_dedup.2 (mem_map_of_mem (.head _)), p, (o _ (.head _)).symm⟩
  · obtain ⟨x, j, rfl⟩ := List.mem_map.1 (mem_dedup.1 m); exact ⟨⟨i x j, see k (i x j) ((f _ (v x j).2.1.1.1).2.2 _ (v x j).2.2.1.1)⟩, h x (v x j).2⟩
  replace v := fun x m => (v x m).2; generalize n :: L = M at q v i o; clear nt; induction M with
  | nil => trivial
  | cons x M ih =>
    refine ⟨fun j l => ?_, ih q.2 (fun x m => v x (.tail _ m)) (fun x m => i x (.tail _ m)) fun x m => o x (.tail _ m)⟩
    have p := (v x (.head _)).ports.2; rw [show g.R.kids x.id = _ from (f _ (v x (.head _)).1.1.1).2.1] at p; obtain ⟨w, w1, w2, w3⟩ := p j l
    exact ⟨_, mem_map_of_mem (q.1 w w1), w2, (see_root k (i x (.head _)) (.inr ⟨j, l, rfl⟩)).trans (w3.trans (o w (.tail _ (q.1 w w1))).symm)⟩
#print axioms der
end RecursiveGate.Gt
