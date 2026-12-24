import LedgerRules.PrunedValidatorRefines
import LedgerRules.KindMapTree
import LedgerRules.DigestSolvency
import CellSpec.AbsenceNode
import DigestLedgerStamps.UpdateNodeSoundness
import DigestLedgerStamps.ExactPoolEquality
import DigestLedgerStamps.PathExistence
/-! The pruned validator on stamps. No step assumes Acc, ClearingLeaf or U on a validator digest: it has a map view v that holds its own inputs (stmt, cl, U) as leaves, and v's root is the root of a tree pf of valid assignments of checked circuits.
Left as hypotheses (Pf.OK, Pf.root, Stamp: the recursion): a join node outputs H_st of its children's roots; a clearing node's d is the digest of a cell proof it verified and its out is the map leaf; an update node's public digest is opened under H_agg, the root at words 6-9; v.val = pf.root. -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
/-- a clearing node (one child): dump, checker output, assignment -/
structure XN where
  (o zb cap : Nat)
  g : Glue
  cols : Array Nat
  find : RowChecker.Row → Nat
  (c nh : Nat)
  (dd out : D Kv)
  ex : Wv → ClearedLeafRows.FW
  st : Leaf.St
  w : Wv
inductive Src | cell (p : CC) | clr (p : CC) (k : Clr) | upd (c' dp per : Nat) (u : ClearedLeafRows.UW)
inductive ST | leaf (s : Src) | opq (x : Dg) | node (a b : ST)
/-- an update node -/
structure UN where
  (o zb cap : Nat)
  g : Glue
  cols : Array Nat
  find : RowChecker.Row → Nat
  (c d per np ni : Nat)
  (jump ix : Nat → Nat → Nat)
  outs : Nat → Nat
  (lg id nz : Nat)
  m0 : List K
  ex : (Nat → Wv → ClearedLeafRows.UW) × D Kv × D Kv
  st : Leaf.St
  w : Wv
  /-- the words by which the parent (or the validator) opens the node's public digest -/
  pm : List K
  /-- the tree of digests that the node hashes over its items -/
  T : ST
inductive Pf | cell (p : CC) | clearing (p : CC) (n : XN) | upd (n : UN) | pad (x : Dg) | join (a b : Pf)
variable (C : CEnv) (c : Nat)
def Src.inp : Src → List K
  | cell p => p.x'.l
  | clr p k => clM k.c' p.Y k.nf0 k.rt0 k.nf1 k.rt1
  | upd c' _ per u => uM (u.run 0) (u.run per) (ClearedLeafRows.Hkd C.G u.key per) per c'
def ST.mp : ST → Mp | leaf s => .leaf (s.inp C) | opq x => .opq x | node a b => .node a.mp b.mp
def ST.srcs : ST → List Src | leaf s => [s] | opq _ => [] | node a b => a.srcs ++ b.srcs
def ST.ht : ST → Nat | node a b => max a.ht b.ht + 1 | _ => 0
def UN.src (n : UN) (it : Nat) : Src := .upd n.c n.d (2 * n.per) (n.ex.1 it n.w)
/-- a tree of height <= k over the node's own items, with value x -/
def UN.Tree (n : UN) (k : Nat) (x : Dg) (T : ST) : Prop := T.ht ≤ k ∧ (T.mp C).val C.G = x ∧ (T.mp C).op = [] ∧ ∀ s ∈ T.srcs, ∃ it < n.ni, s = n.src it
def Pf.root : Pf → Dg
  | cell p => p.Y | clearing _ n => n.out.e n.w | upd n => ofL (n.pm.drop 6) | pad x => x
  | join a b => Cell.H C.G "st" (a.root.l ++ b.root.l)
def CC.Ok (p : CC) : Prop := C.lists p.alg p.id ∧ C.Acc p.alg p.id p.y p.x' p.u
/-- The last clause for an update node only names the field T, which may be any tree over the node's items with its root. -/
def Pf.OK : Pf → Prop
  | cell p => p.Ok C
  | clearing p n => p.Ok C ∧ ClearedLeafRows.checkX C.G n.o n.zb n.cap (tableK n.g) n.cols n.find n.c n.nh = .ok ((n.dd, n.out, n.ex), n.st) ∧ n.c ≤ 68 ∧
      ClearedLeafRows.ValidW n.o n.zb n.cap n.g n.w ∧ n.dd.e n.w = p.Y
  | upd n => ClearedLeafRows.SharedGadgets.checkN C.G n.o n.zb n.cap (tableK n.g) n.cols n.find n.c n.d n.per n.np n.ni n.jump n.ix n.outs n.lg n.id n.nz n.m0 = .ok (n.ex, n.st) ∧
      0 < n.ni ∧ (n.c + n.d ≤ 85 ∧ 2 * n.per < 2 ^ 32) ∧ ClearedLeafRows.SharedGadgets.ValidW n.o n.zb n.cap n.g n.w ∧
      (⟨n.w (n.o + 1), n.w (n.o + 2), n.w (n.o + 3), n.w (n.o + 4)⟩ : Dg) = ClearedLeafRows.Hagg C.G n.pm ∧
      ∀ T, n.Tree C n.lg (n.ex.2.2.e n.w) T → n.Tree C n.lg (n.ex.2.2.e n.w) n.T
  | pad x => x = Z
  | join a b => a.OK ∧ b.OK
def UN.am (n : UN) : List K := [n64 n.id, 1] ++ (n.ex.2.1.e n.w).l ++ (n.ex.2.2.e n.w).l ++ (List.replicate n.nz 0 ++ n.m0)
/-- two distinct inputs of H_agg with the same value (pm and am of an update node) -/
def Pf.agg : Pf → Prop
  | upd n => n.pm ≠ n.am ∧ ClearedLeafRows.Hagg C.G n.pm = ClearedLeafRows.Hagg C.G n.am
  | join a b => a.agg ∨ b.agg
  | _ => False
def Src.td : Src → Prop | cell p => ev C.G (tdQ p.u) = Z | _ => False
def XN.clr (n : XN) : Clr := let f := n.ex n.w; ⟨false, false, n.c, f.nf0, f.rt0, f.nf1, f.rt1, f.u0, f.u1⟩
/-- the map inputs read from the assignments -/
def Pf.st : Pf → ST
  | cell p => .leaf (.cell p)
  | clearing p n => if n.out.e n.w = p.Y then .leaf (.cell p) else .leaf (.clr p n.clr)
  | upd n => n.T
  | pad x => .opq x
  | join a b => .node a.st b.st
def Stamp (v : Mp) (pf : Pf) : Prop := pf.OK C ∧ v.val C.G = pf.root C ∧ ∀ m ∈ v.lv, m.length ≠ 8
/-- an H_st input of the view collides with one of the assignments, or hashes to a pad value; or a cell's witness holds a preimage of zero (the simulation trapdoor); or H_agg collides -/
def MapEsc (v : Mp) (pf : Pf) : Prop := (∃ a ∈ v.ins C.G, ∃ b ∈ ((pf.st).mp C).ins C.G, Cell.Col C.G "st" a b) ∨
  (∃ a ∈ v.ins C.G, Cell.H C.G "st" a ∈ ((pf.st).mp C).op) ∨ (∃ s ∈ (pf.st).srcs, s.td C) ∨ pf.agg C
def Pf.pick (pf : Pf) (m : List K) : Option Src := (pf.st).srcs.find? (·.inp C = m)
/-- ghost fields of a cell -/
def CC.gh (x : CC) : (Nat × Nat) × Nat × (Nat → K) × Cell.Stmt K × Cell.Wit := (x.alg, x.id, x.y, x.x', x.u)
/-- The test is the first clause. The second only names the ghost fields (it can always be met: ghost_cells, ghost_item). -/
def PClr (v : Mp) (pf : Pf) (dg : Dg) (x : CC) (e : CE) (p : CC) (k : Clr) : Prop := clV c dg x e k ∈ v.lv ∧
  ∀ p' k', pf.pick C (clV c dg x e k) = some (.clr p' k') → p.gh = p'.gh ∧ k = { k' with e0 := k.e0, e1 := k.e1 }
def PHw (v : Mp) (pf : Pf) (dg : Dg) (x : CC) (e : CE) (j : Bool) : Hw → Prop
  | .node p k => PClr C c v pf dg x e p k ∧ (if j then k.e1 else k.e0) = true
  | h => HwOK C c dg x e j h
def PCells (v : Mp) (pf : Pf) (q : CQ) (t : CTx) (k : Dg × Nat) (E : Nat → CE) : Nat → List CC → Prop
  | _, [] => True
  | i, x :: l => let dg := Cell.Hstmt C.G (t.stmt C k i x).l
    (match (E i).main with
      | none => (t.stmt C k i x).l ∈ v.lv ∧ ∀ p, pf.pick C (t.stmt C k i x).l = some (.cell p) → x.gh = p.gh
      | some m => PClr C c v pf dg x (E i) x m) ∧
    (∀ c' ∈ l.head?, x.lkOut = c'.lkIn) ∧
    (((E i).rt0, (E i).F0, t.h) ∈ (q (shd c x.nf0)).kept ∧ PHw C c v pf dg x (E i) false (E i).h0) ∧
    (((E i).rt1, (E i).F1, t.h) ∈ (q (shd c x.nf1)).kept ∧ PHw C c v pf dg x (E i) true (E i).h1) ∧ PCells v pf q t k E (i + 1) l
def itV (x : Shd) (it : CItem) : List K := uM x.root it.rt' (ClearedLeafRows.Hkd C.G x.key it.n) it.n c
def PItem (v : Mp) (pf : Pf) (t : Nat) (x : Shd) (it : CItem) : Prop := (it.n = 16 ∨ it.n = 256) ∧ it.rt' ≠ Z ∧ ((x.win.drop (x.F - x.base)).take 256).length = 256 ∧
  (∀ k ∈ (x.win.drop (x.F - x.base)).take 256, k.2 + (if it.n = 256 then 128 else 192) ≤ t) ∧ itV C c x it ∈ v.lv ∧
  ∀ a b d u, pf.pick C (itV C c x it) = some (.upd a b d u) → it = { it with c' := a, dp := b, per := d, u := u }
/-- QReach with stamps; B as in QReach, M the map escapes -/
inductive PReach : CLed → CQ → List Qy → Prop → Prop → Prop
  | init : PReach {} (fun _ => { root := ClearedLeafRows.Zl C.G }) [] (ClearedLeafRows.Zl C.G = Z) False
  | tx {s q l B M} (t : CTx) (E : Nat → CE) (v pf) : PReach s q l B M → Stamp C v pf →
      (t.cells ≠ [] ∧ t.h % 8 = 0 ∧ s.ctx.length ≤ t.h + 64 ∧ t.h + 11 ≤ s.ctx.length ∧
        (t.cells.length ≤ 2048 ∧ t.h < 2 ^ 64 ∧ t.phi C (s.c t.h).2 < 2 ^ 51 ∧ t.pub.natAbs < 2 ^ 51) ∧ PCells C c v pf q t (s.c t.h) E 0 t.cells) →
      (t.nfs.Nodup ∧ ∀ x ∈ t.nfs, x ≠ Z ∧ x ∉ (q (shd c x)).win.map (·.1)) →
      PReach (capply C s (.tx t)) (fun a => { q a with win := (q a).win ++ (logOf c a t.nfs).map (·, s.ctx.length) }) (l ++ evQ C s (.tx t))
        (B ∨ QEsc C c s.filed t (s.c t.h) E 0 t.cells) (M ∨ MapEsc C v pf)
  | openOnly {s q l B M} (a b) : PReach s q l B M → CCore C s (.openOnly a b) → PReach (capply C s (.openOnly a b)) q (l ++ evQ C s (.openOnly a b)) B M
  | item {s q l B M} (it : CItem) (v pf) : PReach s q l B M → Stamp C v pf → PItem C c v pf s.ctx.length (q it.s) it →
      PReach s (fun a => if a = it.s then { q a with F := (q a).F + it.n, root := it.rt' } else q a) l (B ∨ ItemEsc C c (logOf c it.s s.filed) (q it.s) it) (M ∨ MapEsc C v pf)
  | close {s q l B M} (m x lay b cl) : PReach s q l B M → CCore C s (.close m x lay b cl) →
      PReach (capply C s (.close m x lay b cl)) (fun a => (q a).close s.ctx.length) (l ++ evQ C s (.close m x lay b cl)) B M
def Src.OK : Src → Prop
  | .cell p => p.Ok C ∧ p.Y = Cell.H C.G "st" p.x'.l
  | .clr p k => p.Ok C ∧ k.c' < 2 ^ 64 ∧ ClearedLeafRows.ClearingLeaf C.G k.c' p.Y (ClearedLeafRows.Hcl C.G (clM k.c' p.Y k.nf0 k.rt0 k.nf1 k.rt1)) k.nf0 k.rt0 k.nf1 k.rt1 k.u0 k.u1
  | .upd a b d u => (a + b ≤ 85 ∧ d < 2 ^ 32) ∧ ClearedLeafRows.U C.G a b d (Cell.H C.G "st" (uM (u.run 0) (u.run d) (ClearedLeafRows.Hkd C.G u.key d) d a)) u
variable {C c}
theorem tr_tree {n : UN} {lf : Nat → Dg} (h : ∀ it < n.ni, lf it = Cell.H C.G "st" ((n.src it).inp C)) : ∀ k x, ClearedLeafRows.SharedGadgets.Tr C.G n.ni lf k x → ∃ T, n.Tree C k x T
  | 0, _, ⟨it, a, e⟩ => ⟨.leaf (n.src it), Nat.le_refl _, (e.trans (h it a)).symm, rfl, fun _ m => ⟨it, a, List.mem_singleton.1 m⟩⟩
  | k+1, x, ⟨a, b, p, q, e⟩ => by
    obtain ⟨A, a1, a2, a3, a4⟩ := tr_tree h k a p
    obtain ⟨B, b1, b2, b3, b4⟩ := tr_tree h k b q
    rcases e with e | e
    · exact ⟨A, by omega, a2.trans e.symm, a3, a4⟩
    · refine ⟨.node A B, by simp only [ST.ht]; omega, ?_, by simp only [ST.mp, Mp.op, a3, b3]; rfl, List.forall_mem_append.2 ⟨a4, b4⟩⟩
      simp only [ST.mp, Mp.val, a2, b2]; exact e.symm
theorem cell_src (ok : C.ok) {p : CC} (a : p.Ok C) (n : ¬ (Src.cell p).td C) : (Src.cell p).OK C := ⟨a, by
  rcases (ok.sound _ _ _ _ _ a.2).2.1 with y | y
  · rw [Hstmt_par] at y; exact y
  · rw [H_par] at y; exact absurd y n⟩
theorem upd_tree {x : UN} (a : (Pf.upd x).OK C) : x.Tree C x.lg (x.ex.2.2.e x.w) x.T :=
  have ⟨u, t, _⟩ := ClearedLeafRows.SharedGadgets.unode_sound C.G a.1 a.2.1 _ a.2.2.2.1
  (tr_tree (n := x) (fun it m => (u it m).1) _ _ t).elim a.2.2.2.2.2
/-- clearing_sound and unode_sound enter here -/
theorem st_ok (ok : C.ok) : ∀ pf : Pf, pf.OK C → (∀ s ∈ (pf.st).srcs, ¬ s.td C) → ¬ pf.agg C → ((pf.st).mp C).val C.G = pf.root C ∧ ∀ s ∈ (pf.st).srcs, s.OK C
  | .cell p, a, n, _ => have := cell_src ok a (n _ (.head _)); ⟨this.2.symm, List.forall_mem_singleton.2 this⟩
  | .pad _, _, _, _ => ⟨rfl, by simp [Pf.st, ST.srcs]⟩
  | .join a b, h, n, g => by
    simp only [Pf.st, ST.srcs, List.forall_mem_append] at n ⊢
    obtain ⟨a1, a2⟩ := st_ok ok a h.1 n.1 fun z => g (.inl z)
    obtain ⟨b1, b2⟩ := st_ok ok b h.2 n.2 fun z => g (.inr z)
    exact ⟨by simp only [ST.mp, Mp.val, Pf.root, a1, b1], a2, b2⟩
  | .clearing p x, ⟨a, h, hc, hw, e⟩, n, _ => by
    have f := ClearedLeafRows.clearing_sound h hc _ hw; rw [e] at f
    simp only [Pf.st] at n ⊢; split
    · next z => rw [if_pos z] at n; have := cell_src ok a (n _ (.head _)); exact ⟨this.2.symm.trans z.symm, List.forall_mem_singleton.2 this⟩
    · next z =>
      have g := f.resolve_left z
      exact ⟨g.1.symm, List.forall_mem_singleton.2 ⟨a, by show x.c < _; omega, .inr ⟨rfl, g.2⟩⟩⟩
  | .upd x, a, _, g => by
    have k := upd_tree a
    obtain ⟨h, hn, b, hw, y, -⟩ := a
    obtain ⟨u, -, hy, -⟩ := ClearedLeafRows.SharedGadgets.unode_sound C.G h hn _ hw
    have e : x.pm = x.am := Decidable.byContradiction fun ne => g ⟨ne, y.symm.trans hy⟩
    refine ⟨k.2.1.trans (by rw [Pf.root, e]; rfl), fun s m => ?_⟩
    obtain ⟨it, i, rfl⟩ := k.2.2.2 s m
    exact ⟨b, rfl, (u it i).2⟩
theorem lv_srcs : ∀ T : ST, (T.mp C).lv = T.srcs.map (·.inp C)
  | .leaf _ => rfl | .opq _ => rfl
  | .node a b => by simp only [ST.mp, Mp.lv, ST.srcs, List.map_append, lv_srcs a, lv_srcs b]
theorem inp_len : ∀ s : Src, (s.inp C).length = match s with | .cell _ => 40 | .clr .. => 21 | .upd .. => 13
  | .cell _ => rfl | .clr .. => rfl | .upd .. => rfl
/-- map_leaf enters here -/
theorem pick_ok (ok : C.ok) {v pf} (S : Stamp C v pf) (n : ¬ MapEsc C v pf) {m} (h : m ∈ v.lv) : ∃ s, pf.pick C m = some s ∧ s.inp C = m ∧ s.OK C := by
  simp only [MapEsc, not_or] at n
  obtain ⟨a, b⟩ := st_ok ok pf S.1 (fun s m z => n.2.2.1 ⟨s, m, z⟩) n.2.2.2
  have := map_leaf C.G v _ S.2.2 (by rw [lv_srcs, List.forall_mem_map]; intro s _; rw [inp_len]; cases s <;> simp) (S.2.1.trans a.symm)
    (fun x p y q z => n.1 ⟨x, p, y, q, z⟩) (fun x p z => n.2.1 ⟨x, p, z⟩) m h
  rw [lv_srcs] at this; obtain ⟨s, p, e⟩ := List.mem_map.1 this
  cases z : pf.pick C m with
  | none => exact absurd (by simpa using e) (List.find?_eq_none.1 z s p)
  | some r => exact ⟨r, rfl, by simpa using List.find?_some z, b r (List.mem_of_find?_eq_some z)⟩
theorem gh_ok {x p : CC} (e : x.gh = p.gh) (a : p.Ok C) : x.Ok C ∧ x.Y = p.Y := by
  simp only [CC.gh, Prod.mk.injEq] at e; simp only [CC.Ok, CC.Y, e] at a ⊢; exact ⟨a, trivial⟩
section
variable (ok : C.ok) {v : Mp} {pf : Pf} (S : Stamp C v pf) (n : ¬ MapEsc C v pf)
include ok S n
theorem pclr {dg x e p k} (a : PClr C c v pf dg x e p k) : C.lists p.alg p.id ∧ ClrOK C c dg x e p k := by
  obtain ⟨s, s1, s2, s3⟩ := pick_ok ok S n a.1
  have l := inp_len (C := C) s; rw [s2] at l
  cases s with
  | cell => cases l
  | upd => cases l
  | clr p' k' =>
    obtain ⟨g, ek⟩ := a.2 _ _ s1
    obtain ⟨o, y⟩ := gh_ok g s3.1
    refine ⟨o.1, o.2, by rw [ek]; exact s3.2.1, ?_⟩
    rw [← s2, y, ek]; exact s3.2.2
theorem phw {dg x e j} : ∀ h, PHw C c v pf dg x e j h → HwOK C c dg x e j h
  | .isZ, a => a | .raw _, a => a
  | .node .., a => ⟨(pclr ok S n a.1).2, a.2⟩
theorem pcells {q t k E} : ∀ l i, PCells C c v pf q t k E i l → QCells C c q t k E i l
  | [], _, _ => trivial
  | x :: l, i, ⟨a1, a2, a3, a4, a5⟩ => by
    refine ⟨?_, a2, ⟨a3.1, phw ok S n _ a3.2⟩, ⟨a4.1, phw ok S n _ a4.2⟩, pcells l _ a5⟩
    revert a1; cases (E i).main with
    | some m => exact fun a => pclr ok S n a
    | none =>
      intro a
      obtain ⟨s, s1, s2, s3⟩ := pick_ok ok S n a.1
      have l := inp_len (C := C) s; rw [s2] at l
      cases s with
      | clr => cases l
      | upd => cases l
      | cell p => obtain ⟨o, y⟩ := gh_ok (a.2 _ s1) s3.1; exact ⟨o.1, o.2, by rw [y, s3.2, ← s2]; rfl⟩
theorem pitem {t x it} (a : PItem C c v pf t x it) : ItemOK C c t x it := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨s, s1, s2, s3⟩ := pick_ok ok S n a5
  have l := inp_len (C := C) s; rw [s2] at l
  cases s with
  | cell => cases l
  | clr => cases l
  | upd a b d u =>
    have e := a6 _ _ _ _ s1
    have z : ClearedLeafRows.HU C.G x.root it.rt' (ClearedLeafRows.Hkd C.G x.key it.n) it.n c = Cell.H C.G "st" (itV C c x it) := rfl
    refine ⟨a1, a2, a3, a4, by rw [e]; exact s3.1, ?_⟩
    rw [z, ← s2, e]; exact s3.2
end
theorem p_q (ok : C.ok) {s q l B M} (r : PReach C c s q l B M) (n : ¬ M) : QReach C c s q l B := by
  induction r with
  | init => exact .init
  | tx t E v pf _ S a b ih => rw [not_or] at n; exact .tx t E (ih n.1) ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, pcells ok S n.2 _ _ a.2.2.2.2.2⟩ b
  | openOnly a b _ x ih => exact .openOnly a b (ih n) x
  | item it v pf _ S a ih => rw [not_or] at n; exact .item it (ih n.1) (pitem ok S n.2 a)
  | close m x lay b cl _ a ih => exact .close m x lay b cl (ih n) a
/-- No double filing from circuits (ok by circ_ok, for circuits with one signature algorithm); the chain is a CReach chain, so every theorem on CReach applies -/
theorem no_double_filing_built (ok : C.ok) (hc : c ≤ 68) {s q l B M} (r : PReach C c s q l B M) :
    M ∨ B ∨ (s.filed.Nodup ∧ CReach C s l ∧ ∀ a, SI C c (q a) (logOf c a s.filed)) :=
  or_iff_not_imp_left.2 fun m => or_iff_not_imp_left.2 fun n => have := qrefine ok hc (p_q ok r m) n; ⟨filed_nodup this.1, this.1, this.2.2⟩
/-- Solvency, no double filing, path existence and nullifier_names_leaf for the stamp validator -/
theorem built_all (ok : C.ok) (hc : c ≤ 68) {s q l B M} (r : PReach C c s q l B M) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    M ∨ B ∨ CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ (Exact C s (l ++ x) ∧ s.filed.Nodup ∧ ∀ nf, nf ≠ Z → nf ∉ s.filed →
      (∃ u, ClearedLeafRows.X C.G c (85 - c) (q (shd c nf)).root nf u) ∧ (∀ k ∈ (q (shd c nf)).kept, ∃ u, ClearedLeafRows.X C.G c (85 - c) k.1 nf u) ∧ nf ∉ (q (shd c nf)).win.map (·.1)) :=
  or_iff_not_imp_left.2 fun m => or_iff_not_imp_left.2 fun n => ((exact_cr ok (qrefine ok hc (p_q ok r m) n).1 x wx).imp_right <| Or.imp_right fun e =>
    ⟨e, (no_double_filing_paths ok hc (p_q ok r m)).resolve_left n⟩)
/-- the exceptional case of a pad is a preimage of zero under K_st -/
theorem op_zero : ∀ pf : Pf, pf.OK C → ∀ x ∈ ((pf.st).mp C).op, x = Z
  | .cell _, _ => by simp [Pf.st, ST.mp, Mp.op]
  | .pad _, h => List.forall_mem_singleton.2 h
  | .join a b, h => List.forall_mem_append.2 ⟨op_zero a h.1, op_zero b h.2⟩
  | .clearing .., _ => by simp only [Pf.st]; split <;> simp [ST.mp, Mp.op]
  | .upd _, a => fun _ m => absurd ((upd_tree a).2.2.1 ▸ m) List.not_mem_nil
/-! The ghost clauses restrict nothing. Under pf = pad Z they are empty (pick_pad), so PCells v (pad Z) and PItem v (pad Z) are the bare wire tests. -/
theorem pick_pad (m) : (Pf.pad Z).pick C m = none := rfl
def CC.set (x p : CC) : CC := { x with alg := p.alg, id := p.id, y := p.y, x' := p.x', u := p.u }
def CC.wire (x : CC) : List Dg := [x.nf0, x.nf1, x.cm0, x.cm1, x.lkIn, x.lkOut]
theorem g0 (o : Option Src) (x : CC) : ∃ g, ∀ p, o = some (.cell p) → g = p := by
  rcases o with _ | p | _ | _
  · exact ⟨x, fun _ h => by cases h⟩
  · exact ⟨p, fun _ h => by cases h; rfl⟩
  · exact ⟨x, fun _ h => by cases h⟩
  · exact ⟨x, fun _ h => by cases h⟩
theorem g1 (o : Option Src) (x : CC) (k : Clr) : ∃ g k', ∀ p k'', o = some (.clr p k'') → g = p ∧ k' = k'' := by
  rcases o with _ | _ | ⟨p, k'⟩ | _
  · exact ⟨x, k, fun _ _ h => by cases h⟩
  · exact ⟨x, k, fun _ _ h => by cases h⟩
  · exact ⟨p, k', fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨x, k, fun _ _ h => by cases h⟩
variable {v : Mp} (pf : Pf)
theorem g_clr {dg x e p k} (a : PClr C c v (.pad Z) dg x e p k) : ∃ g k', (k'.e0 = k.e0 ∧ k'.e1 = k.e1) ∧
    ∀ g' m h0 h1, PClr C c v pf dg (x.set g') { e with main := m, h0 := h0, h1 := h1 } (p.set g) k' := by
  obtain ⟨g, k', h⟩ := g1 (pf.pick C (clV c dg x e k)) p k
  exact ⟨g, { k' with e0 := k.e0, e1 := k.e1 }, ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨a.1, fun p' k'' z => by obtain ⟨rfl, rfl⟩ := h p' k'' z; exact ⟨rfl, rfl⟩⟩⟩
theorem g_hw {dg x e j} : ∀ h, PHw C c v (.pad Z) dg x e j h → ∃ h', ∀ g m h0 h1, PHw C c v pf dg (x.set g) { e with main := m, h0 := h0, h1 := h1 } j h'
  | .isZ, a => ⟨.isZ, fun _ _ _ _ => a⟩
  | .raw u, a => ⟨.raw u, fun _ _ _ _ => a⟩
  | .node p k, a => by
    obtain ⟨g, k', e, h⟩ := g_clr pf a.1
    exact ⟨.node (p.set g) k', fun _ _ _ _ => ⟨h _ _ _ _, by rw [e.1, e.2]; exact a.2⟩⟩
theorem pc_congr {q k} {t t' : CTx} {E E' : Nat → CE} (a : t.stmt C = t'.stmt C) (b : t.h = t'.h) : ∀ l i, (∀ j, i ≤ j → E j = E' j) → PCells C c v pf q t k E i l → PCells C c v pf q t' k E' i l
  | [], _, _, _ => trivial
  | x :: l, i, e, h => by
    simp only [PCells] at h ⊢; rw [← a, ← b, ← e i (Nat.le_refl _)]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, pc_congr a b l _ (fun j p => e j (by omega)) h.2.2.2.2⟩
theorem g_cells {q t k E} : ∀ l i, PCells C c v (.pad Z) q t k E i l → ∃ E' l', l'.map CC.wire = l.map CC.wire ∧ PCells C c v pf q t k E' i l'
  | [], _, _ => ⟨E, [], rfl, trivial⟩
  | x :: l, i, ⟨a1, a2, a3, a4, a5⟩ => by
    obtain ⟨E', l', w, r⟩ := g_cells l _ a5
    obtain ⟨h0, p0⟩ := g_hw pf _ a3.2
    obtain ⟨h1, p1⟩ := g_hw pf _ a4.2
    have mn : ∃ (g : CC) (m : Option Clr), match m with
        | none => (t.stmt C k i x).l ∈ v.lv ∧ ∀ p : CC, pf.pick C (t.stmt C k i x).l = some (Src.cell p) → (x.set g).gh = p.gh
        | some m => PClr C c v pf (Cell.Hstmt C.G (t.stmt C k i x).l) (x.set g) { E i with main := some m, h0 := h0, h1 := h1 } (x.set g) m := by
      split at a1
      · obtain ⟨g, h⟩ := g0 (pf.pick C (t.stmt C k i x).l) x
        exact ⟨g, none, a1.1, fun p z => by cases h p z; rfl⟩
      · obtain ⟨g, k', -, h⟩ := g_clr pf a1; exact ⟨g, some k', h _ _ _ _⟩
    obtain ⟨g, m, mn⟩ := mn
    refine ⟨fun j => if j = i then { E i with main := m, h0 := h0, h1 := h1 } else E' j, x.set g :: l', by rw [List.map_cons, w]; rfl, ?_⟩
    simp only [PCells, if_true]
    refine ⟨by cases m <;> exact mn, fun c' z => ?_, ⟨a3.1, p0 _ _ _ _⟩, ⟨a4.1, p1 _ _ _ _⟩, pc_congr pf rfl rfl _ _ (fun j p => (if_neg (by omega)).symm) r⟩
    cases l' with
    | nil => cases z
    | cons y l' => cases l with
      | nil => cases w
      | cons y' l =>
        cases z; have := (List.cons.inj w).1; simp only [CC.wire, List.cons.injEq] at this
        exact (a2 y' rfl).trans this.2.2.2.2.1.symm
/-- a transaction that passes the wire test has ghost fields that pass PCells -/
theorem ghost_cells {q k E} {t : CTx} (a : PCells C c v (.pad Z) q t k E 0 t.cells) :
    ∃ E' l', l'.map CC.wire = t.cells.map CC.wire ∧ PCells C c v pf q { t with cells := l' } k E' 0 l' := by
  obtain ⟨E', l', w, r⟩ := g_cells pf _ _ a
  have n : l'.length = t.cells.length := by simpa using congrArg List.length w
  exact ⟨E', l', w, pc_congr pf (t := t) (t' := { t with cells := l' }) (by funext k i x; simp only [CTx.stmt, CTx.phi, CTx.pub, n]) rfl _ _ (fun _ _ => rfl) r⟩
theorem ghost_item {t x it} (a : PItem C c v (.pad Z) t x it) : ∃ a b d u, PItem C c v pf t x { it with c' := a, dp := b, per := d, u := u } := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := a
  rcases z : pf.pick C (itV C c x it) with _ | _ | _ | ⟨a, b, d, u⟩
  · exact ⟨0, 0, 0, it.u, a1, a2, a3, a4, a5, fun _ _ _ _ h => by cases z.symm.trans h⟩
  · exact ⟨0, 0, 0, it.u, a1, a2, a3, a4, a5, fun _ _ _ _ h => by cases z.symm.trans h⟩
  · exact ⟨0, 0, 0, it.u, a1, a2, a3, a4, a5, fun _ _ _ _ h => by cases z.symm.trans h⟩
  · exact ⟨a, b, d, u, a1, a2, a3, a4, a5, fun _ _ _ _ h => by cases z.symm.trans h; rfl⟩
end Link
#print axioms Link.built_all
#print axioms Link.ghost_cells
#print axioms Link.ghost_item
#print axioms Link.op_zero
#print axioms Link.p_q
#print axioms Link.no_double_filing_built
