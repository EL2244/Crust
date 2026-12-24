import LedgerRules.DigestConsensusModel
import CellSpec.InsertionStep
/-! The pruned validator on real digests, with the relations that the built nodes enforce (ClearingLeaf, U, X). It refines the unpruned set. Hashes are in the standard mode; the node's c is its own constant c', tied by the first word of cl and of U. -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
abbrev RR (C : CEnv) (c : Nat) (L : List Dg) : Dg := ClearedLeafRows.R C.G (86 - c) c L
def shd (c : Nat) (k : Dg) : List Nat := (List.range c).map (ClearedLeafRows.digit k)
def logOf (c : Nat) (s : List Nat) (f : List Dg) : List Dg := f.filter (shd c · = s)
structure Shd where
  F : Nat := 0
  root : Dg
  kept : List (Dg × Nat × Nat) := []   -- root, F, after block
  base : Nat := 0
  win : List (Dg × Nat) := []
abbrev CQ := List Nat → Shd
def CC.Y (c : CC) : Dg := ⟨c.y 1, c.y 2, c.y 3, c.y 4⟩
/-- a cleared map leaf: its bits, and what the node witnessed -/
structure Clr where
  (e0 e1 : Bool)
  c' : Nat
  (nf0 rt0 nf1 rt1 : Dg)
  (u0 u1 : ClearedLeafRows.XW)
inductive Hw | isZ | raw (u : ClearedLeafRows.XW) | node (p : CC) (k : Clr)
/-- the clearing evidence of a cell; (rt, F) name the kept pairs -/
structure CE where
  main : Option Clr
  (rt0 rt1 : Dg)
  (F0 F1 : Nat)
  (h0 h1 : Hw)
variable (C : CEnv) (c : Nat)
def clM (c : Nat) (dg nf0 rt0 nf1 rt1 : Dg) : List K := [n64 c] ++ dg.l ++ nf0.l ++ rt0.l ++ nf1.l ++ rt1.l
/-- the validator's input of H_cl -/
def clV (dg : Dg) (x : CC) (e : CE) (k : Clr) : List K := clM c dg x.nf0 (if k.e0 then e.rt0 else Z) x.nf1 (if k.e1 then e.rt1 else Z)
/-- d' is the leaf of a node that verified the cell proof p -/
def ClrOK (dg : Dg) (x : CC) (e : CE) (p : CC) (k : Clr) : Prop := C.Acc p.alg p.id p.y p.x' p.u ∧ k.c' < 2 ^ 64 ∧
  ClearedLeafRows.ClearingLeaf C.G k.c' p.Y (ClearedLeafRows.Hcl C.G (clV c dg x e k)) k.nf0 k.rt0 k.nf1 k.rt1 k.u0 k.u1
/-- a collision under K_st, of a statement (320 B) with an input of cl (168 B) or of two inputs of cl; or a preimage of zero (the simulation trapdoor) -/
def ClrEsc (dg : Dg) (x : CC) (e : CE) (p : CC) (k : Clr) : Prop := Cell.Col C.G "st" p.x'.l (clV c dg x e k) ∨ ev C.G (tdQ p.u) = Z ∨
  Cell.Col C.G "st" (clV c dg x e k) (clM k.c' p.Y k.nf0 k.rt0 k.nf1 k.rt1)
def u00 : ClearedLeafRows.XW := ⟨0, (Z, Z, Z), fun _ => (Z, Z, Z)⟩
def Hw.path (j : Bool) : Hw → ClearedLeafRows.XW | isZ => u00 | raw u => u | node _ k => if j then k.u1 else k.u0
def HwOK (dg : Dg) (x : CC) (e : CE) (j : Bool) : Hw → Prop
  | .isZ => (if j then e.rt1 else e.rt0) = ClearedLeafRows.Zl C.G
  | .raw u => ClearedLeafRows.X C.G c (85 - c) (if j then e.rt1 else e.rt0) (if j then x.nf1 else x.nf0) u
  | .node p k => ClrOK C c dg x e p k ∧ (if j then k.e1 else k.e0) = true
def HwEsc (dg : Dg) (x : CC) (e : CE) : Hw → Prop
  | .node p k => ClrEsc C c dg x e p k
  | _ => False
/-- the per-cell tests, with clearing evidence -/
def QCells (q : CQ) (t : CTx) (k : Dg × Nat) (E : Nat → CE) : Nat → List CC → Prop
  | _, [] => True
  | i, x :: l => let dg := Cell.Hstmt C.G (t.stmt C k i x).l
    (C.lists x.alg x.id ∧ match (E i).main with | none => C.Acc x.alg x.id x.y x.x' x.u ∧ x.Y = dg | some m => ClrOK C c dg x (E i) x m) ∧
    (∀ c' ∈ l.head?, x.lkOut = c'.lkIn) ∧
    (((E i).rt0, (E i).F0, t.h) ∈ (q (shd c x.nf0)).kept ∧ HwOK C c dg x (E i) false (E i).h0) ∧
    (((E i).rt1, (E i).F1, t.h) ∈ (q (shd c x.nf1)).kept ∧ HwOK C c dg x (E i) true (E i).h1) ∧ QCells q t k E (i + 1) l
/-- the named collisions: f is the list of all filed nullifiers (read here only) -/
def QEsc (f : List Dg) (t : CTx) (k : Dg × Nat) (E : Nat → CE) : Nat → List CC → Prop
  | _, [] => False
  | i, x :: l => let dg := Cell.Hstmt C.G (t.stmt C k i x).l
    (∃ m ∈ (E i).main, ClrEsc C c dg x (E i) x m) ∨ HwEsc C c dg x (E i) (E i).h0 ∨ HwEsc C c dg x (E i) (E i).h1 ∨
    ClearedLeafRows.CollL C.G c x.nf0 ((logOf c (shd c x.nf0) f).take (E i).F0) ((E i).h0.path false) ∨
    ClearedLeafRows.CollL C.G c x.nf1 ((logOf c (shd c x.nf1) f).take (E i).F1) ((E i).h1.path true) ∨ QEsc f t k E (i + 1) l
/-- an update item; c', dp, per (its key count) are the constants of the update circuit -/
structure CItem where
  s : List Nat
  n : Nat
  rt' : Dg
  (c' dp per : Nat)
  u : ClearedLeafRows.UW
def Shd.key (x : Shd) (i : Nat) : Dg := ((x.win.drop (x.F - x.base)).map (·.1)).getD i Z
def uM (rt rt' kd : Dg) (n c : Nat) : List K := [n64 (n + 2 ^ 32 * c)] ++ rt.l ++ rt'.l ++ kd.l
/-- an update item is valid -/
def ItemOK (t : Nat) (x : Shd) (it : CItem) : Prop := (it.n = 16 ∨ it.n = 256) ∧ it.rt' ≠ Z ∧ ((x.win.drop (x.F - x.base)).take 256).length = 256 ∧
  (∀ k ∈ (x.win.drop (x.F - x.base)).take 256, k.2 + (if it.n = 256 then 128 else 192) ≤ t) ∧ (it.c' + it.dp ≤ 85 ∧ it.per < 2 ^ 32) ∧
  ClearedLeafRows.U C.G it.c' it.dp it.per (ClearedLeafRows.HU C.G x.root it.rt' (ClearedLeafRows.Hkd C.G x.key it.n) it.n c) it.u
/-- two inputs of H_U, two key lists of kd, or a trie collision -/
def ItemEsc (L : List Dg) (x : Shd) (it : CItem) : Prop :=
  Cell.Col C.G "st" (uM x.root it.rt' (ClearedLeafRows.Hkd C.G x.key it.n) it.n c) (uM (it.u.run 0) (it.u.run it.per) (ClearedLeafRows.Hkd C.G it.u.key it.per) it.per it.c') ∨
  (ClearedLeafRows.keys x.key it.n ≠ ClearedLeafRows.keys it.u.key it.n ∧ ClearedLeafRows.KHw (Cell.kd C.G "kd") (ClearedLeafRows.keys x.key it.n) = ClearedLeafRows.KHw (Cell.kd C.G "kd") (ClearedLeafRows.keys it.u.key it.n)) ∨
  ∃ i < it.n, ClearedLeafRows.CollL C.G c (it.u.key i) (L.take (x.F + i)) (it.u.wit i) ∨
    ∃ j < c + it.dp, ∃ a ∈ ClearedLeafRows.lvI C.G (ClearedLeafRows.digit (it.u.key i) j) ((it.u.wit i).p j) (ClearedLeafRows.Zl C.G), ∃ n < 3, ClearedLeafRows.Clash C.G a ((ClearedLeafRows.E C.G n).l ++ (ClearedLeafRows.E C.G n).l)
def leastF (F : Nat) : List (Dg × Nat × Nat) → Nat | [] => F | k :: l => min k.2.1 (leastF F l)
/-- end of block t: snapshot on the grid, keep the last 8, cut the window -/
def Shd.close (t : Nat) (x : Shd) : Shd :=
  let kept := (if t % 8 = 0 then (x.root, x.F, t) :: x.kept else x.kept).filter (t + 1 ≤ ·.2.2 + 64)
  { x with kept := kept, base := leastF x.F kept, win := x.win.drop (leastF x.F kept - x.base) }
/-- The validity tests never read s.filed. The last index collects the named collisions, and the case that the empty trie's root, H_qt(96 zero bytes), is 0 (Zl_test rules that out on network "test"). Items that pass ItemOK may come at any point, uncapped. -/
inductive QReach : CLed → CQ → List Qy → Prop → Prop
  | init : QReach {} (fun _ => { root := ClearedLeafRows.Zl C.G }) [] (ClearedLeafRows.Zl C.G = Z)
  | tx {s q l B} (t : CTx) (E : Nat → CE) : QReach s q l B →
      (t.cells ≠ [] ∧ t.h % 8 = 0 ∧ s.ctx.length ≤ t.h + 64 ∧ t.h + 11 ≤ s.ctx.length ∧
        (t.cells.length ≤ 2048 ∧ t.h < 2 ^ 64 ∧ t.phi C (s.c t.h).2 < 2 ^ 51 ∧ t.pub.natAbs < 2 ^ 51) ∧ QCells C c q t (s.c t.h) E 0 t.cells) →
      (t.nfs.Nodup ∧ ∀ x ∈ t.nfs, x ≠ Z ∧ x ∉ (q (shd c x)).win.map (·.1)) →
      QReach (capply C s (.tx t)) (fun a => { q a with win := (q a).win ++ (logOf c a t.nfs).map (·, s.ctx.length) }) (l ++ evQ C s (.tx t))
        (B ∨ QEsc C c s.filed t (s.c t.h) E 0 t.cells)
  | openOnly {s q l B} (a b) : QReach s q l B → CCore C s (.openOnly a b) → QReach (capply C s (.openOnly a b)) q (l ++ evQ C s (.openOnly a b)) B
  | item {s q l B} (it : CItem) : QReach s q l B → ItemOK C c s.ctx.length (q it.s) it →
      QReach s (fun a => if a = it.s then { q a with F := (q a).F + it.n, root := it.rt' } else q a) l (B ∨ ItemEsc C c (logOf c it.s s.filed) (q it.s) it)
  | close {s q l B} (m x lay b cl) : QReach s q l B → CCore C s (.close m x lay b cl) →
      QReach (capply C s (.close m x lay b cl)) (fun a => (q a).close s.ctx.length) (l ++ evQ C s (.close m x lay b cl)) B

structure SI (x : Shd) (L : List Dg) : Prop where
  win : x.win.map (·.1) = L.drop x.base
  le : x.base ≤ x.F ∧ x.F ≤ L.length
  root : x.root = RR C c (L.take x.F) ∧ x.root ≠ Z
  kept : ∀ k ∈ x.kept, x.base ≤ k.2.1 ∧ k.2.1 ≤ L.length ∧ k.1 = RR C c (L.take k.2.1) ∧ k.1 ≠ Z
theorem Zl_test : ClearedLeafRows.Zl ⟨"test", 0, 0, 0, 0, fun _ => 0⟩ ≠ Z := by decide +kernel
variable {C c}
theorem X_absent {P c d rt k u L} (hc : c + d ≤ 85) (x : ClearedLeafRows.X P c d rt k u) (r : rt = ClearedLeafRows.R P (86 - c) c L) : k ∉ L ∨ ClearedLeafRows.CollL P c k L u :=
  or_iff_not_imp_right.2 fun n m => n (ClearedLeafRows.X_excludes P hc (r ▸ x) m)
theorem keys_inj {f g : Nat → Dg} : ∀ n, ClearedLeafRows.keys f n = ClearedLeafRows.keys g n → ∀ i < n, f i = g i
  | 0, _ => by simp
  | n+1, e => by
    simp only [ClearedLeafRows.keys, List.range_succ, List.flatMap_append, List.flatMap_singleton] at e
    obtain ⟨a, b⟩ := List.append_inj' e rfl
    intro i hi; by_cases z : i = n
    · subst z; exact Cell.l_inj1 b
    · exact keys_inj n a i (by omega)
theorem clM_inj {n n'} {a b c d e a' b' c' d' e' : Dg} (h : clM n a b c d e = clM n' a' b' c' d' e') : n64 n = n64 n' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  simp only [clM, D.l, List.cons_append, List.nil_append, List.cons.injEq] at h; simp only [D.ext_iff, h, and_self]
theorem clr_sound (ok : C.ok) (hc : c ≤ 68) {dg x e p k} (a : ClrOK C c dg x e p k) (n : ¬ ClrEsc C c dg x e p k) : p.Y = dg ∧
    (k.e0 → e.rt0 ≠ Z → ClearedLeafRows.X C.G c 17 e.rt0 x.nf0 k.u0) ∧ (k.e1 → e.rt1 ≠ Z → ClearedLeafRows.X C.G c 17 e.rt1 x.nf1 k.u1) := by
  simp only [ClrEsc, not_or] at n
  rcases a.2.2 with z | ⟨z, x0, x1⟩
  · rcases (ok.sound _ _ _ _ _ a.1).2.1 with y | y
    · rw [Hstmt_par] at y
      exact absurd ⟨fun t => by have := congrArg List.length t; simp [Cell.Stmt.l, clV, clM, D.l] at this, y.symm.trans z.symm⟩ n.1
    · rw [H_par] at y; exact absurd y n.2.1
  · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := clM_inj (Decidable.byContradiction fun ne => n.2.2 ⟨ne, z⟩)
    have a0 := congrArg BitVec.toNat a0; rw [nn (by omega), nn a.2.1] at a0
    rw [← a0, ← a2, ← a3] at x0; rw [← a0, ← a4, ← a5] at x1
    exact ⟨a1.symm, fun t => by rwa [if_pos t] at x0, fun t => by rwa [if_pos t] at x1⟩
theorem hw_sound (ok : C.ok) (hc : c ≤ 68) {dg x e j hw L} (a : HwOK C c dg x e j hw) (n : ¬ HwEsc C c dg x e hw) (nz : (if j then x.nf1 else x.nf0) ≠ Z)
    (r : (if j then e.rt1 else e.rt0) = RR C c L ∧ (if j then e.rt1 else e.rt0) ≠ Z) (m : ¬ ClearedLeafRows.CollL C.G c (if j then x.nf1 else x.nf0) L (hw.path j)) :
    (if j then x.nf1 else x.nf0) ∉ L := by
  cases hw with
  | isZ => exact (X_absent (c := c) (d := 0) (u := u00) (by omega) ⟨Nat.le_refl _, Eq.symm a, nz.symm, nz.symm, nz.symm⟩ r.1).resolve_right m
  | raw u => exact (X_absent (by omega) a r.1).resolve_right m
  | node p k =>
    obtain ⟨-, x0, x1⟩ := clr_sound ok hc a.1 n
    cases j
    · exact (X_absent (by omega) (x0 a.2 r.2) r.1).resolve_right m
    · exact (X_absent (by omega) (x1 a.2 r.2) r.1).resolve_right m
theorem not_filed {x : Shd} {f nf k} (I : SI C c x (logOf c (shd c nf) f)) (m : k ∈ x.kept) (a : nf ∉ (logOf c (shd c nf) f).take k.2.1) (b : nf ∉ x.win.map (·.1)) : nf ∉ f := fun z => by
  have z : nf ∈ logOf c (shd c nf) f := List.mem_filter.2 ⟨z, by simp⟩
  rw [← List.take_append_drop x.base (logOf ..), List.mem_append, ← I.win] at z
  exact a ((List.take_subset_take_left _ (I.kept k m).1) (z.resolve_right b))
theorem qcells_sound (ok : C.ok) (hc : c ≤ 68) {q f t k E} (I : ∀ a, SI C c (q a) (logOf c a f)) : ∀ i l, QCells C c q t k E i l → ¬ QEsc C c f t k E i l →
    (∀ x ∈ l.flatMap fun c => [c.nf0, c.nf1], x ≠ Z ∧ x ∉ (q (shd c x)).win.map (·.1)) → t.Cells C k i l ∧ ∀ x ∈ l.flatMap fun c => [c.nf0, c.nf1], x ∉ f
  | _, [], _, _, _ => ⟨trivial, by simp⟩
  | i, x :: l, ⟨⟨a0, a1⟩, a2, a3, a4, a5⟩, n, w => by
    simp only [QEsc, not_or] at n
    simp only [List.flatMap_cons, List.forall_mem_append, List.forall_mem_cons] at w ⊢
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
    obtain ⟨r1, r2⟩ := qcells_sound ok hc I _ l a5 n6 w.2
    refine ⟨⟨⟨a0, ?_⟩, a2, r1⟩, ⟨?_, ?_, by simp⟩, r2⟩
    · rw [Hstmt_par]; split at a1
      · exact a1
      · next m e => exact ⟨a1.1, (clr_sound ok hc a1 fun z => n1 ⟨m, e, z⟩).1⟩
    · exact not_filed (I _) a3.1 (hw_sound (j := false) ok hc a3.2 n2 w.1.1.1 ((I _).kept _ a3.1).2.2 n4) w.1.1.2
    · exact not_filed (I _) a4.1 (hw_sound (j := true) ok hc a4.2 n3 w.1.2.1.1 ((I _).kept _ a4.1).2.2 n5) w.1.2.1.2
theorem item_sound (hc : c ≤ 68) {t x it L} (I : SI C c x L) (nz : Z ∉ L) (a : ItemOK C c t x it) (n : ¬ ItemEsc C c L x it) :
    SI C c { x with F := x.F + it.n, root := it.rt' } L := by
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := a
  simp only [ItemEsc, not_or] at n
  obtain ⟨n1, n2, n3⟩ := n
  have e := Decidable.byContradiction fun ne => n1 ⟨ne, a6⟩
  have e : n64 (it.n + 2 ^ 32 * c) = n64 (it.per + 2 ^ 32 * it.c') ∧ x.root = it.u.run 0 ∧ it.rt' = it.u.run it.per ∧
      ClearedLeafRows.Hkd C.G x.key it.n = ClearedLeafRows.Hkd C.G it.u.key it.per := by
    simp only [uM, D.l, List.cons_append, List.nil_append, List.cons.injEq] at e; simp only [D.ext_iff, e, and_self]
  obtain ⟨e1, e2, e3, e4⟩ := e
  have e1 := congrArg BitVec.toNat e1
  rw [nn (by omega), nn (by omega)] at e1
  obtain ⟨p1, p2⟩ : it.per = it.n ∧ it.c' = c := by omega
  rw [p1] at e3 e4 a7; rw [p2] at a5 a7
  have le := I.le
  have dr : (x.win.drop (x.F - x.base)).map (·.1) = L.drop x.F := by rw [List.map_drop, I.win, List.drop_drop]; congr 1; omega
  have len : x.F + 256 ≤ L.length := by
    have := congrArg List.length dr; simp only [List.length_map, List.length_take, List.length_drop] at this a3; omega
  have run : ∀ i ≤ it.n, it.u.run i = RR C c (L.take (x.F + i)) := fun i hi => by
    induction i with
    | zero => exact e2.symm.trans I.root.1
    | succ i ih =>
      have k : it.u.key i = L[x.F + i]'(by omega) := by
        rw [← keys_inj _ (Decidable.byContradiction fun ne => n2 ⟨ne, e4⟩) i hi, Shd.key, dr]
        simp [List.getD, List.getElem?_eq_getElem (show x.F + i < L.length by omega)]
      rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega), ← k]
      have w := a7 i hi; rw [ih (by omega)] at w
      exact ((ClearedLeafRows.ins_R C.G a5.1 w fun z => nz (List.mem_of_mem_take z)).resolve_right fun z => n3 ⟨i, hi, z.imp_right fun ⟨j, a, b⟩ => ⟨j, a, b.named⟩⟩).2
  exact ⟨I.win, ⟨by show x.base ≤ x.F + _; omega, by show x.F + _ ≤ _; omega⟩, ⟨e3.trans (run _ (Nat.le_refl _)), a2⟩, I.kept⟩
theorem least_le (F) : ∀ l, leastF F l ≤ F ∧ (∀ k ∈ l, leastF F l ≤ k.2.1) ∧ ∀ b ≤ F, (∀ k ∈ l, b ≤ k.2.1) → b ≤ leastF F l
  | [] => ⟨Nat.le_refl _, by simp, fun _ h _ => h⟩
  | k :: l => by
    obtain ⟨a, b, c⟩ := least_le F l
    simp only [leastF, List.forall_mem_cons]
    exact ⟨by omega, ⟨by omega, fun y m => by have := b y m; omega⟩, fun y p q => by have := c y p q.2; omega⟩
theorem close_sound {t x L} (I : SI C c x L) : SI C c (x.close t) L := by
  have k : ∀ k ∈ (x.close t).kept, x.base ≤ k.2.1 ∧ k.2.1 ≤ L.length ∧ k.1 = RR C c (L.take k.2.1) ∧ k.1 ≠ Z := fun k m => by
    have m := (List.mem_filter.1 m).1
    split at m
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨I.le.1, I.le.2, I.root⟩
      · exact I.kept k m
    · exact I.kept k m
  obtain ⟨a, b, e⟩ := least_le x.F (x.close t).kept
  have e := e _ I.le.1 fun y m => (k y m).1
  refine ⟨?_, ⟨a, I.le.2⟩, I.root, fun y m => ⟨b y m, (k y m).2⟩⟩
  show (x.win.drop (leastF x.F (x.close t).kept - x.base)).map _ = L.drop (leastF x.F (x.close t).kept)
  rw [List.map_drop, I.win, List.drop_drop]; congr 1; omega
theorem file_sound {x L} (I : SI C c x L) (N : List Dg) (t : Nat) : SI C c { x with win := x.win ++ N.map (·, t) } (L ++ N) := by
  have le := I.le
  refine ⟨?_, ⟨le.1, by simp; omega⟩, ?_, fun k m => ?_⟩
  · simp only [List.map_append, I.win, List.map_map, Function.comp_def, List.map_id']; rw [List.drop_append_of_le_length (by omega)]
  · rw [List.take_append_of_le_length le.2]; exact I.root
  · obtain ⟨a, b, e⟩ := I.kept k m
    rw [List.take_append_of_le_length b]; exact ⟨a, by simp; omega, e⟩
theorem qrefine (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) (n : ¬ B) :
    CReach C s l ∧ Z ∉ s.filed ∧ ∀ a, SI C c (q a) (logOf c a s.filed) := by
  induction r with
  | init =>
    refine ⟨.init, by simp, fun _ => ⟨rfl, ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨?_, n⟩, by simp⟩⟩
    show ClearedLeafRows.Zl C.G = ClearedLeafRows.R C.G (86 - c) c []
    rw [show 86 - c = 85 - c + 1 by omega, ClearedLeafRows.R, if_pos (by simp), ClearedLeafRows.R]; rfl
  | tx t E _ a b ih =>
    rw [not_or] at n
    obtain ⟨i1, i2, i3⟩ := ih n.1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
    obtain ⟨r1, r2⟩ := qcells_sound ok hc i3 _ _ a6 n.2 b.2
    refine ⟨.step _ i1 ⟨a1, a2, a3, a4, a5, r1⟩ ⟨b.1, fun x m => ⟨(b.2 x m).1, r2 x m⟩⟩,
      fun z => (List.mem_append.1 z).elim i2 fun z => (b.2 _ z).1 rfl, fun a => ?_⟩
    have := file_sound (i3 a) (logOf c a t.nfs)
    simp only [logOf, capply, List.filter_append] at this ⊢; exact this _
  | openOnly a b _ x ih => exact ⟨.step _ (ih n).1 x trivial, (ih n).2⟩
  | item it _ a ih =>
    rw [not_or] at n
    obtain ⟨i1, i2, i3⟩ := ih n.1
    refine ⟨i1, i2, fun b => ?_⟩
    dsimp only; split
    · next e => subst e; exact item_sound hc (i3 _) (fun z => i2 (List.mem_filter.1 z).1) a n.2
    · exact i3 b
  | close m x lay b cl _ a ih => exact ⟨.step _ (ih n).1 a trivial, (ih n).2.1, fun a => close_sound ((ih n).2.2 a)⟩
/-- no double filing needs only the named collisions -/
theorem no_double_filing (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) : B ∨ s.filed.Nodup :=
  or_iff_not_imp_left.2 fun n => filed_nodup (qrefine ok hc r n).1
end Link
#print axioms Link.qrefine
#print axioms Link.no_double_filing
#print axioms Link.Zl_test
