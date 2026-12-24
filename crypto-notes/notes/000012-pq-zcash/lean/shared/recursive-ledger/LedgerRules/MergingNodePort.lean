import LedgerRules.LiftingBackEnds
import LedgerRules.SafeNode
/-! The merging profile behind the node's port Check(items, evidence): the whole node on bytes (schedule, mints, lane). Advice is untrusted. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
section
variable {W : Type} [DecidableEq W] (o : Ops W)
/-- runs of cells (D, itemS) and the anchor; a node computes them from the bodies and the run numbers in the evidence -/
abbrev Runs (W : Type) := List (List (W × W)) × W
def runW (r : List (W × W)) : List W := r.map fun c => o.H DomainTagNumber.it [c.1, c.2]
def Runs.items (a : Runs W) : List W := a.1.flatten.flatMap fun c => [o.H DomainTagNumber.it [c.1, a.2], c.2]
def Runs.stm (a : Runs W) : List W := a.1.map fun r => o.H DomainTagNumber.it [chv o (runW o r), a.2]
def Runs.calls (a : Runs W) : List (Call W) := a.1.flatMap fun r => (DomainTagNumber.it, [chv o (runW o r), a.2]) ::
  r.flatMap (fun c => [(DomainTagNumber.it, [c.1, c.2]), (DomainTagNumber.it, [c.1, a.2])]) ++ chC o (runW o r)
/-- the cells in the stamp's order, each with the number of its run; k runs -/
structure Cuts (W : Type) where
  cells : List (Nat × W × W)
  k : Nat
  an : W
def Cuts.runs (a : Cuts W) : Runs W := ((range a.k).map fun j => (a.cells.filter (·.1 = j)).map (·.2), a.an)
/-- Wc = the check of the wrap on its clients' statements -/
def checkM (adv : List W → Bytes → Cuts W) (Wc : List W → Bytes → Bool) (i : List W) (ev : Bytes) : Bool := let a := adv i ev
  (i == a.cells.flatMap (fun c => [o.H DomainTagNumber.it [c.2.1, a.an], c.2.2]) && a.cells.all (·.1 < a.k)) && Wc (a.runs.stm o) ev
theorem checkM_ok {adv Wc i ev} (h : checkM o adv Wc i ev = true) : i ⊆ (adv i ev).runs.items o ∧ Wc ((adv i ev).runs.stm o) ev = true := by
  simp only [checkM, Bool.and_eq_true, beq_iff_eq, all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun y m => ?_, h.2⟩
  obtain ⟨c, u, m⟩ := mem_flatMap.1 (h.1.1 ▸ m :)
  exact mem_flatMap.2 ⟨c.2, mem_flatten.2 ⟨_, mem_map_of_mem (mem_range.2 (h.1.2 c u)), mem_map_of_mem (mem_filter.2 ⟨u, by simp⟩)⟩, m⟩
variable {o} {P : Par} {Hs : Hist} {Au : Auth} {N : SC o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
variable (Au N Sg D) in
def Owns (y : W) : Prop := ∃ e : Un W, e.Ok o P Hs Sg Au true y ∧ e.calls N ⊆ D
theorem Owns.lift (nc : NC o.H (zero o) D) {d a an ls} (h : Owns Au N Sg D (o.H DomainTagNumber.it [d, a])) (c1 : (DomainTagNumber.it, [d, a]) ∈ D) (c2 : (DomainTagNumber.it, [d, an]) ∈ D)
    (u : unlift o P an ls = some a) (lc : liftC o ls ⊆ D) : Owns Au N Sg D (o.H DomainTagNumber.it [d, an]) := by
  obtain ⟨_ | ⟨f, w⟩, ⟨t0, q, t⟩, c⟩ := h
  · cases t0
  replace c : factC o f ++ witC N (f, w) ⊆ D := c
  cases f with
  | d => exact (t.2 _ _ rfl).elim
  | s => cases (nc.args (c (.head _)) c1 q).1
  | v x =>
    cases (nc.args (c (.tail _ (.head _))) c1 q).2
    cases w with
    | v l0 w =>
      refine ⟨.inr (.v { x with anc := an }, .v (ls ++ l0) w), ⟨rfl, rfl, ⟨?_, nofun⟩, nofun⟩, cons_subset.2 ⟨c (.head _), cons_subset.2 ⟨c2, fun z m => ?_⟩⟩⟩
      · have := t.1.1; simp only [R] at this ⊢; rw [unlift_app u]; exact this
      · replace m : z ∈ liftC o (ls ++ l0) ++ callsV N x w := m
        simp only [liftC, flatMap_append, mem_append] at m
        rcases m with (m | m) | m
        exacts [lc m, c (mem_append_right _ (mem_append_left _ m)), c (mem_append_right _ (mem_append_right _ m))]
    | _ => cases t.1.1
/-- a part of a pool stamp: the node's words l (dead ones too), its own anchor a, clear lift rows up to the named anchor -/
theorem part (nc : NC o.H (zero o) D) {l a an ls d s r} (h : Chain.Tr (zero o) (HC o D) (UpC o P D) (Chain.Base (zero o) (HC o D) (UpC o P D)
      fun y => Owns Au N Sg D y.1 ∧ Owns Au N Sg D y.2) r (o.H DomainTagNumber.it [chv o l, a])) (m : o.H DomainTagNumber.it [d, s] ∈ l) (u : unlift o P an ls = some a)
    (c : (DomainTagNumber.it, [chv o l, a]) :: (DomainTagNumber.it, [d, s]) :: (DomainTagNumber.it, [d, an]) :: (chC o l ++ liftC o ls) ⊆ D) : Owns Au N Sg D (o.H DomainTagNumber.it [d, an]) ∧ Owns Au N Sg D s := by
  simp only [cons_subset, append_subset] at c
  obtain ⟨b, v, ev, ⟨i, rfl⟩, q⟩ := Chain.sound (fun _ _ _ _ _ x y => by simpa using (nc.args x.1 y.1 (x.2.trans y.2.symm)).2) (fun _ _ x => nc.ne x.1 x.2)
    ⟨c.2.1, rfl⟩ r _ _ _ h ⟨c.1, rfl⟩ ((ch_chv _ c.2.2.2.1).in m)
  obtain ⟨l0, x, z⟩ := le_lifts q
  exact ⟨ev.1.lift nc i c.2.2.1 ((unlift_app u).trans x) (by rw [liftC, flatMap_append]; exact append_subset.2 ⟨c.2.2.2.2, z⟩), ev.2⟩
theorem Runs.has (nc : NC o.H (zero o) D) {a : Runs W} {r} (s : a.calls o ⊆ D) (h : ∀ n ∈ a.stm o, Chain.Tr (zero o) (HC o D) (UpC o P D)
    (Chain.Base (zero o) (HC o D) (UpC o P D) fun y => Owns Au N Sg D y.1 ∧ Owns Au N Sg D y.2) r n) : ∀ y ∈ a.items o, Owns Au N Sg D y := fun y m => by
  obtain ⟨c, mc, m⟩ := mem_flatMap.1 m; obtain ⟨l, ml, mc⟩ := mem_flatten.1 mc
  have s := fun z q => s (mem_flatMap.2 ⟨l, ml, (q : z ∈ _)⟩)
  have k := fun z q => s z (.tail _ (mem_append_left _ (mem_flatMap.2 ⟨c, mc, q⟩)))
  have := part (ls := []) nc (h _ (mem_map_of_mem ml)) (mem_map_of_mem mc) rfl (cons_subset.2 ⟨s _ (.head _), cons_subset.2 ⟨k _ (.head _),
    cons_subset.2 ⟨k _ (.tail _ (.head _)), append_subset.2 ⟨fun _ z => s _ (.tail _ (mem_append_right _ z)), nil_subset _⟩⟩⟩⟩)
  rcases mem_cons.1 m with rfl | m
  exacts [this.1, mem_singleton.1 m ▸ this.2]
variable (o P) in
/-- the honest advice: the stamp's cells, bundle i in run ix i -/
def Cuts.of (p : Pack W) (ix : Nat → Nat) (k : Nat) : Cuts W := ⟨p.zipIdx.flatMap fun y => (cellsM o P [y.1]).map (ix y.2, ·), k, ancM o p⟩
theorem Cuts.of_items (hP : P.Ok) {p : Pack W} (one : p.one = true) (ix k) {L : Lim} (two : L.two = true) :
    p.stmt o P L = (Cuts.of o P p ix k).cells.flatMap fun c => [o.H DomainTagNumber.it [c.2.1, ancM o p], c.2.2] := by
  have an : ∀ y ∈ p, ancM o p = y.2.2 := fun y my => by
    have := all_eq_true.1 one y my; unfold ancM; cases q : p.head? <;> simp_all
  simp only [Pack.stmt, two, ite_true, Cuts.of, Pack.facts, map_flatMap, flatMap_assoc, flatMap_map, cellsM, flatMap_singleton]
  conv => lhs; rw [← zipIdx_map_fst 0 p, flatMap_map]
  refine flatMap_congr fun y m => ?_
  rw [an y.1 (fst_mem_of_mem_zipIdx m)]; simp [Body.facts, hP.on, map_flatMap, Fact.item, itemV]; rfl
end
variable {P : Par} {Hs : Hist} {o : Ops W4} {F : Fam o P Hs} {Sg : W4 × W4 → Prop} {Ln : Lane W4} {L xs} {ch : List (Blk W4 × List (Mt W4))} {s}
  {adv : Nat → List W4 → Bytes → Cuts W4} {Wc : Nat → List W4 → Bytes → Bool}
/-- The node under the merging profile. C: hash calls of the decoded nodes; X: decoded leaves; rk: merges above a base; B: any further clear calls. -/
theorem node_end {Ux : Type} (hP : P.Ok) (num : NumInj o) (C B : List (Call W4)) {X : List Ux} (cl : Ux → List (Call W4)) (rk : Nat → Nat)
    (h : AcceptedO o P Hs F.sch L Ln (fun t => checkM o (adv t) (Wc t)) xs ch s) (fr : NC o.H (zero o) B → Fresh ch) (two : ∀ t, (L t).two = true)
    (k : ∀ q ∈ asked o F.at' L xs ch, let a := (adv q.1 q.2.1 q.2.2).runs; Wc q.1 (a.stm o) q.2.2 = true → ∀ n ∈ a.stm o,
      Chain.Tr (zero o) (HC o C) (UpC o (F.at' q.1) C) (Chain.Base (zero o) (HC o C) (UpC o (F.at' q.1) C)
        fun y => ∀ b : Bool, ∃ x ∈ X, Owns (F.Au q.1) (F.N q.1).sc Sg (cl x) (if b then y.1 else y.2)) (rk q.1) n) :
    let E := Fam.clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ++ stmtC (o := o) F.at' L ch ++
      ((asked o F.at' L xs ch).flatMap (fun q => (adv q.1 q.2.1 q.2.2).runs.calls o) ++ C ++ B)
    OrBad o.H (zero o) E X cl (WitS F Sg (E ++ X.flatMap cl) ch) := by
  intro E
  exact orBad fun nc => by
    have sE : ∀ z, z ∈ _ ++ C ++ B → z ∈ E ++ X.flatMap cl := fun _ q => mem_append_left _ (mem_append_right _ q)
    have sb : C ⊆ E ++ X.flatMap cl := fun _ q => sE _ (mem_append_left _ (mem_append_right _ q))
    refine bytes_wit ⟨nc, num, hP⟩ h (fr (nc.mono fun _ q => sE _ (mem_append_right _ q))) (by simp [E]) (by simp [E]) fun q m c y d => ?_
    obtain ⟨e, c⟩ := checkM_ok o c
    have i : ∀ a b y, HC o C a b y → HC o _ a b y := fun _ _ _ z => ⟨sb z.1, z.2⟩
    have j : ∀ a b, UpC o (F.at' q.1) C a b → UpC o (F.at' q.1) _ a b := fun _ _ ⟨l, x, z⟩ => ⟨l, x, z.trans sb⟩
    have g : ∀ y, (∃ x ∈ X, Owns (F.Au q.1) (F.N q.1).sc Sg (cl x) y) → Owns (F.Au q.1) (F.N q.1).sc Sg (E ++ X.flatMap cl) y :=
      fun _ ⟨x, mx, u, a, c⟩ => ⟨u, a, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, mx, c q⟩)⟩
    rw [two q.1]
    exact Runs.has nc (fun _ z => sE _ (mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨q, m, z⟩))))
      (fun n u => Chain.Tr.mono i j (fun _ => Chain.Base.mono i j fun y z => ⟨g _ (z true), g _ (z false)⟩) _ _ (k q m c n u)) y (e d)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.node_end
