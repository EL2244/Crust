import LedgerRules.SafeNode
/-! One hash, two lists of calls: the history's own calls (files, checks) are compared only with each other. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- the slot, told that the list D2 is clean -/
def Slot.split (N : Slot o P Hs) (D2 : List (Call W)) (nc2 : NC o.H (zero o) D2) : Slot o P Hs :=
  { N with
    chkC := fun a b c d => if N.chkC a b c d ⊆ D2 then [] else N.chkC a b c d ++ D2
    fileC := fun vs => if N.fileC vs ⊆ D2 then [] else N.fileC vs ++ D2
    once := fun {D vs _} r nc f z => by
      have k : ∀ {l : List (Call W)}, (if l ⊆ D2 then [] else l ++ D2) ⊆ D → l ⊆ D2 ∨ l ⊆ D ∧ D2 ⊆ D := fun h => by
        split at h; exact .inl ‹_›; exact .inr (append_subset.1 h)
      by_cases e : D2 ⊆ D
      · exact (N.once r nc ((k f).elim (·.trans e) (·.1)) z).imp fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
          R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 ((k a9).elim (·.trans e) (·.1))
      · exact (N.once r nc2 ((k f).resolve_right (e ·.2)) z).imp fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
          R mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 ((k a9).resolve_right (e ·.2)) }
/-- the calls of the design's own hash; the history's calls in one witness -/
def SC.core (N : SC o P Hs) : SC o P Hs := { N with chkC := fun _ _ _ _ => [], fileC := fun _ => [] }
def slotC (N : SC o P Hs) : Fact W × Wit W → List (Call W)
  | (.v x, .v _ w) => N.chkC w.hr w.e (hin o P x w) w.hist
  | _ => []
def Un.slotC (N : SC o P Hs) : Un W → List (Call W) := Sum.elim (fun e => (e.tab o P).flatMap (Safe.slotC N)) (Safe.slotC N)
variable {N : Slot o P Hs} {D2 : List (Call W)} {nc2 : NC o.H (zero o) D2}
theorem witC_split {y} (h : slotC N.sc y ⊆ D2) : witC (N.split D2 nc2).sc y = witC N.sc.core y := by
  unfold witC; split
  · exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (ite_eq_left h))
  · rfl
  · rfl
theorem Un.split {e : Un W} (h : e.slotC N.sc ⊆ D2) : e.calls (N.split D2 nc2).sc = e.calls N.sc.core := by
  cases e with
  | inl e => exact congrArg (_ ++ ·) (flatMap_congr fun y m => witC_split fun _ q => h (mem_flatMap.2 ⟨y, m, q⟩))
  | inr y => exact congrArg (_ ++ ·) (witC_split h)

theorem file_split {vs} (h : N.fileC vs ⊆ D2) : (N.split D2 nc2).fileC vs = [] := ite_eq_left h
theorem clear_sub {sch sc ch D} (a : clear (o := o) (P := P) (Hs := Hs) sch (fun _ _ => []) ch ⊆ D)
    (b : ∀ t ∈ range ch.length, sc t (viewsM o P (ch.map (mb o))) ⊆ D) : clear (o := o) (P := P) (Hs := Hs) sch sc ch ⊆ D := by
  simp only [clear, append_subset] at a ⊢
  exact ⟨⟨⟨a.1.1.1, fun _ q => let ⟨t, m, q⟩ := mem_flatMap.1 (mem_eraseDups.1 q); b t m q⟩, a.1.2⟩, a.2⟩
@[reducible] def Fam.split (F : Fam o P Hs) (D2 : List (Call W)) (nc2 : NC o.H (zero o) D2) : Fam o P Hs :=
  { F with N := fun t => (F.N t).split D2 nc2 }
section
variable (F : Fam o P Hs) (Sg : W × W → Prop) (ch : List (Blk W × List (Mt W)))
/-- clear calls of the design's own hash, and of the history's -/
def clear1 : List (Call W) := clear (o := o) (P := P) (Hs := Hs) F.sch (fun _ _ => []) ch
def clear2 : List (Call W) := ((range ch.length).flatMap fun t => (F.N t).fileC (viewsM o P (ch.map (mb o)))).eraseDups
/-- every fact of the chain has a witness, with its own-hash calls in D and its history calls in D2 -/
def Cover2 (D D2 : List (Call W)) : Prop := ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
  ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc.core (f, w) ⊆ D ∧
    slotC (F.N r.length).sc (f, w) ⊆ D2
/-- WitS, given that D2 is clean -/
def WitClean (D D2 : List (Call W)) : Prop := ∃ nc2 : NC o.H (zero o) D2, WitS (F.split D2 nc2) Sg D ch
variable {F Sg ch}
/-- The node, two lists. cl x: own-hash calls of unit x, cl2 x: its history calls. Lane and back end owe their part off collisions only. -/
theorem node_end_two_lists {Ln s} {Ux : Type} (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {X : List Ux} (cl cl2 : Ux → List (Call W))
    (h : NodeO o P Hs F.sch Ln ch s) :
    let D := clear1 F ch ++ B ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ Cover2 F Sg ch D D2) →
    OrBad o.H (zero o) (clear2 F ch) X cl2 (OrBad o.H (zero o) (clear1 F ch ++ B) X cl (WitClean F Sg ch D D2)) := fun k => by
  refine orBad fun nc2 => orBad fun nc => ⟨nc2, witO (F := F.split _ nc2) ⟨nc, num, hP⟩ h (k nc).1
    (clear_sub (fun _ a => mem_append_left _ (mem_append_left _ a)) fun t m _ a => ?_) fun l r e y my f mf => ?_⟩
  · cases file_split (N := F.N t) (nc2 := nc2) (fun _ q => mem_append_left _ (mem_eraseDups.2 (mem_flatMap.2 ⟨t, m, q⟩))) ▸ a
  · obtain ⟨w, a, b, d⟩ := (k nc).2 l r e y my f mf
    exact ⟨w, a, fun _ q => b (by rwa [← witC_split (N := F.N r.length) (nc2 := nc2) d])⟩
theorem un_cover2 {Au} {N : SC o P Hs} {L : Lim} {b : Blk W} {D D2} (c : Cx o P D) (s : (if L.two then factsC o P [b] else itemsC o P [b]) ⊆ D)
    (k : ∀ p ∈ b, ∀ y ∈ p.stmt o P L, ∃ e : Un W, e.Ok o P Hs Sg Au L.two y ∧ e.calls N.core ⊆ D ∧ e.slotC N ⊆ D2) :
    ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2, ∃ w, True1 o P Hs Au Sg (f, w) ∧ witC N.core (f, w) ⊆ D ∧ slotC N (f, w) ⊆ D2 := fun y my f mf => by
  obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
  cases t : L.two <;> simp only [Pack.stmt, t, Bool.false_eq_true, ite_true, ite_false, factsC, itemsC, flatMap_singleton] at s k
  · obtain ⟨i, mi, mf⟩ := mem_flatMap.1 mf
    obtain ⟨e | e, ⟨⟨⟩, q, g⟩, d, d2⟩ := k p mp _ (mem_flatMap.2 ⟨y, mq, mem_map_of_mem mi⟩)
    obtain ⟨v, mv, rfl⟩ := mem_map.1 (leaf_cover c (append_subset.1 d).1 (fun _ a => s (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨i, mi, a⟩⟩)) q mf)
    exact ⟨v.2, g v mv, fun _ a => (append_subset.1 d).2 (mem_flatMap.2 ⟨v, mv, a⟩), fun _ a => d2 (mem_flatMap.2 ⟨v, mv, a⟩)⟩
  · have mf' : f ∈ Pack.facts o P p := mem_flatMap.2 ⟨y, mq, mf⟩
    obtain ⟨e | e, ⟨⟨⟩, q, g⟩, d, d2⟩ := k p mp _ (mem_map_of_mem mf')
    cases lane_cover c (append_subset.1 d).1 (fun _ a => s (mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mf', a⟩⟩)) q g.2 mf
    exact ⟨e.2, g.1, (append_subset.1 d).2, d2⟩
end
variable {o : Ops W4} {F : Fam o P Hs} {Sg : W4 × W4 → Prop} {Ln : Lane W4} {L : Nat → Lim} {Check xs} {ch : List (Blk W4 × List (Mt W4))}
variable (F Sg L) in
/-- item y at height t has a leaf or a lane fact (lifts included) whose calls are listed -/
def Has (D D2 : List (Call W4)) (t : Nat) (y : W4) : Prop := ∃ e : Un W4, e.Ok o (F.at' t) (upH Hs (F.h t)) Sg (F.Au t) (L t).two y ∧
  e.calls (F.N t).sc.core ⊆ D ∧ e.slotC (F.N t).sc ⊆ D2
theorem AcceptedO.toNode {s} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) : NodeO o P Hs F.sch Ln ch s :=
  (h.node (Q := fun _ _ => True) fun _ _ _ _ _ => trivial).1
theorem AcceptedO.cover {s D D2} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) (c : Cx o P D) (c2 : stmtC (o := o) F.at' L ch ⊆ D)
    (k : Knows o F.at' L Check xs ch (Has F Sg L D D2)) : Cover2 F Sg ch D D2 :=
  fun l r e => un_cover2 (cx c _) (fun _ a => c2 (stmtC_sub e (mem_append_left _ a))) ((h.node k).2 l r e)
/-- from bytes, with two lists -/
theorem bytes_endO2 {s} {Ux : Type} (hP : P.Ok) (num : NumInj o) (B : List (Call W4)) {X : List Ux} (cl cl2 : Ux → List (Call W4))
    (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) :
    let B' := stmtC (o := o) F.at' L ch ++ B; let D := clear1 F ch ++ B' ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (Has F Sg L D D2)) →
    OrBad o.H (zero o) (clear2 F ch) X cl2 (OrBad o.H (zero o) (clear1 F ch ++ B') X cl (WitClean F Sg ch D D2)) := fun k =>
  node_end_two_lists hP num _ cl cl2 h.toNode fun nc => ⟨(k nc).1, h.cover ⟨nc, num, hP⟩
    (fun _ a => mem_append_left _ (mem_append_right _ (mem_append_left _ a))) (k nc).2⟩
/-- the same for a lane that keeps its ids and a back end that extracts one unit an item -/
theorem bytes_end_unitwise {s} {Ux : Type} (hP : P.Ok) (num : NumInj o) (B : List (Call W4))
    {X : List Ux} (cl cl2 : Ux → List (Call W4)) (h : Accepted o P Hs F.sch L Ln Check xs ch s) (ln : LaneOnce Ln)
    (k : Knows o F.at' L Check xs ch fun t y => ∃ x ∈ X, Has F Sg L (cl x) (cl2 x) t y) :
    let B' := stmtC (o := o) F.at' L ch ++ B
    OrBad o.H (zero o) (clear2 F ch) X cl2 (OrBad o.H (zero o) (clear1 F ch ++ B') X cl
      (WitClean F Sg ch (clear1 F ch ++ B' ++ X.flatMap cl) (clear2 F ch ++ X.flatMap cl2))) :=
  bytes_endO2 hP num B cl cl2 h.toO fun _ => ⟨h.fresh ln, k.imp fun _ _ ⟨x, m, e, a, b, d⟩ =>
    ⟨e, a, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, m, b q⟩), fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, m, d q⟩)⟩⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.node_end_two_lists
#print axioms LedgerRules.Safe.bytes_end_unitwise
