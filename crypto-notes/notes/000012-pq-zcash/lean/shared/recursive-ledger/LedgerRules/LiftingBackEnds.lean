import LedgerRules.GameFreeEnd
import LedgerRules.ProofTowerChain
/-! Lifting back ends down to the premise WitChain. lifted_end: any back end (the tower profile's table, the merging profile's paths). chain_end: the proof tower. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
theorem unlift_app {r b} : ∀ {ls a}, unlift o P a ls = some b → unlift o P a (ls ++ r) = unlift o P b r
  | [], _, h => by cases h; rfl
  | l :: ls, a, h => by
    simp only [unlift, cons_append] at h ⊢; split at h
    · rw [if_pos ‹_›]; exact unlift_app h
    · cases h
variable (o P) in
/-- cell k of a body under anchor an has evidence e for (H_it(D, a), itemS), a below an by lift rows; all calls in C -/
def Lifted (C : List (Call W)) (e : W × W → Prop) (b : Body W) (an : W) (k : Nat) : Prop := ∃ a ls, unlift o P an ls = some a ∧ liftC o ls ⊆ C ∧
  (DomainTagNumber.it, [(b.vpub o P a k).D (val o), a]) ∈ C ∧ e (itemV (val o) (b.vpub o P a k), itemS (val o) (b.spub o P k))
theorem lift_tab (c : Cx o P D) {X : List (Fact W × Wit W)} (t : ∀ y ∈ X, True1 o P Hs Au Sg y ∧ (∀ i l, y.1 ≠ .d i l) ∧ laneC N.sc y ⊆ D)
    {b : Body W} {an} (h : ∀ k < b.As.length, Lifted o P D (fun y => y.1 ∈ X.map (·.1.item o) ∧ y.2 ∈ X.map (·.1.item o)) b an k)
    {f} (mf : f ∈ b.facts o P an) (cf : factC o f ⊆ D) : ∃ w, True1 o P Hs Au Sg (f, w) ∧ witC N.sc (f, w) ⊆ D := by
  have mf0 := mf
  obtain ⟨k, mk, mf⟩ := mem_flatMap.1 mf
  obtain ⟨a, ls, u, lc, ic, ev, es⟩ := h k (mem_range.1 mk)
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
  rcases mf with rfl | rfl
  · obtain ⟨⟨g, w⟩, m, q⟩ := mem_map.1 ev; obtain ⟨t1, t2, t3⟩ := t _ m
    obtain rfl : g = .v (b.vpub o P a k) := lane_cover (b := b) (a := a) c (fun _ z => t3 (mem_append_left _ z))
      (cons_subset.2 ⟨cf (.head _), cons_subset.2 ⟨ic, nil_subset _⟩⟩) q t2 (mem_flatMap.2 ⟨k, mk, by simp [c.ok.on]⟩)
    cases w with
    | v l0 w =>
      refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_⟩
      · have := t1.1; simp only [R] at this ⊢; rw [show (b.vpub o P an k).anc = an from rfl, unlift_app u]; exact this
      · simp only [witC, liftC, flatMap_append, mem_append] at m
        rcases m with (m | m) | m
        exacts [lc m, t3 (mem_append_right _ (mem_append_left _ m)), t3 (mem_append_right _ (mem_append_right _ m))]
    | _ => cases t1.1
  · obtain ⟨⟨g, w⟩, m, q⟩ := mem_map.1 es; obtain ⟨t1, t2, t3⟩ := t _ m
    obtain rfl := lane_cover c (fun _ z => t3 (mem_append_left _ z)) cf q t2 mf0
    exact ⟨w, t1, fun _ z => t3 (mem_append_right _ z)⟩
theorem table {α β} {Q : α × β → Prop} : ∀ l : List α, (∀ x ∈ l, ∃ y, Q (x, y)) → ∃ m : List (α × β), (∀ z ∈ m, Q z) ∧ m.map (·.1) = l
  | [], _ => ⟨[], nofun, rfl⟩
  | x :: l, k => have ⟨y, q⟩ := k x (.head _); have ⟨m, a, b⟩ := table l fun z u => k z (.tail _ u)
    ⟨(x, y) :: m, forall_mem_cons.2 ⟨q, a⟩, congrArg _ b⟩
/-- From lifted lanes. B holds the back end's clear calls; cv may use that nothing collides. -/
theorem lifted_end (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {ch s} {X : List (Fact W × Wit W)} (h : Chain o P Hs ch s)
    (u : OneUse ch) (t : ∀ y ∈ X, True1 o P Hs Au Sg y ∧ ∀ i l, y.1 ≠ .d i l)
    (cv : NC o.H (zero o) B → ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ k < y.1.As.length,
      Lifted o P B (fun y => y.1 ∈ X.map (·.1.item o) ∧ y.2 ∈ X.map (·.1.item o)) y.1 y.2.2 k) :
    OrBad o.H (zero o) (chainC N.sc ch ++ factsC o P ch ++ B) X (laneC N.sc)
      (WitChain Au N Sg ((chainC N.sc ch ++ factsC o P ch ++ B) ++ X.flatMap (laneC N.sc)) ch) :=
  orBad fun nc => by
    have sb : B ⊆ chainC N.sc ch ++ factsC o P ch ++ B ++ X.flatMap (laneC N.sc) := fun _ q => mem_append_left _ (mem_append_right _ q)
    obtain ⟨Y, a, e⟩ := table (Q := fun z => True1 o P Hs Au Sg z ∧ witC N.sc z ⊆ _) (ch.flatMap (·.flatMap (·.facts o P))) fun f m => by
      obtain ⟨b, mb, m⟩ := mem_flatMap.1 m; obtain ⟨p, mp, m⟩ := mem_flatMap.1 m; obtain ⟨y, my, mf⟩ := mem_flatMap.1 m
      exact lift_tab ⟨nc, num, hP⟩ (fun y m => ⟨(t y m).1, (t y m).2, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)⟩)
        (fun k l => have ⟨a, ls, x1, x2, x3, x4⟩ := cv (nc.mono sb) b mb y (mem_flatten.2 ⟨p, mp, my⟩) k l; ⟨a, ls, x1, x2.trans sb, sb x3, x4⟩) mf
        fun _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, m, q⟩⟩⟩)))
    refine wit_of_tab ⟨nc, num, hP⟩ h u (by simp) a fun b mb y my f mf => e ▸ ?_
    obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
    exact mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨y, mq, mf⟩⟩⟩
/-! The proof tower: what the validator computes for a stamp, and its calls. -/
section
variable (o P)
def cellsM (p : Pack W) : List (W × W) := p.flatMap fun y => (range y.1.As.length).map fun k => ((y.1.vpub o P y.2.2 k).D (val o), itemS (val o) (y.1.spub o P k))
def wordsM (p : Pack W) : List W := (cellsM o P p).map fun c => o.H DomainTagNumber.it [c.1, c.2]
def chv (l : List W) : W := l.foldr (fun x c => o.H DomainTagNumber.it [c, x]) (zero o)
def chC : List W → List (Call W) | [] => [] | x :: l => (DomainTagNumber.it, [chv o l, x]) :: chC l
def ancM (p : Pack W) : W := (p.head?.map (·.2.2)).getD (zero o)
/-- the statement (even rank: the first cell is pushed last) -/
def stmtM (p : Pack W) : W := o.H DomainTagNumber.it [chv o (wordsM o P p), ancM o p]
def stampC (p : Pack W) : List (Call W) := (DomainTagNumber.it, [chv o (wordsM o P p), ancM o p]) :: (cellsM o P p).map (fun c => (DomainTagNumber.it, [c.1, c.2])) ++ chC o (wordsM o P p)
def HC (C : List (Call W)) (a b y : W) : Prop := (DomainTagNumber.it, [a, b]) ∈ C ∧ o.H DomainTagNumber.it [a, b] = y
def UpC (C : List (Call W)) (a b : W) : Prop := ∃ l, unlift o P b [l] = some a ∧ liftC o [l] ⊆ C
end
theorem ch_chv {C} : ∀ l : List W, chC o l ⊆ C → Chain.Ch (zero o) (HC o C) l (chv o l)
  | [], _ => .nil
  | _ :: l, h => .cons (ch_chv l fun _ q => h (.tail _ q)) ⟨h (.head _), rfl⟩
theorem le_lifts {C k a b} (h : Chain.Le (UpC o P C) k a b) : ∃ ls, unlift o P b ls = some a ∧ liftC o ls ⊆ C := by
  induction h with
  | refl => exact ⟨[], rfl, nil_subset _⟩
  | step _ u i =>
    obtain ⟨ls, x, y⟩ := i; obtain ⟨l, v, z⟩ := u
    exact ⟨[l] ++ ls, (unlift_app v).trans x, by rw [liftC, flatMap_append]; exact append_subset.2 ⟨z, y⟩⟩
theorem stamp_lifted {C e r} {p : Pack W} (nc : NC o.H (zero o) C) (s : stampC o P p ⊆ C) (one : p.one = true)
    (h : Chain.Tr (zero o) (HC o C) (UpC o P C) (Chain.Base (zero o) (HC o C) (UpC o P C) e) r (stmtM o P p)) :
    ∀ y ∈ p, ∀ k < y.1.As.length, Lifted o P C e y.1 y.2.2 k := fun y my k l => by
  have an : ancM o p = y.2.2 := by
    have := all_eq_true.1 one y my; unfold ancM; cases q : p.head? <;> simp_all
  have mc : ((y.1.vpub o P y.2.2 k).D (val o), itemS (val o) (y.1.spub o P k)) ∈ cellsM o P p :=
    mem_flatMap.2 ⟨y, my, mem_map.2 ⟨k, mem_range.2 l, rfl⟩⟩
  obtain ⟨a, v, ev, ⟨i, rfl⟩, q⟩ := Chain.sound (fun _ _ _ _ _ x y => by simpa using (nc.args x.1 y.1 (x.2.trans y.2.symm)).2) (fun _ _ x => nc.ne x.1 x.2)
    ⟨s (.tail _ (mem_append_left _ (mem_map_of_mem mc))), rfl⟩ r _ _ _ h ⟨s (.head _), rfl⟩
    ((ch_chv _ fun _ z => s (.tail _ (mem_append_right _ z))).in (mem_map_of_mem mc))
  obtain ⟨ls, x, z⟩ := le_lifts q
  exact ⟨a, ls, an ▸ x, z, i, ev⟩
variable (o P Hs) in
/-- the chain passes the native rules, a stamp names one anchor, and its statement has evidence A -/
def LedM (ch : List (Blk W)) (s : St W (Hs.S W)) (A : W → Prop) : Prop :=
  Chain o P Hs ch s ∧ OneUse ch ∧ ∀ b ∈ ch, ∀ p ∈ b, p.one = true ∧ (p ≠ [] → A (stmtM o P p))
theorem LedM.mono {ch s} {a b : W → Prop} (i : ∀ y, a y → b y) (h : LedM o P Hs ch s a) : LedM o P Hs ch s b :=
  ⟨h.1, h.2.1, fun x m p n => ⟨(h.2.2 x m p n).1, fun z => i _ ((h.2.2 x m p n).2 z)⟩⟩
/-- The proof tower, no oracle left: C = the hash calls of the decoded nodes, X = the decoded leaves. Witnesses for the chain, or a collision or preimage of 0. -/
theorem chain_end (hP : P.Ok) (num : NumInj o) (C B : List (Call W)) {ch s r} {X : List (Fact W × Wit W)}
    (t : ∀ y ∈ X, True1 o P Hs Au Sg y ∧ ∀ i l, y.1 ≠ .d i l)
    (h : LedM o P Hs ch s (Chain.Tr (zero o) (HC o C) (UpC o P C)
      (Chain.Base (zero o) (HC o C) (UpC o P C) fun y => y.1 ∈ X.map (·.1.item o) ∧ y.2 ∈ X.map (·.1.item o)) r)) :
    let E := chainC N.sc ch ++ factsC o P ch ++ (ch.flatMap (·.flatMap (stampC o P)) ++ C ++ B)
    OrBad o.H (zero o) E X (laneC N.sc) (WitChain Au N Sg (E ++ X.flatMap (laneC N.sc)) ch) :=
  lifted_end hP num _ h.1 h.2.1 t fun nc b mb y my => by
    obtain ⟨p, mp, mq⟩ := mem_flatten.1 my; obtain ⟨one, a⟩ := h.2.2 b mb p mp
    have sc : C ⊆ ch.flatMap (·.flatMap (stampC o P)) ++ C ++ B := fun _ q => mem_append_left _ (mem_append_right _ q)
    have i : ∀ a b y, HC o C a b y → HC o _ a b y := fun _ _ _ z => ⟨sc z.1, z.2⟩
    have j : ∀ a b, UpC o P C a b → UpC o P _ a b := fun _ _ ⟨l, x, z⟩ => ⟨l, x, z.trans sc⟩
    exact stamp_lifted nc (fun _ q => mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨p, mp, q⟩⟩))) one
      (Chain.Tr.mono i j (fun _ => Chain.Base.mono i j fun _ => id) r _ (a (ne_nil_of_mem mq))) y mq
end LedgerRules.Safe
#print axioms LedgerRules.Safe.chain_end
