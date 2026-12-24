import LedgerRules.OrderKeepingRelation
import LedgerRules.ConsensusNaturality
/-! Order transport; PrivOn from Rerun, Admit and Static; related pairs as a word type; the bridge from the privacy game. -/
namespace LedgerRules.Criterion
open Term (ofList)
variable {S : Term → Term → Prop}
open Classical in
/-- the left partner -/
noncomputable def back (S : Term → Term → Prop) (b : Term) : Term := if h : ∃ a, C2 S a b then h.choose else b
theorem back_eq (u : BiU S) {a b} (c : C2 S a b) : back S b = a := by
  have h : ∃ a, C2 S a b := ⟨a, c⟩
  rw [back, dite_eq_left h]; exact (u _ _ _ _ h.choose_spec c).2 rfl
/-- an order pulled back along any map, ties broken by structure -/
def pull (lt : Term → Term → Bool) (f : Term → Term) (a b : Term) : Bool := lt (f a) (f b) || (f a == f b && Term.lt a b)
theorem pull_ord {lt} (t : StrictTotal lt) (f) : StrictTotal (pull lt f) := by
  refine ⟨fun a => by simp [pull, t.1, ltOk.irrefl], fun a b c => ?_, fun a b => ?_⟩ <;>
    simp only [pull, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  · rintro (x | ⟨x, x'⟩) (y | ⟨y, y'⟩)
    · exact .inl (t.2.1 _ _ _ x y)
    · exact .inl (y ▸ x)
    · exact .inl (x ▸ y)
    · exact .inr ⟨x.trans y, ltOk.trans _ _ _ x' y'⟩
  · rcases t.2.2 (f a) (f b) with e | e | e
    · have := ltOk.total a b; cases p : Term.lt a b <;> cases q : Term.lt b a <;> simp_all
    · exact .inr (.inl (.inl e))
    · exact .inr (.inr (.inl e))
theorem pull_ord2 {lt} (u : BiU S) : OrdPair lt (pull lt (back S)) (C2 S) := fun a b a' b' x y => by
  rw [pull, back_eq u x, back_eq u y]
  by_cases e : a = a'
  · rw [(u _ _ _ _ x y).1 e, ltOk.irrefl, Bool.and_false, Bool.or_false]
  · rw [beq_false_of_ne e, Bool.false_and, Bool.or_false]

variable {D : Design} {mde : Mode} {P : List Ev → Bool} {L : Leak}
/-- keys do not read the order; a part is no bare word -/
class Keys (D : Design) : Prop where
  acct : ∀ a r lt, acctOf (D Term (symOps lt)) (symEnv a r lt) = acctOf (D Term symOps) (symEnv a r)
  part : ∀ lt y x, (D Term (symOps lt)).docPart y ≠ .w x
def nmI (f : Term → Bool) : Doc Term → Bool | d@(.cons (.w _) _) => d.words.all f | _ => true
theorem named_iff [k : Keys D] {accts roles} (p : Play D accts roles) : p.named = ((accts.all fun a => accts.all fun b => accts.contains (a.1, b.2)) &&
    (p.ms.map Move.input).all (nmI fun x => (acctOf (D Term symOps) (symEnv accts roles) x).isNone)) := by
  rw [Play.named, List.all_map, k.acct]; refine congrArg (_ && p.ms.all ·) (funext fun m => ?_)
  cases m with
  | plan _ _ _ q =>
    simp only [Function.comp, Move.input]; generalize _ ++ [q.chg] = l
    induction l with | nil => rfl | cons a _ i => cases a; exact i; rfl
  | join _ _ hos =>
    cases hos; rfl
    simp only [Function.comp, Move.input, List.map_cons, Doc.list]; unfold nmI; split
    · next h => exact absurd (Doc.cons.inj h).1 (k.part _ _ _)
    · rfl
  | _ => rfl
theorem named_eq [Keys D] {accts roles} {p q : Play D accts roles} (e : q.ms.map Move.input = p.ms.map Move.input) : q.named = p.named := by
  rw [named_iff, named_iff, e]
theorem good_eq [Keys D] {accts roles} {p q : Play D accts roles} (x : q.x = p.x) (f : fair mde q.w = fair mde p.w) (e : q.ms.map Move.input = p.ms.map Move.input) :
    q.good mde P = p.good mde P := by rw [Play.good, Play.good, f, x, named_eq e, taped, taped, List.reverse_inj.1 x]
theorem good_fair {accts roles} {p : Play D accts roles} (h : p.good mde P = true) : fair mde p.w = true ∧ taped p.w = false ∧ p.named = true ∧ P p.x = true := by
  simpa only [Play.good, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using h
/-- Rerun for the runs that are fair in a mode -/
def RerunAt (D : Design) (mde : Mode) : Prop := ∀ accts roles (p : Play D accts roles) (lt : Term → Term → Bool), p.good mde noDisk = true → StrictTotal lt →
  (∀ a b, Term.known (p.seen 1).words a = true → Term.known (p.seen 1).words b = true → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧
    (∀ mde, fair mde q.w = fair mde p.w) ∧ q.w.view.tail = p.w.view.tail ∧
    ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l)
variable (D mde P L) in
/-- PrivOn for one set of accounts and one coalition; StaticAt below does the same for Static -/
def PrivAt (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good mde P = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
variable (D mde P L) in
def StaticAt (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ S, BiU S ∧ (∀ y ∈ (p.seen 1).words.zip (q.seen 1).words, C2 S y.1 y.2) ∧
    DP (C2 S) (.list (p.w.view.take 1)) (.list (q.w.view.take 1))
theorem privOn_iff : PrivOn D mde P L ↔ ∀ accts roles, PrivAt D mde P L accts roles := .rfl
variable (D mde P L) in
/-- the privacy clause with q's own events -/
def PrivX (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good mde P = true ∧ q'.x = q.x ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)
variable [Keys D]
theorem privX_of (r : RerunAt D mde) {accts roles} (s : StaticAt D mde P L accts roles) (nd : ∀ x, P x = true → noDisk x = true) :
    PrivX D mde P L accts roles := by
  intro p q gp gq l e
  have g : ∀ {p : Play D accts roles}, p.good mde P = true → (fair mde p.w && !taped p.w && p.named) = true ∧ P p.x = true := Bool.and_eq_true_iff.1
  obtain ⟨S, u, z, last⟩ := s p q gp gq l e
  have o := pull_ord2 (lt := p.lt) u; have t := pull_ord p.ord (back S)
  generalize pull p.lt (back S) = lt at o t
  have ag : ∀ a b, Der (· ∈ (q.seen 1).words) a → Der (· ∈ (q.seen 1).words) b → lt a b = q.lt a b := fun a b x y => by
    have m : ∀ a, a ∈ (q.seen 1).words → Lf (C2 (flip (Z (p.seen 1) (q.seen 1)))) a :=
      fun a m => let ⟨b, _, k⟩ := (oeq_pr e).flip.left a m; ⟨b, .base k⟩
    obtain ⟨a', x⟩ := x.lift m; obtain ⟨b', y⟩ := y.lift m
    rw [← (oeq_iff.1 e).2.2 _ _ _ _ x.flip y.flip]
    exact (o _ _ _ _ (x.flip.mono fun a b => z (a, b)) (y.flip.mono fun a b => z (a, b))).symm
  obtain ⟨q', e1, e2, e3, e4, e5, -, e6⟩ := r accts roles q lt (Bool.and_eq_true_iff.2 ⟨(g gq).1, nd _ (g gq).2⟩) t
    fun a b x y => ag a b (der_of_known x) (der_of_known y)
  refine ⟨q', e2, (good_eq e3 (e5 _) e4).trans gq, e3, e1 ▸ oeq_of u o ?_⟩
  · have old : PR (C2 S) (p.seen 1) (q.seen 1) := pr_iff.2 ⟨e.1, z⟩
    simp only [Play.seen, e4, e1, List.drop_zero, e6 lt t] at old ag ⊢
    generalize p.w.view = v at old last; generalize q.w.view = v0 at old last ag
    cases old with | cons i old =>
    refine .cons i ?_
    cases v <;> cases v0 <;> cases last
    · exact .nil
    · next d v d0 v0 hd _ =>
      have := wire_congr (d := .list v0) fun a x b y => ag a b
        (.base (List.mem_append_right _ (by rw [← wire_list]; exact mem_wire.2 x)))
        (.base (List.mem_append_right _ (by rw [← wire_list]; exact mem_wire.2 y)))
      rw [wire_list, wire_list] at this
      exact .cons (wire_pr t o hd) (this ▸ old)
theorem privAt_of (r : RerunAt D mde) (a : Admit D) {accts roles} (s : StaticAt D mde P L accts roles) (nd : ∀ x, P x = true → noDisk x = true) :
    PrivAt D mde P L accts roles := fun p q g g' l => ⟨fun e => let ⟨r, x1, x2, x3, x4⟩ := privX_of r s nd p q g g' l e; ⟨r, x1, x2, x3 ▸ l, x4⟩,
  a accts roles p q (nd _ (good_fair g).2.2.2) (nd _ (good_fair g').2.2.2)⟩
theorem privOn_at (r : RerunAt D mde) (a : Admit D) (s : Static D mde P L) (nd : ∀ x, P x = true → noDisk x = true) : PrivOn D mde P L :=
  fun accts roles => privAt_of r a (s accts roles) nd
omit [Keys D] in
theorem Rerun.at (r : Rerun D) : RerunAt D mde := fun accts roles p lt g => r accts roles p lt (Bool.and_eq_true_iff.1 g).2
/-- PrivOn from its three parts -/
theorem privOn_of (r : Rerun D) (a : Admit D) (s : Static D mde P L) (nd : ∀ x, P x = true → noDisk x = true) : PrivOn D mde P L :=
  privOn_at (fun accts roles p lt g => r accts roles p lt (Bool.and_eq_true_iff.1 g).2) a s nd
omit [Keys D]

/-! related pairs as words -/
open LedgerRules.Priv LedgerRules.ChainCircuits
def W2 (S : Term → Term → Prop) := {p : Term × Term // C2 S p.1 p.2}
instance : DecidableEq (W2 S) := inferInstanceAs (DecidableEq (Subtype _))
abbrev W2.l (x : W2 S) : Term := x.1.1
abbrev W2.r (x : W2 S) : Term := x.1.2
def ops2 (lt : Term → Term → Bool) : Ops (W2 S) where
  H t xs := ⟨(.h t (ofList (xs.map W2.l)), .h t (ofList (xs.map W2.r))), by
    simpa [fs, sn, Function.comp_def] using (Built.h t (xs.map (·.1)) (List.forall_mem_map.2 fun x _ => x.2)).c2⟩
  num k := ⟨(.num k, .num k), .num k⟩
  lt a b := lt a.l b.l
theorem oh_l (u : BiU S) (lt) : OH (ops2 (S := S) lt) (symOps lt) W2.l :=
  ⟨fun a b e => Subtype.ext (Prod.ext e ((u _ _ _ _ a.2 b.2).1 e)), fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem oh_r (u : BiU S) {lt lt'} (o : OrdPair lt lt' (C2 S)) : OH (ops2 (S := S) lt) (symOps lt') W2.r :=
  ⟨fun a b e => Subtype.ext (Prod.ext ((u _ _ _ _ a.2 b.2).2 e) e), fun _ _ => rfl, fun _ => rfl, fun a b => o _ _ _ _ a.2 b.2⟩
def dmap (f : α → β) : Doc α → Doc β
  | .w x => .w (f x) | .n k => .n k | .nil => .nil | .cons a b => .cons (dmap f a) (dmap f b) | .set d => .set (dmap f d)
theorem dmap_list (f : α → β) : ∀ l, dmap f (.list l) = .list (l.map (dmap f)) | [] => rfl | _ :: l => congrArg (Doc.cons _) (dmap_list f l)
theorem pr_dmap : ∀ d : Doc (W2 S), PR (C2 S) (dmap W2.l d) (dmap W2.r d)
  | .w x => .w x.2 | .n _ => .n _ | .nil => .nil | .cons a b => .cons (pr_dmap a) (pr_dmap b) | .set a => .set (pr_dmap a)
open Classical in
/-- a left word with its partner -/
noncomputable def up (S : Term → Term → Prop) (a : Term) : W2 S := if h : ∃ b, C2 S a b then ⟨(a, h.choose), h.choose_spec⟩ else ⟨(_, _), Cl.num 0⟩
theorem up_eq (u : BiU S) {a b} (c : C2 S a b) : up S a = ⟨(a, b), c⟩ := by
  have h : ∃ b, C2 S a b := ⟨b, c⟩
  exact (dite_eq_left h).trans ((oh_l u Term.lt).inj _ _ rfl)
theorem PR.up (u : BiU S) {d d'} (h : PR (C2 S) d d') : dmap W2.l (dmap (up S) d) = d ∧ dmap W2.r (dmap (up S) d) = d' := by
  induction h with
  | w c => simp only [dmap, up_eq u c, and_self]
  | _ => simp_all only [dmap, and_self]
/-- LIFT. An object whose document is related to d' is the left image of an object on pairs, whose right image has document d'. -/
theorem lift_doc (u : BiU S) {F : Type → Type} (mp : ∀ {A B : Type}, (A → B) → F A → F B) (doc : ∀ {A : Type}, F A → Doc A)
    (nat : ∀ {A B : Type} (f : A → B) x, doc (mp f x) = dmap f (doc x)) (inj : ∀ x y : F Term, doc x = doc y → x = y)
    {x d'} (h : PR (C2 S) (doc x) d') : ∃ y : F (W2 S), x = mp W2.l y ∧ d' = doc (mp W2.r y) :=
  ⟨mp (up S) x, inj _ _ (by rw [nat, nat, (h.up u).1]), by rw [nat, nat, (h.up u).2]⟩
/-! bridge: the pairs Rel f g of the privacy game are closed, and bi-unique when the frames are equivalent -/
theorem cl_rel {ι} {f g : ι → Term} {l a b} (c : Cl (Rel f g) l a b) :
    if l then ∃ xs ys, Priv.All2 (Rel f g) xs ys ∧ a = ofList xs ∧ b = ofList ys else Rel f g a b := by
  induction c with
  | base s => exact s
  | num k => exact rel_num k | adv i => exact ⟨.adv i, rfl, rfl⟩ | nil => exact ⟨[], [], .nil, rfl, rfl⟩
  | cons _ _ i j => obtain ⟨_, _, j, rfl, rfl⟩ := j; exact ⟨_, _, .cons i j, rfl, rfl⟩
  | h t _ i => obtain ⟨_, _, i, rfl, rfl⟩ := i; exact (blt_H t i).rel
theorem c2_rel {ι} {f g : ι → Term} {a b} : C2 (Rel f g) a b ↔ Rel f g a b := ⟨cl_rel, .base⟩
theorem biU_of_se {ι} {f g : ι → Term} (E : SE f g) : BiU (Rel f g) := fun _ _ _ _ x y => by
  obtain ⟨r, rfl, rfl⟩ := c2_rel.1 x; obtain ⟨s, rfl, rfl⟩ := c2_rel.1 y; exact E r s
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.privOn_at
#print axioms LedgerRules.Criterion.biU_of_pres
