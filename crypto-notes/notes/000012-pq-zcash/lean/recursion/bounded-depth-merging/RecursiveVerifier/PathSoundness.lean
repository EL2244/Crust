import LedgerRules.StampDerivationSound
/-! Path form of RecursiveRows.sound: one child a step, at most rank + 1 opened objects a fact. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.CappedTexts
open LedgerRules.ChainCircuits LedgerRules.Safe List
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {D : Cs W} {Q : W → Prop} {a b t u v y : W}
/-- what the gadgets use of a predicate on words -/
structure Cl (o : Ops W) (D : Cs W) (Q : W → Prop) : Prop where
  z : Q (zero o)
  up : ∀ (g) {l r}, Q l → Q r → (tg g, [l, r]) ∈ D → Q (o.H (tg g) [l, r])
  op : ∀ (g) {l r}, (tg g, [l, r]) ∈ D → Q (o.H (tg g) [l, r]) → Q l ∧ Q r
theorem Q_ite {p : Prop} [Decidable p] (h : Q u) (k : Q v) : Q (if p then u else v) := by split <;> assumption
theorem getD_q {β} {l : List β} {f : β → W} {i d} (h : ∀ x ∈ l, Q (f x)) (y : Q (f d)) : Q (f (l.getD i d)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]?
  exacts [y, h _ (mem_of_getElem? e)]
section
variable (c : Cl o D Q)
include c
theorem level_q {dup d} : ∀ l j, (level o dup d l j).2.2 ⊆ D → (∀ x ∈ l, Q x) → ∀ x ∈ (level o dup d l j).1, Q x
  | p :: q :: r, j, s, h => by
    simp only [level, cons_subset, forall_mem_cons] at *
    exact ⟨Q_ite (c.up false h.1 h.2.1 s.1) h.1, level_q r _ s.2 h.2.2⟩
  | [p], j, s, h => by
    cases dup <;> simp only [level, forall_mem_singleton, ite_true, cons_subset, Bool.false_eq_true, ite_false] at *
    exacts [h, c.up false h h s.1]
  | [], _, _, _ => by simp [level]
theorem tree_q {dup d} : ∀ n l j, (tree o dup d n l j).2 ⊆ D → (∀ x ∈ l, Q x) → Q (tree o dup d n l j).1
  | n + 1, p :: q :: r, j, s, h => by
    simp only [tree, append_subset] at *; exact tree_q n _ _ s.2 (level_q c _ _ s.1 h)
  | 0, [], _, _, _ | _ + 1, [], _, _, _ => c.z
  | 0, p :: _, _, _, h | _ + 1, [p], _, _, h => h p (.head _)
theorem chain_q : ∀ l (x : W), (chain o x l).2 ⊆ D → Q x → (∀ y ∈ l, Q y.1) → Q (chain o x l).1
  | [], _, _, h, _ => h
  | y :: l, x, s, h, k => by
    simp only [chain, cons_subset, forall_mem_cons] at *; exact chain_q l _ s.2 (Q_ite (c.up true h k.1 s.1) h) k.2
theorem copies_q {n} : ∀ f l (u : W), (copies o n f l u).2.2 ⊆ D → (copies o n f l u).2.1 → Q u → (∀ y ∈ l, Q y.1) → Q (copies o n f l u).1
  | [], _, _, _, _, h, _ => h
  | f :: r, l, u, s, q, h, k => by
    simp only [copies, append_subset, Bool.and_eq_true, beq_iff_eq] at *
    exact copies_q r _ _ s.2 q.2 (chain_q c _ _ s.1 (q.1 ▸ h) fun y m => k y (mem_of_mem_take m)) fun y m => k y (mem_of_mem_drop m)
theorem ups_q : ∀ p (v : W), (ups o v p).2 ⊆ D → (∃ x ∈ (ups o v p).1, Q x) → Q v
  | [], _, _, h => by simpa [ups] using h
  | y :: p, v, s, ⟨x, m, h⟩ => by
    simp only [ups, cons_subset, mem_cons] at s m
    obtain rfl | m := m
    · exact h
    · have := ups_q p _ s.2 ⟨x, m, h⟩; have s := s.1
      unfold pair at this s; split at this <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at s
      exacts [(c.op _ s this).2, (c.op _ s this).1]
theorem slot_q {lax d} {s : Slot W} (k : s.ok o lax d u) (q : (ups o s.v s.p).2 ⊆ D) (h : Q u) : Q s.v := by
  simp only [Slot.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.or_eq_true (_ == _), contains_iff_mem] at k
  obtain ⟨i, l, e⟩ := getElem_of_mem (k.1.2.elim (fun e => count_pos_iff.1 (e ▸ Nat.one_pos)) (·.2))
  have l' : i < (ups o s.v s.p).1.length := by rw [ups_len]; omega
  have := k.2 _ (getElem_mem (l := s.stop.zip (ups o s.v s.p).1) (n := i) (by rw [length_zip]; omega))
  simp only [getElem_zip, e, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact ups_q c _ _ q ⟨_, getElem_mem l', this ▸ h⟩
theorem walk_q {lax e0 e1} : ∀ l (x y q : W), walkC l ⊆ D → walk o lax e0 e1 l x y q → Q x → Q y → Q q
  | [], _, _, _, _, k, h, g => by
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at k; exact k.2 ▸ Q_ite h (Q_ite g c.z)
  | p :: l, x, y, q, s, k, h, g => by
    simp only [walk, walkC, flatMap_cons, cons_append, nil_append, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at s k
    obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k⟩ := k
    have A : p.a = true → Q p.p ∧ Q p.v := fun e => c.op true s.1 (k1.resolve_left (by simp [e]) ▸ h : Q (ls o p.p p.v))
    have B : p.b = true → Q p.p ∧ Q p.v := fun e => c.op true s.1 (k2.resolve_left (by simp [e]) ▸ g : Q (ls o p.p p.v))
    have := walk_q l _ _ _ s.2.2 k (by split; exacts [(A ‹_›).1, h]) (by split; exacts [(B ‹_›).1, g])
    split at this
    · obtain ⟨n, rfl⟩ := k3.resolve_left (by simp [*])
      refine c.up true this ?_ s.2.1
      cases e : p.a
      exacts [(B (by simpa [e] using n)).2, (A e).2]
    · exact this
theorem un_q : ∀ l g (x : W), (l.map fun y => (tls, [y.2.1, y.2.2])) ⊆ D → unOk o g x l → (g → Q x) → ∀ y ∈ l, Q (if y.1 then y.2.2 else zero o)
  | [], _, _, _, _, _ => by simp
  | y :: l, g, x, s, k, h => by
    simp only [unOk, map_cons, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', forall_mem_cons] at *
    have A : y.1 = true → Q y.2.1 ∧ Q y.2.2 := fun e => let q := k.1.resolve_left (by simp [e]); c.op true s.1 (q.2 ▸ h q.1 : Q (ls o y.2.1 y.2.2))
    exact ⟨by split; exacts [(A ‹_›).2, c.z], un_q l _ _ s.2 k.2 fun e => (A e).1⟩
theorem kid_q {g : Cfg} {w : Wit W} {q : Kid W} {r} (s : q.calls o g ⊆ D) (k : q.ok o P g w r) (h : Q q.t) : Q (q.val o g).1 := by
  simp only [Kid.ok, Kid.calls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset] at k s
  have k := k.2
  have s2 := s.2.2
  unfold Kid.val at s2 ⊢; split
  · exact h
  · rw [ite_eq_right ‹_›] at s2; exact tree_q c _ _ _ s2 (forall_mem_map.2 (un_q c _ _ _ s.2.1 k fun _ => h))
theorem node_q {g : Cfg} {rs : List W} {w : Wit W} (s : w.calls o g ⊆ D) (k : w.ok o P g rs) (h : ∀ z ∈ rs.zip w.kids, Q z.2.t) : Q (w.t o g) := by
  simp only [Wit.calls, cons_append, cons_subset, append_subset, Wit.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s k
  obtain ⟨-, -, ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  obtain ⟨⟨⟨l1, l2⟩, k1⟩, k⟩ := k
  have ts : ∀ x ∈ w.ts o g, Q x := forall_mem_map.2 fun q n => by
    obtain ⟨i, l, rfl⟩ := getElem_of_mem n
    have z := getElem_mem (l := rs.zip w.kids) (n := i) (by rw [length_zip]; omega)
    rw [getElem_zip] at z
    exact kid_q c (fun _ y => s1 (mem_flatMap.2 ⟨_, n, y⟩)) (k1 _ z) (h _ z)
  have wk : ∀ {x y}, w.walks o g x y → Q x → Q y → Q w.out := fun q => walk_q c _ _ _ _ s6 (Bool.and_eq_true_iff.1 q).2
  have top : (0 < g.walk ∧ g.slots = 0 → Q w.out) → Q (w.top o g).1 := fun z => by
    have : ∀ t : W × Cs W, (t = if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join) → t.2 ⊆ D → Q t.1 := by
      rintro _ rfl s; split
      · exact z ‹_›
      · rw [ite_eq_right ‹_›] at s; exact tree_q c _ _ _ s ts
    simp only [Wit.top] at s2 ⊢; split
    · rw [ite_eq_left ‹_›, append_subset] at s2
      exact Q_ite (chain_q c _ _ s2.2 c.z fun y n => ts _ (of_mem_zip n).1) (this _ rfl s2.1)
    · rw [ite_eq_right ‹_›] at s2; exact this _ rfl s2
  unfold Wit.t; split
  · rw [ite_eq_left ‹_›, Bool.or_eq_true, beq_iff_eq] at k
    exact top fun z => wk (k.resolve_left (by omega)) (getD_q (f := id) ts c.z) (getD_q (f := id) ts c.z)
  · rw [ite_eq_right ‹_›] at k
    simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true] at k
    have sv : ∀ y ∈ w.sv, Q y.1 := forall_mem_map.2 fun q n =>
      slot_q c (k.1.2 q n) (fun _ y => s3 (mem_flatMap.2 ⟨_, n, y⟩)) (k.1.1.1 ▸ top fun z => absurd z.2 ‹_›)
    have k := k.2
    split
    · rw [ite_eq_left ‹_›] at k
      exact wk k (getD_q sv c.z) (chain_q c _ _ s4 (Q_ite (getD_q sv c.z) c.z) fun y n => sv y (mem_of_mem_drop n))
    · rw [ite_eq_right ‹_›] at k; exact copies_q c _ _ _ s5 (Bool.and_eq_true_iff.1 k).2 c.z sv
end
theorem inv (h : Below o D y t) : y = t ∨ ∃ g p q, (tg g, [p, q]) ∈ D ∧ t = o.H (tg g) [p, q] ∧ (Below o D y p ∨ Below o D y q) := by
  cases h with
  | refl => exact .inl rfl
  | l g m h => exact .inr ⟨g, _, _, m, rfl, .inl h⟩
  | r g m h => exact .inr ⟨g, _, _, m, rfl, .inr h⟩
/-- y is the value of a call of D under a tag other than sn, ls -/
def Atom (o : Ops W) (D : Cs W) (y : W) : Prop := ∃ k ∈ D, y = o.H k.1 k.2 ∧ ∀ g, k.1 ≠ tg g
theorem atom_eq (nc : NC o.H (zero o) D) (A : Atom o D t) (h : Below o D y t) : y = t := by
  obtain e | ⟨g, p, q, m, e, -⟩ := inv h
  · exact e
  · obtain ⟨k, n, f, x⟩ := A
    exact (x g (congrArg Prod.fst (nc.inj _ n _ m (f.symm.trans e)))).elim
theorem off (nc : NC o.H (zero o) D) (A : Atom o D y) : Cl o D fun t => ¬ Below o D y t := by
  obtain ⟨k, n, f, x⟩ := A
  refine ⟨fun h => ?_, fun g l r p q m h => ?_, fun g l r m h => ⟨fun z => h (.l g m z), fun z => h (.r g m z)⟩⟩
  · obtain e | ⟨g, p, q, m, e, -⟩ := inv h
    exacts [nc.nz _ n (f.symm.trans e), nc.nz _ m e.symm]
  · obtain e | ⟨g', p', q', m', e, z⟩ := inv h
    · exact x g (congrArg Prod.fst (nc.inj _ n _ m (f.symm.trans e)))
    · cases (nc.args m m' e).2; exact z.elim p q
/-- STEP, any Cfg: an atom below a node's tree is below one child's tree -/
theorem step {g : Cfg} {rs : List W} {w : Wit W} (nc : NC o.H (zero o) D) (s : w.calls o g ⊆ D) (k : w.ok o P g rs) (A : Atom o D y) (h : Below o D y (w.t o g)) :
    ∃ z ∈ rs.zip w.kids, Below o D y z.2.t ∧ z.1 = o.H DomainTagNumber.it [z.2.t, z.2.ctx] ∧ (DomainTagNumber.it, [z.2.t, z.2.ctx]) ∈ D ∧
      (z.2.ctx = w.x ∨ z.2.ctx = zero o ∨ unlift o P w.x [w.lw z.2] = some z.2.ctx) := by
  have ⟨z, m, b⟩ : ∃ z ∈ rs.zip w.kids, Below o D y z.2.t :=
    Classical.byContradiction fun n => node_q (off nc A) s k (fun z m b => n ⟨z, m, b⟩) h
  simp only [Wit.calls, cons_append, cons_subset, append_subset, Wit.ok, Bool.and_eq_true, all_eq_true] at s k
  have k := k.1.2 z m
  simp only [Kid.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨⟨⟨e, k1⟩, k2⟩, -⟩, -⟩, -⟩ := k
  refine ⟨z, m, b, e, s.2.2.1.1.1.1.1 (mem_flatMap.2 ⟨_, (of_mem_zip m).2, .head _⟩), ?_⟩
  obtain e | e := k2
  · exact .inr (.inr (k1.resolve_left (by omega)))
  · split at e
    exacts [.inr (.inl e), .inl e]
theorem el_cons {us : List (Step W)} {s} (h : El o P us D a t) : El o P (s :: us) D a t := by
  induction h with
  | z => exact .z | s m => exact .s (.tail _ m) | sn g _ _ m p r => exact .sn g p r m
  | v n s e => exact .v (.tail _ n) (fun _ x => by have := s x; simp only [lifts, flatMap_cons] at *; exact mem_append_right _ this) e
/-- one step of extraction: an accepted object opens on a step whose known roots are accepted at lower ranks -/
def Ext (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (Acc : Nat → W → Prop) : Prop :=
  ∀ r x, Acc r x → ∃ (s : Step W) (k : List W), s.root o = x ∧ s.ok o P Hs Au k ∧ ∀ z ∈ k, ∃ j, j < r ∧ Acc j z
/-- DESCENT: at most r + 1 opened objects make the atom a true element, or their calls hold a collision or a preimage of 0 -/
theorem descent {Acc} (on : ∀ c, P.off c = false) (X : Ext o P Hs Au Acc) : ∀ (r : Nat) (C : Cs W) (t a : W), Acc r (o.H DomainTagNumber.it [t, a]) → (DomainTagNumber.it, [t, a]) ∈ C → Atom o C y → Below o C y t →
    ∃ us : List (Step W), us.length ≤ r + 1 ∧ (∀ s ∈ us, ∃ k, s.ok o P Hs Au k) ∧
      (NC o.H (zero o) (C ++ us.flatMap (·.calls o)) → El o P us (C ++ us.flatMap (·.calls o)) a y) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro C t a h m A b
  obtain ⟨s, k, e, ok, low⟩ := X _ _ h
  have one : ∀ z ∈ [s], ∃ k, z.ok o P Hs Au k := forall_mem_singleton.2 ⟨k, ok⟩
  by_cases nc : NC o.H (zero o) (C ++ s.calls o)
  · have A' : Atom o (C ++ s.calls o) y := let ⟨k, n, f⟩ := A; ⟨k, mem_append_left _ n, f⟩
    have b' : Below o (C ++ s.calls o) y t := b.trans .refl (subset_append_left ..)
    cases s with
    | v x w =>
      cases (nc.args (mem_append_right _ (.head _)) (mem_append_left _ m) e).2
      cases atom_eq nc ⟨dvC o x, mem_append_right _ (.tail _ (.head _)), rfl, fun g => by cases g <;> simp [dvC, tg, DomainTagNumber.DV, tsn, tls]⟩ b'
      exact ⟨_, by simp, one, fun _ => .v (.head _) (nil_subset _) rfl⟩
    | s x w =>
      cases (nc.args (mem_append_right _ (.head _)) (mem_append_left _ m) e).2
      cases atom_eq nc ⟨dsC o x, mem_append_right _ (.tail _ (.head _)), rfl, fun g => by cases g <;> simp [dsC, tg, DomainTagNumber.DS, tsn, tls]⟩ b'
      exact ⟨_, by simp, one, fun _ => .s (.head _)⟩
    | n g rs w =>
      cases (nc.args (mem_append_right _ (.tail _ (.head _))) (mem_append_left _ m) e).2
      have ok' := ok
      simp only [Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at ok'
      obtain ⟨z, mz, bz, ez, cz, lz⟩ := step nc (subset_append_right ..) ok'.2 A' b'
      obtain ⟨j, lt, hj⟩ := low _ (ok'.1 _ (of_mem_zip mz).1)
      obtain ⟨us, len, oks, el⟩ := ih j lt _ _ _ (ez ▸ hj) cz A' bz
      have all : ∀ s ∈ Step.n g rs w :: us, ∃ k, s.ok o P Hs Au k := forall_mem_cons.2 ⟨⟨k, ok⟩, oks⟩
      refine ⟨.n g rs w :: us, by simp only [length_cons]; omega, all, fun n => ?_⟩
      have c : Cx o P Hs Au (.n g rs w :: us) _ := ⟨on, n, fun _ q _ z => mem_append_right _ (mem_flatMap.2 ⟨_, q, z⟩), fun q => (all _ q).choose_spec⟩
      rw [flatMap_cons, ← append_assoc] at n c ⊢
      have el := el_cons (s := .n g rs w) (el n)
      obtain e | e | e := lz
      · exact e ▸ el
      · exact El.free c (e ▸ el)
      · exact el.lift (mem_flatMap.2 ⟨_, .head _, mem_map_of_mem (of_mem_zip mz).2⟩) e
  · exact ⟨[s], by simp, one, fun n => (nc (by simpa using n)).elim⟩
theorem held1 {us : List (Step W)} (c : Cx o P Hs Au us D) (n : NumInj o) (hC : P.C ≤ 60) (k : ∀ s ∈ us, ∃ k, s.ok o P Hs Au k) {y : Body W} {f} (mf : f ∈ y.facts o P a)
    (q : word o f ∈ D) (h : El o P us D a (o.H (word o f).1 (word o f).2)) : Held o P Hs Au us f := by
  have h := h.read c q rfl
  simp only [Body.facts, c.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf <;> obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, e⟩ | ⟨_ | _, _, _, -, -, e⟩ := h <;> try cases (Prod.mk.inj e).1
  · have := (words_inj n (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    refine ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · have g := (Prod.mk.inj e).2
    have : y.spub o P j = x := by
      generalize y.spub o P j = x' at g
      simp only [dsC, cons.injEq, and_true] at g; have := (n.pk g.2.2.1).1; cases x; cases x'; simp_all
    exact ⟨w, this ▸ p, this ▸ (k _ p).choose_spec⟩
/-- Path form of RecursiveRows.sound. For each fact of an accepted stamp of rank r there is a list of at most r + 1 steps on which the fact holds, provided that their calls and the validator's own are free of collisions (`NC`). The list is only shown to exist: the statement does not tie it to an extractor's output. -/
theorem path_sound {Acc} (hP : P.Ok) (n : NumInj o) (X : Ext o P Hs Au Acc) {m ls r} {p : Pack W} (one : ∀ y ∈ p, y.2.2 = a) (h : Acc r (o.H DomainTagNumber.it [(parts o m ls).1, a]))
    (b : (els o P p).map (·.1) ⊆ ls.flatten) : ∀ f ∈ p.facts o P, ∃ us : List (Step W), us.length ≤ r + 1 ∧
      (NC o.H (zero o) (((DomainTagNumber.it, [(parts o m ls).1, a]) :: (parts o m ls).2 ++ (els o P p).flatMap (·.2)) ++ us.flatMap (·.calls o)) → Held o P Hs Au us f) := by
  intro f mf
  obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; cases one y my
  have q : (unit o (y.1.facts o P y.2.2)).2 ⊆ (DomainTagNumber.it, [(parts o m ls).1, y.2.2]) :: (parts o m ls).2 ++ (els o P p).flatMap (·.2) :=
    fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem my, z⟩)
  have b1 : Below o ((DomainTagNumber.it, [(parts o m ls).1, y.2.2]) :: (parts o m ls).2 ++ (els o P p).flatMap (·.2)) (unit o (y.1.facts o P y.2.2)).1 (parts o m ls).1 :=
    (parts_op _ (b (mem_map_of_mem (mem_map_of_mem my)))).trans .refl fun _ z => .tail _ (mem_append_left _ z)
  simp only [unit, append_subset] at q b1
  have w := q.1 (mem_map_of_mem mf)
  have tag : ∀ g, (word o f).1 ≠ tg g := by
    simp only [Body.facts, hP.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
    obtain ⟨j, -, rfl | rfl⟩ := mf <;> intro g <;> cases g <;> simp [word, dvC, dsC, tg, DomainTagNumber.DV, DomainTagNumber.DS, tsn, tls]
  obtain ⟨us, len, oks, el⟩ := descent hP.on X r _ _ _ h (.head _) ⟨_, w, rfl, tag⟩ ((full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf))).trans b1)
  exact ⟨us, len, fun nc => held1 ⟨hP.on, nc, fun _ q _ z => mem_append_right _ (mem_flatMap.2 ⟨_, q, z⟩), fun q => (oks _ q).choose_spec⟩ n hP.C.2 oks mf (mem_append_left _ w) (el nc)⟩
end LedgerRules.RecursiveRows.CappedTexts
#print axioms LedgerRules.RecursiveRows.CappedTexts.step
#print axioms LedgerRules.RecursiveRows.CappedTexts.descent
#print axioms LedgerRules.RecursiveRows.CappedTexts.path_sound
