import LedgerRules.RecursiveRelation
import LedgerRules.FactHomomorphism
/-! The recursive back end: a finite derivation of a stamp's root gives every fact of its bodies a witness, or a collision or a preimage of 0. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe List
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (us : List (Step W)) (D : Cs W)
/-- lift rows of the steps -/
def lifts : List (LWit W U Bool) := us.flatMap fun | .n _ _ w => w.kids.map w.lw | _ => []
/-- true elements under the anchor a -/
inductive El (a : W) : W → Prop
  | z : El a (zero o)
  | v {x w ls} : .v x w ∈ us → ls ⊆ lifts us → unlift o P a ls = some x.anc → El a (x.D (val o))
  | s {y w} : .s y w ∈ us → El a (itemS (val o) y)
  | sn (g) {l r} : El a l → El a r → (tg g, [l, r]) ∈ D → El a (o.H (tg g) [l, r])
structure Cx : Prop where
  on : ∀ c, P.off c = false
  nc : NC o.H (zero o) D
  sub : ∀ s ∈ us, s.calls o ⊆ D
  lv : ∀ {x w}, .v x w ∈ us → (R o P Hs Au (.v x) (.v [] w)).isSome
variable {o P Hs Au us D} {a b t u v : W} (c : Cx o P Hs Au us D)
local notation "E" => El o P us D
theorem E_ite {p : Prop} [Decidable p] (h : E a u) (k : E a v) : E a (if p then u else v) := by split <;> assumption
theorem level_el {dup d} : ∀ l j, (level o dup d l j).2.2 ⊆ D → (∀ x ∈ l, E a x) → ∀ x ∈ (level o dup d l j).1, E a x
  | p :: q :: r, j, s, h => by
    simp only [level, cons_subset, forall_mem_cons] at *
    exact ⟨E_ite (.sn false h.1 h.2.1 s.1) h.1, level_el r _ s.2 h.2.2⟩
  | [p], j, s, h => by
    cases dup <;> simp only [level, forall_mem_singleton, ite_true, cons_subset, Bool.false_eq_true, ite_false] at *
    exacts [h, .sn false h h s.1]
  | [], _, _, _ => by simp [level]
theorem tree_el {dup d} : ∀ n l j, (tree o dup d n l j).2 ⊆ D → (∀ x ∈ l, E a x) → E a (tree o dup d n l j).1
  | n + 1, p :: q :: r, j, s, h => by
    simp only [tree, append_subset] at *; exact tree_el n _ _ s.2 (level_el _ _ s.1 h)
  | 0, [], _, _, _ | _ + 1, [], _, _, _ => .z
  | 0, p :: _, _, _, h | _ + 1, [p], _, _, h => h p (.head _)
theorem chain_el : ∀ l (x : W), (chain o x l).2 ⊆ D → E a x → (∀ y ∈ l, E a y.1) → E a (chain o x l).1
  | [], _, _, h, _ => h
  | y :: l, x, s, h, k => by
    simp only [chain, cons_subset, forall_mem_cons] at *; exact chain_el l _ s.2 (E_ite (.sn true h k.1 s.1) h) k.2
theorem copies_el {n} : ∀ f l (u : W), (copies o n f l u).2.2 ⊆ D → (copies o n f l u).2.1 → E a u → (∀ y ∈ l, E a y.1) → E a (copies o n f l u).1
  | [], _, _, _, _, h, _ => h
  | f :: r, l, u, s, q, h, k => by
    simp only [copies, append_subset, Bool.and_eq_true, beq_iff_eq] at *
    exact copies_el r _ _ s.2 q.2 (chain_el _ _ s.1 (q.1 ▸ h) fun y m => k y (mem_of_mem_take m)) fun y m => k y (mem_of_mem_drop m)
theorem unlift_cons {l r} (h : unlift o P a [l] = some b) : unlift o P a (l :: r) = unlift o P b r := by
  simp only [unlift] at h ⊢; split at h
  · cases h; simp [*]
  · cases h
theorem El.lift {l} (m : l ∈ lifts us) (q : unlift o P a [l] = some b) (h : E b t) : E a t := by
  induction h with
  | z => exact .z | s m => exact .s m | sn g _ _ m p r => exact .sn g p r m
  | v n s e => exact .v n (cons_subset.2 ⟨m, s⟩) ((unlift_cons q).trans e)
include c
theorem anc_eq (e rt hr sp) : ancOf (val o) P e rt hr sp = o.H DomainTagNumber.an (anC o e rt hr sp).2 := by simp only [ancOf, uN, c.on]; rfl
/-- no V leaf lies under the anchor 0 -/
theorem El.free (h : E (zero o) t) : E a t := by
  induction h with
  | z => exact .z | s m => exact .s m | sn g _ _ m p r => exact .sn g p r m
  | @v x w ls n s e =>
    exfalso
    cases ls with
    | nil =>
      have r := c.lv n
      simp only [R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true, Par.ok, V, cons_append, all_cons, c.on, Chk.ok, Bool.false_or] at r
      have r := eq_of_beq (a := x.anc) r.2.1
      exact c.nc.nz _ (c.sub _ n (.tail _ (.tail _ (.head _)))) (((Option.some.inj e).trans (r.trans (anc_eq c ..))).symm)
    | cons l r =>
      obtain ⟨y, m, q⟩ := mem_flatMap.1 (s (.head _))
      cases y with
      | n g rs w' =>
        obtain ⟨k, -, rfl⟩ := mem_map.1 q
        simp only [unlift, Option.ite_none_right_eq_some, Bool.and_eq_true, Par.ok, Lift, all_cons, c.on, Chk.ok, Bool.false_or] at e
        have r := eq_of_beq (a := zero o) e.1.2.1
        exact c.nc.nz _ (c.sub _ m (.head _)) (r.trans (anc_eq c ..)).symm
      | _ => cases q
/-- a true word read as a call of D -/
theorem El.read {k ws} (m : (k, ws) ∈ D) (h : E a t) (e : t = o.H k ws) :
    (∃ x w ls, .v x w ∈ us ∧ ls ⊆ lifts us ∧ unlift o P a ls = some x.anc ∧ (k, ws) = dvC o x) ∨ (∃ y w, .s y w ∈ us ∧ (k, ws) = dsC o y) ∨
    ∃ g l r, E a l ∧ E a r ∧ (k, ws) = (tg g, [l, r]) := by
  cases h with
  | z => exact (c.nc.ne m e.symm).elim
  | v n s q => exact .inl ⟨_, _, _, n, s, q, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩
  | s n => exact .inr (.inl ⟨_, _, n, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩)
  | sn g p q n => exact .inr (.inr ⟨g, _, _, p, q, c.nc.inj _ m _ n e.symm⟩)
theorem El.open (g) (m : (tg g, [u, v]) ∈ D) (h : E a (o.H (tg g) [u, v])) : E a u ∧ E a v := by
  obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, _, p, q, e⟩ := h.read c m rfl
  · cases g <;> cases e
  · cases g <;> cases e
  · cases (Prod.mk.inj e).2; exact ⟨p, q⟩
theorem ups_el : ∀ p (v : W), (ups o v p).2 ⊆ D → (∃ x ∈ (ups o v p).1, E a x) → E a v
  | [], _, _, h => by simpa [ups] using h
  | y :: p, v, s, ⟨x, m, h⟩ => by
    simp only [ups, cons_subset, mem_cons] at s m
    obtain rfl | m := m
    · exact h
    · have := ups_el p _ s.2 ⟨x, m, h⟩; have s := s.1
      unfold pair at this s; split at this <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at s
      exacts [(El.open c _ s this).2, (El.open c _ s this).1]
omit c in
theorem ups_len : ∀ p (v : W), (ups o v p).1.length = p.length + 1
  | [], _ => rfl | _ :: p, _ => congrArg (· + 1) (ups_len p _)
theorem slot_el {lax d} {s : Slot W} (k : s.ok o lax d u) (q : (ups o s.v s.p).2 ⊆ D) (h : E a u) : E a s.v := by
  simp only [Slot.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.or_eq_true (_ == _), contains_iff_mem] at k
  obtain ⟨i, l, e⟩ := getElem_of_mem (k.1.2.elim (fun e => count_pos_iff.1 (e ▸ Nat.one_pos)) (·.2))
  have l' : i < (ups o s.v s.p).1.length := by rw [ups_len]; omega
  have := k.2 _ (getElem_mem (l := s.stop.zip (ups o s.v s.p).1) (n := i) (by rw [length_zip]; omega))
  simp only [getElem_zip, e, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact ups_el c _ _ q ⟨_, getElem_mem l', this ▸ h⟩
theorem walk_el {lax e0 e1} : ∀ l (x y q : W), walkC l ⊆ D → walk o lax e0 e1 l x y q → E a x → E a y → E a q
  | [], _, _, _, _, k, h, g => by
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at k; exact k.2 ▸ E_ite h (E_ite g .z)
  | p :: l, x, y, q, s, k, h, g => by
    simp only [walk, walkC, flatMap_cons, cons_append, nil_append, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at s k
    obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k⟩ := k
    have A : p.a = true → E a p.p ∧ E a p.v := fun e => El.open c true s.1 (k1.resolve_left (by simp [e]) ▸ h : E a (ls o p.p p.v))
    have B : p.b = true → E a p.p ∧ E a p.v := fun e => El.open c true s.1 (k2.resolve_left (by simp [e]) ▸ g : E a (ls o p.p p.v))
    have := walk_el l _ _ _ s.2.2 k (by split; exacts [(A ‹_›).1, h]) (by split; exacts [(B ‹_›).1, g])
    split at this
    · obtain ⟨n, rfl⟩ := k3.resolve_left (by simp [*])
      refine .sn true this ?_ s.2.1
      cases e : p.a
      exacts [(B (by simpa [e] using n)).2, (A e).2]
    · exact this
theorem un_el : ∀ l g (x : W), (l.map fun y => (tls, [y.2.1, y.2.2])) ⊆ D → unOk o g x l → (g → E a x) → ∀ y ∈ l, E a (if y.1 then y.2.2 else zero o)
  | [], _, _, _, _, _ => by simp
  | y :: l, g, x, s, k, h => by
    simp only [unOk, map_cons, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', forall_mem_cons] at *
    have A : y.1 = true → E a y.2.1 ∧ E a y.2.2 := fun e => let q := k.1.resolve_left (by simp [e]); El.open c true s.1 (q.2 ▸ h q.1 : E a (ls o y.2.1 y.2.2))
    exact ⟨by split; exacts [(A ‹_›).2, .z], un_el l _ _ s.2 k.2 fun e => (A e).1⟩
/-- a true root -/
def Tru (o : Ops W) (P : Par) (us : List (Step W)) (D : Cs W) (r : W) : Prop := ∃ t a, r = o.H DomainTagNumber.it [t, a] ∧ (DomainTagNumber.it, [t, a]) ∈ D ∧ El o P us D a t
theorem Tru.read (m : (DomainTagNumber.it, [t, a]) ∈ D) (h : Tru o P us D (o.H DomainTagNumber.it [t, a])) : E a t := by
  obtain ⟨_, _, e, n, h⟩ := h; cases (c.nc.args m n e).2; exact h
theorem kid_el {g rs w q r} (m : .n g rs w ∈ us) (n : q ∈ w.kids) (s : q.calls o g ⊆ D) (k : q.ok o P g w r) (h : Tru o P us D r) : E w.x (q.val o g).1 := by
  simp only [Kid.ok, Kid.calls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset] at k s
  obtain ⟨⟨⟨⟨⟨rfl, k1⟩, k2⟩, -⟩, -⟩, k⟩ := k
  have h := h.read c s.1
  have h : E w.x q.t := by
    obtain e | e := k2
    · exact h.lift (mem_flatMap.2 ⟨_, m, mem_map_of_mem n⟩) (k1.resolve_left (by omega))
    · split at e
      exacts [El.free c (e ▸ h), e ▸ h]
  have s2 := s.2.2
  unfold Kid.val at s2 ⊢; split
  · exact h
  · rw [ite_eq_right ‹_›] at s2; exact tree_el _ _ _ s2 (forall_mem_map.2 (un_el c _ _ _ s.2.1 k fun _ => h))
omit c in
theorem getD_el {l : List β} {f : β → W} {i d} (h : ∀ x ∈ l, E a (f x)) (y : E a (f d)) : E a (f (l.getD i d)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]?
  exacts [y, h _ (mem_of_getElem? e)]
theorem node_el {g rs w} (m : .n g rs w ∈ us) (k : w.ok o P g rs) (h : ∀ r ∈ rs, Tru o P us D r) : E w.x (w.t o g) := by
  have s := c.sub _ m
  simp only [Step.calls, Wit.calls, cons_append, cons_subset, append_subset, Wit.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s k
  obtain ⟨-, -, ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  obtain ⟨⟨⟨l1, l2⟩, k1⟩, k⟩ := k
  have ts : ∀ x ∈ w.ts o g, E w.x x := forall_mem_map.2 fun q n => by
    obtain ⟨i, l, rfl⟩ := getElem_of_mem n
    have z := getElem_mem (l := rs.zip w.kids) (n := i) (by rw [length_zip]; omega)
    rw [getElem_zip] at z
    exact kid_el c m n (fun _ y => s1 (mem_flatMap.2 ⟨_, n, y⟩)) (k1 _ z) (h _ (getElem_mem _))
  have wk : ∀ {x y}, w.walks o g x y → E w.x x → E w.x y → E w.x w.out := fun q => walk_el c _ _ _ _ s6 (Bool.and_eq_true_iff.1 q).2
  have top : (0 < g.walk ∧ g.slots = 0 → E w.x w.out) → E w.x (w.top o g).1 := fun z => by
    have : ∀ t : W × Cs W, (t = if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join) → t.2 ⊆ D → E w.x t.1 := by
      rintro _ rfl s; split
      · exact z ‹_›
      · rw [ite_eq_right ‹_›] at s; exact tree_el _ _ _ s ts
    simp only [Wit.top] at s2 ⊢; split
    · rw [ite_eq_left ‹_›, append_subset] at s2
      exact E_ite (chain_el _ _ s2.2 .z fun y n => ts _ (of_mem_zip n).1) (this _ rfl s2.1)
    · rw [ite_eq_right ‹_›] at s2; exact this _ rfl s2
  unfold Wit.t; split
  · rw [ite_eq_left ‹_›, Bool.or_eq_true, beq_iff_eq] at k
    exact top fun z => wk (k.resolve_left (by omega)) (getD_el (f := id) ts .z) (getD_el (f := id) ts .z)
  · rw [ite_eq_right ‹_›] at k
    simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true] at k
    have sv : ∀ y ∈ w.sv, E w.x y.1 := forall_mem_map.2 fun q n =>
      slot_el c (k.1.2 q n) (fun _ y => s3 (mem_flatMap.2 ⟨_, n, y⟩)) (k.1.1.1 ▸ top fun z => absurd z.2 ‹_›)
    have k := k.2
    split
    · rw [ite_eq_left ‹_›] at k
      exact wk k (getD_el sv .z) (chain_el _ _ s4 (E_ite (getD_el sv .z) .z) fun y n => sv y (mem_of_mem_drop n))
    · rw [ite_eq_right ‹_›] at k; exact copies_el _ _ _ s5 (Bool.and_eq_true_iff.1 k).2 .z sv
/-- every stamp of a valid list has a true root -/
theorem truth : ∀ l, l ⊆ us → valid o P Hs Au l → ∀ s ∈ l, Tru o P us D (s.root o)
  | [], _, _ => by simp
  | s :: l, m, k => by
    simp only [valid, Bool.and_eq_true, cons_subset] at m k
    have ih := truth l m.2 k.2
    refine forall_mem_cons.2 ⟨⟨_, _, rfl, ?_⟩, ih⟩
    have q := c.sub _ m.1
    cases s with
    | v x w => exact ⟨q (.head _), .v m.1 (nil_subset _) rfl⟩
    | s y w => exact ⟨q (.head _), .s m.1⟩
    | n g rs w =>
      simp only [Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem, mem_map] at k
      exact ⟨q (.tail _ (.head _)), node_el c m.1 k.1.2 fun r n => let ⟨y, p, e⟩ := k.1.1 r n; e ▸ ih y p⟩
omit c in
/-- x lies at or below t in the sn and ls calls C -/
inductive Below (o : Ops W) (C : Cs W) (x : W) : W → Prop
  | refl : Below o C x x
  | l (g) {p q} : (tg g, [p, q]) ∈ C → Below o C x p → Below o C x (o.H (tg g) [p, q])
  | r (g) {p q} : (tg g, [p, q]) ∈ C → Below o C x q → Below o C x (o.H (tg g) [p, q])
theorem El.down (e : E a t) (h : Below o D u t) : E a u := by
  induction h with
  | refl => exact e | l g m _ ih => exact ih (e.open c g m).1 | r g m _ ih => exact ih (e.open c g m).2
omit c
theorem Below.trans {C} (h : Below o C u v) (k : Below o D v t) (s : C ⊆ D := by exact Subset.refl _) : Below o D u t := by
  induction k with
  | l g m _ ih => exact .l g m ih | r g m _ ih => exact .r g m ih
  | refl => induction h with | refl => exact .refl | l g m _ ih => exact .l g (s m) ih | r g m _ ih => exact .r g (s m) ih
theorem level_op : ∀ l, (level o false true l []).2.2 ⊆ D → (level o false true l []).2.1 = [] ∧ 2 * (level o false true l []).1.length ≤ l.length + 1 ∧
    ∀ x ∈ l, ∃ y ∈ (level o false true l []).1, Below o D x y
  | p :: q :: r, s => by
    simp only [level, cons_subset, forall_mem_cons, tail_nil, headD_nil, ite_true, length_cons] at *
    have := level_op r s.2
    exact ⟨this.1, by omega, ⟨_, .head _, .l false s.1 .refl⟩, ⟨_, .head _, .r false s.1 .refl⟩, fun x m => let ⟨y, e, f⟩ := this.2.2 x m; ⟨y, .tail _ e, f⟩⟩
  | [p], _ => ⟨rfl, Nat.le_refl _, fun x m => ⟨x, m, .refl⟩⟩
  | [], _ => by simp [level]
theorem tree_op : ∀ n l, l.length ≤ n + 1 → (tree o false true n l []).2 ⊆ D → ∀ x ∈ l, Below o D x (tree o false true n l []).1
  | n + 1, p :: q :: r, l, s => by
    simp only [tree, append_subset] at s ⊢
    have y := level_op _ s.1
    rw [y.1] at s ⊢
    exact fun x m => let ⟨z, e, f⟩ := y.2.2 x m; f.trans (tree_op n _ (by have := y.2.1; simp only [length_cons] at *; omega) s.2 z e)
  | 0, [], _, _ | _ + 1, [], _, _ => by simp
  | 0, [p], _, _ | _ + 1, [p], _, _ => forall_mem_singleton.2 .refl
theorem full_op (l) (s : (full o false l).2 ⊆ D) : ∀ x ∈ l, Below o D x (full o false l).1 := tree_op _ _ (Nat.le_succ _) s
theorem chain_op : ∀ (l : List W) (x : W), (chain o x (l.map (·, true))).2 ⊆ D → ∀ y ∈ x :: l, Below o D y (chain o x (l.map (·, true))).1
  | [], _, _ => forall_mem_singleton.2 .refl
  | y :: l, x, s => by
    have := chain_op l _ (cons_subset.1 s).2
    simp only [chain, map_cons, cons_subset, ite_true, forall_mem_cons] at *
    exact ⟨.trans (.l true s.1 .refl) this.1, .trans (.r true s.1 .refl) this.1, this.2⟩
theorem chunks_mem {k} {x : W} : ∀ n l, l.length ≤ n → x ∈ l → ∃ y ∈ chunks k n l, x ∈ y
  | _, [], _, m => by cases m
  | 0, _ :: _, e, _ => by cases e
  | n + 1, p :: l, e, m => by
    rw [← take_append_drop (k + 1) (p :: l), mem_append] at m
    obtain m | m := m
    · exact ⟨_, .head _, m⟩
    · obtain ⟨y, q, r⟩ := chunks_mem n _ (by simp only [length_drop, length_cons] at *; omega) m; exact ⟨y, .tail _ q, r⟩
theorem canon_op {k} (l) (s : (canon o k l).2 ⊆ D) : ∀ x ∈ l, Below o D x (canon o k l).1 := by
  revert s; unfold canon; split
  · exact fun _ => forall_mem_singleton.2 .refl
  · intro s x m
    obtain ⟨y, p, q⟩ := chunks_mem (k := k) _ _ (Nat.le_refl _) m
    rw [append_subset] at s
    exact (chain_op y _ (fun _ z => s.1 (mem_flatMap.2 ⟨_, mem_map_of_mem p, z⟩)) x (.tail _ q)).trans (full_op _ s.2 _ (mem_map_of_mem (mem_map_of_mem p)))
theorem parts_op {k} {ls : List (List W)} : ∀ x ∈ ls.flatten, Below o (parts o k ls).2 x (parts o k ls).1 := fun x m => let ⟨l, p, q⟩ := mem_flatten.1 m
  (canon_op l (fun _ z => mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem p, z⟩)) x q).trans (full_op _ (subset_append_right ..) _ (mem_map_of_mem (mem_map_of_mem p)))
include c
/-- the fact holds on a witness of the derivation, through lift rows of the derivation -/
def Held (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (us : List (Step W)) : Fact W → Prop
  | .v x => ∃ b w ls, .v { x with anc := b } w ∈ us ∧ ls ⊆ lifts us ∧ unlift o P x.anc ls = some b ∧ (R o P Hs Au (.v x) (.v ls w)).isSome
  | .s y => ∃ w, .s y w ∈ us ∧ (R o P Hs Au (.s y) (.s w)).isSome
  | .d .. => True
omit c in
theorem leaf_ok : ∀ {l : List (Step W)}, valid o P Hs Au l → ∀ s ∈ l, ∃ k, s.ok o P Hs Au k
  | [], _ => by simp
  | _ :: _, k => forall_mem_cons.2 ⟨⟨_, (Bool.and_eq_true_iff.1 k).1⟩, leaf_ok (Bool.and_eq_true_iff.1 k).2⟩
theorem held (n : NumInj o) (hC : P.C ≤ 60) (k : valid o P Hs Au us) {y : Body W} (q : (unit o (y.facts o P a)).2 ⊆ D) (h : E a (unit o (y.facts o P a)).1) :
    ∀ f ∈ y.facts o P a, Held o P Hs Au us f := by
  intro f mf
  simp only [unit, append_subset] at q h
  have h := (h.down c (full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf)))).read c (q.1 (mem_map_of_mem mf)) rfl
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
    exact ⟨w, this ▸ p, this ▸ (leaf_ok k _ p).choose_spec⟩
omit c
/-- For any tree t (calls C) above the elements of a pack on one anchor: every fact holds, or the finder succeeds on the node's own calls and two steps. -/
theorem sound_tree (hP : P.Ok) (n : NumInj o) (k : valid o P Hs Au us) {C} {p : Pack W} (one : ∀ y ∈ p, y.2.2 = a) (r : o.H DomainTagNumber.it [t, a] ∈ us.map (·.root o))
    (b : ∀ y ∈ els o P p, Below o C y.1 t) : OrBad o.H (zero o) ((DomainTagNumber.it, [t, a]) :: C ++ (els o P p).flatMap (·.2)) us (·.calls o) (∀ f ∈ p.facts o P, Held o P Hs Au us f) :=
  orBad fun nc f mf => by
    obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; obtain ⟨z, mz, e⟩ := mem_map.1 r; cases one y my
    have c : Cx o P Hs Au us _ := ⟨hP.on, nc, fun _ q _ z => mem_append_right _ (mem_flatMap.2 ⟨_, q, z⟩), fun q => (leaf_ok k _ q).choose_spec⟩
    exact held c n hP.C.2 k (fun _ z => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem my, z⟩)))
      ((Tru.read c (.head _) (e ▸ truth c us (Subset.refl _) k z mz)).down c ((b _ (mem_map_of_mem my)).trans .refl fun _ z => .tail _ (mem_append_left _ (mem_append_left _ z)))) f mf
/-- The stamp as a node computes it: parts ls, in any order, that list every element of the pack. -/
theorem sound (hP : P.Ok) (n : NumInj o) (k : valid o P Hs Au us) {m ls} {p : Pack W} (one : ∀ y ∈ p, y.2.2 = a) (r : o.H DomainTagNumber.it [(parts o m ls).1, a] ∈ us.map (·.root o))
    (b : (els o P p).map (·.1) ⊆ ls.flatten) : OrBad o.H (zero o) ((DomainTagNumber.it, [(parts o m ls).1, a]) :: (parts o m ls).2 ++ (els o P p).flatMap (·.2)) us (·.calls o)
      (∀ f ∈ p.facts o P, Held o P Hs Au us f) := sound_tree hP n k one r fun _ y => parts_op _ (b (mem_map_of_mem y))
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.sound
