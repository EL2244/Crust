import AuthorizationDebts.TruthDebtsPolicyAuthority
import RecursiveNode.TruthSoundness
/-! The gadgets keep El_K; ruleW and ruleP. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List
open LedgerRules.RecursiveRows.RecursiveSoundness (Imp imp_map k1)
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {us : List (Step W)} {D : Cs W} {Sg Sr K K' : W → Prop} {a b t u v x e : W} (c : RecursiveRows.Cx o P Hs box us D)
local notation "E" => El o P d alg X us D Sg Sr K
local notation "E0" => El o P d alg X us D Sg Sr no
local notation "EK" => El o P d alg X us D Sg Sr
theorem E_ite {p : Prop} [Decidable p] (h : E a u) (k : E a v) : E a (if p then u else v) := by split <;> assumption
theorem level_el {dup dd} : ∀ l j, (level o dup dd l j).2.2 ⊆ D → (∀ x ∈ l, E a x) → ∀ x ∈ (level o dup dd l j).1, E a x
  | p :: q :: r, j, s, h => by
    simp only [level, cons_subset, forall_mem_cons] at *
    exact ⟨E_ite (.sn false h.1 h.2.1 s.1) h.1, level_el r _ s.2 h.2.2⟩
  | [p], j, s, h => by
    cases dup <;> simp only [level, forall_mem_singleton, ite_true, cons_subset, Bool.false_eq_true, ite_false] at *
    exacts [h, .sn false h h s.1]
  | [], _, _, _ => by simp [level]
theorem tree_el {dup dd} : ∀ n l j, (tree o dup dd n l j).2 ⊆ D → (∀ x ∈ l, E a x) → E a (tree o dup dd n l j).1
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
theorem Rc.lift {l} (m : l ∈ lifts us) (q : unlift o P a [l] = some b) : Rc o P us D Sg Sr K b t → Rc o P us D Sg Sr K a t :=
  .imp fun _ => .imp_left (.imp_right fun ⟨_, s, e⟩ => ⟨_, cons_subset.2 ⟨m, s⟩, (unlift_cons q).trans e⟩)
theorem El.lift {l} (m : l ∈ lifts us) (q : unlift o P a [l] = some b) (h : E b t) : E a t := by
  induction h with
  | z => exact .z | s m k => exact .s m k | ok m k => exact .ok m k | dr m k => exact .dr m k | sn g _ _ m p r => exact .sn g (p q) (r q) m
  | v n s e => exact .v n (cons_subset.2 ⟨m, s⟩) ((unlift_cons q).trans e)
  | bw n _ i => exact .bw n (i q) | wk n s _ i => exact .wk n s fun y z => i y z q | wr n h => exact .wr n (h.lift m q) | rc h => exact .rc (h.lift m q)
/-- K lies in K' + Sg -/
abbrev Le (Sg K K' : W → Prop) := ∀ w, K w → K' w ∨ Sg w
theorem Rch.mono (k : Le Sg K K') (h : Rch o D Sg Sr K a t) : Rch o D Sg Sr K' a t := by
  induction h with
  | root m s => exact .root m s | l g m _ i => exact .l g m i | r g m _ i => exact .r g m i | wk m _ i => exact .wk m i
  | bw m _ q i => exact .bw m i fun w z => (q w z).elim (k w) .inr
theorem OkT.mono {m au n l} (k : Le Sg K K') (h : OkT o d alg X D Sg Sr K m au n l) : OkT o d alg X D Sg Sr K' m au n l := by
  induction h with
  | start a b c => exact .start a b c | rch m h => exact .rch m (h.mono k) | la _ i => exact .la i
  | step _ a b c e f g h j i => exact .step i a b c e f (g.imp_right fun ⟨_, _, _, _, _, _, p, q, r, s⟩ => ⟨_, _, _, _, _, _, p, q, r, s.elim (k _) .inr⟩) h j
/-- El_K grows with K -/
theorem El.mono (h : E a t) : ∀ {K'}, Le Sg K K' → EK K' a t := by
  induction h with
  | z => exact fun _ => .z | v a b c => exact fun _ => .v a b c | s m q => exact fun k => .s m (q.mono k) | ok m q => exact fun k => .ok m (q.mono k) | dr m q => exact fun _ => .dr m q
  | sn g _ _ m p r => exact fun k => .sn g (p k) (r k) m
  | bw n _ i => exact fun k => .bw n (i fun w z => z.elim (fun z => (k w z).imp_left .inl) fun z => .inl (.inr z))
  | wk n s _ i => exact fun k => .wk n s fun y z => i y z k
  | wr n h => exact fun k => .wr n (h.imp fun _ => .imp_right (.mono k)) | rc h => exact fun k => .rc (h.imp fun _ => .imp_right (.mono k))
theorem El.any (h : E0 a t) : E a t := h.mono nofun
include c
theorem lift0 {l r} (s : l :: r ⊆ lifts us) (e : unlift o P (zero o) (l :: r) = some b) : False := by
  obtain ⟨y, m, q⟩ := mem_flatMap.1 (s (.head _))
  cases y with
  | n g rs w' =>
    obtain ⟨k, -, rfl⟩ := mem_map.1 q
    simp only [unlift, Option.ite_none_right_eq_some, Bool.and_eq_true, Par.ok, Lift, all_cons, c.on, Chk.ok, Bool.false_or] at e
    have r := eq_of_beq (a := zero o) e.1.2.1
    exact c.nc.nz _ (c.sub _ m (.head _)) (r.trans (anc_eq c ..)).symm
  | _ => cases q
theorem Rc.free : Rc o P us D Sg Sr K (zero o) t → Rc o P us D Sg Sr K a t := .imp fun _ => .imp_left fun h => .inl (by
  obtain h | ⟨_ | _, s, e⟩ := h
  · exact h
  · exact (Option.some.inj e).symm
  · exact (lift0 c s e).elim)
theorem El.free (h : E (zero o) t) : E a t := by
  generalize z : zero o = b at h
  induction h with
  | z => exact .z | s m q => exact .s m q | ok m q => exact .ok m q | dr m q => exact .dr m q | sn g _ _ m p r => exact .sn g (p z) (r z) m
  | bw n _ i => exact .bw n (i z) | wk n s _ i => exact .wk n s fun y q => i y q z | wr n h => exact .wr n (Rc.free c (z ▸ h)) | rc h => exact .rc (Rc.free c (z ▸ h))
  | @v _ _ x w ls n s e =>
    exfalso; subst z
    cases ls with
    | nil =>
      have r := c.lv n
      simp only [R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true, Par.ok, V, cons_append, all_cons, c.on, Chk.ok, Bool.false_or] at r
      have r := eq_of_beq (a := x.anc) r.2.1
      exact c.nc.nz _ (c.sub _ n (.tail _ (.tail _ (.head _)))) (((Option.some.inj e).trans (r.trans (anc_eq c ..))).symm)
    | cons l r => exact lift0 c s e
omit c in
/-- y extends the chain p by true words (or is reached) -/
def Ext (o : Ops W) (P : Par) (d : Nat) (alg : U) (X : Box W) (us : List (Step W)) (D : Cs W) (Sg Sr K : W → Prop) (a p y : W) : Prop :=
  (∃ l, y = (chain o p l).1 ∧ (chain o p l).2 ⊆ D ∧ ∀ z ∈ l, El o P d alg X us D Sg Sr K a z.1) ∨ Rc o P us D Sg Sr K a y
/-- a true word read as a call of D -/
theorem El.read {k ws} (m : (k, ws) ∈ D) (h : E a t) (e : t = o.H k ws) : Rc o P us D Sg Sr K a t ∨
    (∃ x w ls, (k, ws) = dvC o x ∧ .v x w ∈ us ∧ ls ⊆ lifts us ∧ unlift o P a ls = some x.anc) ∨ (∃ y w l, (k, ws) = dsC o y ∧ .s y w ∈ us ∧ OkT o d alg X D Sg Sr K (w.msg (val o) P y) w.au 0 l) ∨
    (∃ l r g, (k, ws) = (tg g, [l, r]) ∧ E a l ∧ E a r) ∨ (∃ n l m, (k, ws) = okC o n l m.1 m.2 ∧ OkT o d alg X D Sg Sr K (m : W × W).1 m.2 n l) ∨ (k = 1051 ∧ Sg t) ∨
    (∃ x e, (k, ws) = (1052, [x, e]) ∧ EK (add o D K e) a x) ∨ ∃ p y, (k, ws) = (1055, [p, y]) ∧ Ext o P d alg X us D Sg Sr K a p y := by
  have i := fun z n => c.nc.inj _ m z n
  cases h with
  | z => exact (c.nc.ne m e.symm).elim
  | rc h => exact .inl h
  | v n s q => exact .inr (.inl ⟨_, _, _, i _ (c.sub _ n (.tail _ (.head _))) e.symm, n, s, q⟩)
  | s n q => exact .inr (.inr (.inl ⟨_, _, _, i _ (c.sub _ n (.tail _ (.head _))) e.symm, n, q⟩))
  | sn g p q n => exact .inr (.inr (.inr (.inl ⟨_, _, g, i _ n e.symm, p, q⟩)))
  | ok n q => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, (_, _), i _ n e.symm, q⟩))))
  | dr n q => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨congrArg (·.1) (i _ n e.symm), q⟩)))))
  | bw n q => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, i _ n e.symm, q⟩))))))
  | wk n s q => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, i _ n e.symm, .inl ⟨_, rfl, s, q⟩⟩))))))
  | wr n q => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, i _ n e.symm, .inr q⟩))))))
set_option hygiene false in
/-- the cases of read whose tag fits; f: the call, q: its clause -/
macro "rd " h:term : tactic => `(tactic| (obtain ⟨_, f, q⟩ | ⟨_, _, _, f, q⟩ | ⟨_, _, _, f, q⟩ | ⟨_, _, _ | _, f, q⟩ | ⟨_, _, _, f, q⟩ | ⟨f, q⟩ | ⟨_, _, f, q⟩ | ⟨_, _, f, q⟩ := $h <;>
  first | cases (Prod.mk.inj f).1 | exact absurd f (by decide) | skip))
theorem El.open (g) (m : (tg g, [u, v]) ∈ D) (h : E a (o.H (tg g) [u, v])) : E a u ∧ E a v := by
  cases g <;> rd h.read c m rfl
  any_goals exact ⟨.rc ⟨_, f, .l _ m q⟩, .rc ⟨_, f, .r _ m q⟩⟩
  all_goals cases (Prod.mk.inj f).2; exact q
theorem El.unbw (m : (1052, [x, e]) ∈ D) (h : E a (WideDebts.bw o x e)) : EK (add o D K e) a x := by
  rd h.read c m rfl
  · exact .rc ⟨_, f, .bw m (q.mono fun _ z => .inl (.inl z)) fun _ z => .inl (.inr z)⟩
  · cases (Prod.mk.inj f).2; exact q
theorem El.unwk (m : (1055, [u, v]) ∈ D) (h : E a (WideDebts.wk o u v)) : Ext o P d alg X us D Sg Sr K a u v := by
  rd h.read c m rfl
  · exact .inr ⟨_, f, .wk m q⟩
  · cases (Prod.mk.inj f).2; exact q
theorem El.unok (nj : ChainCircuits.NumInj o) {n l g au} (m : okC o n l g au ∈ D) (h : E a (hc o (okC o n l g au))) : OkT o d alg X D Sg Sr K g au n l := by
  rd h.read c m rfl
  · exact .rch m q
  · simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at f
    obtain ⟨rfl, rfl, -⟩ := nj.pk f.1; obtain ⟨-, rfl, rfl⟩ := f; exact q
theorem ups_el : ∀ p (v : W), (ups o v p).2 ⊆ D → (∃ x ∈ (ups o v p).1, E a x) → E a v
  | [], _, _, h => by simpa [ups] using h
  | y :: p, v, s, ⟨x, m, h⟩ => by
    simp only [ups, cons_subset, mem_cons] at s m
    obtain rfl | m := m
    · exact h
    · have := ups_el p _ s.2 ⟨x, m, h⟩; have s := s.1
      unfold pair at this s; split at this <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at s
      exacts [(El.open c _ s this).2, (El.open c _ s this).1]
theorem slot_el {lax dd} {s : Slot W} (k : s.ok o lax dd u) (q : (ups o s.v s.p).2 ⊆ D) (h : E a u) : E a s.v := by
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
theorem Tru.read (m : (DomainTagNumber.it, [t, a]) ∈ D) (h : Tru o P d alg X us D Sg Sr (o.H DomainTagNumber.it [t, a])) : E0 a t := by
  obtain e | e | ⟨_, _, e, n, h⟩ := h
  · exact (c.nc.nz _ m e).elim
  · exact .rc ⟨a, .inr ⟨[], nil_subset _, rfl⟩, .root m e⟩
  · cases (c.nc.args m n e).2; exact h
theorem kid_el {g rs w q r} (m : .n g rs w ∈ us) (n : q ∈ w.kids) (s : q.calls o g ⊆ D) (k : q.ok o P g w r) (h : Tru o P d alg X us D Sg Sr r) : E0 w.x (q.val o g).1 := by
  simp only [Kid.ok, Kid.calls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset] at k s
  obtain ⟨⟨⟨⟨⟨rfl, k1⟩, k2⟩, -⟩, -⟩, k⟩ := k
  have h := h.read c s.1
  have h : E0 w.x q.t := by
    obtain e | e := k2
    · exact h.lift (mem_flatMap.2 ⟨_, m, mem_map_of_mem n⟩) (k1.resolve_left (by omega))
    · split at e
      exacts [El.free c (e ▸ h), e ▸ h]
  have s2 := s.2.2
  unfold Kid.val at s2 ⊢; split
  · exact h
  · rw [ite_eq_right ‹_›] at s2; exact tree_el _ _ _ s2 (forall_mem_map.2 (un_el c _ _ _ s.2.1 k fun _ => h))
omit c in
theorem getD_el {l : List β} {f : β → W} {i dd} (h : ∀ x ∈ l, E0 a (f x)) (y : E0 a (f dd)) : E0 a (f (l.getD i dd)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]?
  exacts [y, h _ (mem_of_getElem? e)]
theorem node_el {g rs w} (m : .n g rs w ∈ us) (k : w.ok o P g rs) (h : ∀ r ∈ rs, Tru o P d alg X us D Sg Sr r) : E0 w.x (w.t o g) := by
  have s := c.sub _ m
  simp only [Step.calls, Wit.calls, cons_append, cons_subset, append_subset, Wit.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s k
  obtain ⟨-, -, ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  obtain ⟨⟨⟨l1, l2⟩, k1⟩, k⟩ := k
  have ts : ∀ x ∈ w.ts o g, E0 w.x x := forall_mem_map.2 fun q n => by
    obtain ⟨i, l, rfl⟩ := getElem_of_mem n
    have z := getElem_mem (l := rs.zip w.kids) (n := i) (by rw [length_zip]; omega)
    rw [getElem_zip] at z
    exact kid_el c m n (fun _ y => s1 (mem_flatMap.2 ⟨_, n, y⟩)) (k1 _ z) (h _ (getElem_mem _))
  have wk : ∀ {x y}, w.walks o g x y → E0 w.x x → E0 w.x y → E0 w.x w.out := fun q => walk_el c _ _ _ _ s6 (Bool.and_eq_true_iff.1 q).2
  have top : (0 < g.walk ∧ g.slots = 0 → E0 w.x w.out) → E0 w.x (w.top o g).1 := fun z => by
    have : ∀ t : W × Cs W, (t = if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join) → t.2 ⊆ D → E0 w.x t.1 := by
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
    have sv : ∀ y ∈ w.sv, E0 w.x y.1 := forall_mem_map.2 fun q n =>
      slot_el c (k.1.2 q n) (fun _ y => s3 (mem_flatMap.2 ⟨_, n, y⟩)) (k.1.1.1 ▸ top fun z => absurd z.2 ‹_›)
    have k := k.2
    split
    · rw [ite_eq_left ‹_›] at k
      exact wk k (getD_el sv .z) (chain_el _ _ s4 (E_ite (getD_el sv .z) .z) fun y n => sv y (mem_of_mem_drop n))
    · rw [ite_eq_right ‹_›] at k; exact copies_el _ _ _ s5 (Bool.and_eq_true_iff.1 k).2 .z sv
theorem El.down (e : E a t) (h : Below o D u t) : E a u := by
  induction h with
  | refl => exact e | l g m _ ih => exact ih (e.open c g m).1 | r g m _ ih => exact ih (e.open c g m).2
theorem level_imp : ∀ l r j, Imp (E a) l r → (level o false false l j).2.2 ⊆ D → (level o false false r j).2.2 ⊆ D →
    Imp (E a) (level o false false l j).1 (level o false false r j).1 ∧ (level o false false l j).2.1 = (level o false false r j).2.1
  | [], [], _, _, _, _ => ⟨trivial, rfl⟩
  | [_], [_], _, h, _, _ => ⟨h, rfl⟩
  | _ :: _ :: l, _ :: _ :: r, j, h, p, q => by
    have i := level_imp l r j.tail h.2.2 (cons_subset.1 p).2 (cons_subset.1 q).2
    refine ⟨⟨?_, i.1⟩, i.2⟩; split
    exacts [fun e => have e := El.open c false (p (.head _)) e; .sn false (h.1 e.1) (h.2.1 e.2) (q (.head _)), h.1]
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
  | [_], _ :: _ :: _, _, h, _, _ | _ :: _ :: _, [_], _, h, _, _ => h.2.elim
theorem tree_imp : ∀ n l r j, Imp (E a) l r → (tree o false false n l j).2 ⊆ D → (tree o false false n r j).2 ⊆ D → E a (tree o false false n l j).1 → E a (tree o false false n r j).1
  | n + 1, _ :: _ :: _, _ :: _ :: _, j, h, p, q => by
    simp only [tree, append_subset] at p q ⊢
    have i := level_imp c _ _ j h p.1 q.1
    rw [← i.2] at q ⊢; exact tree_imp n _ _ _ i.1 p.2 q.2
  | 0, [], [], _, _, _, _ | _ + 1, [], [], _, _, _, _ => id
  | 0, _ :: _, _ :: _, _, h, _, _ | _ + 1, [_], [_], _, h, _, _ => h.1
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => h.elim
  | _ + 1, [_], _ :: _ :: _, _, h, _, _ | _ + 1, _ :: _ :: _, [_], _, h, _, _ => h.2.elim
theorem chain_iff : ∀ l (x : W), (chain o x l).2 ⊆ D → (E a (chain o x l).1 ↔ E a x ∧ ∀ y ∈ l, y.2 → E a y.1)
  | [], _, _ => by simp [chain]
  | (y, g) :: l, x, s => by
    simp only [chain, cons_subset, forall_mem_cons] at s ⊢; rw [chain_iff l _ s.2, ← and_assoc]
    cases g; simp
    exact and_congr_left' ⟨fun h => (El.open c true s.1 h).imp_right fun h _ => h, fun h => .sn true h.1 (h.2 rfl) s.1⟩
/-! debts -/
theorem Dr.nil {w} (h : Dr o D w (zero o)) : False := by
  generalize z : zero o = y at h
  cases h with | here m e => exact c.nc.nz _ m (e.symm.trans z.symm) | l m _ => exact c.nc.nz _ m z.symm | r m _ => exact c.nc.nz _ m z.symm
/-- dr of an sn output is the union -/
theorem Dr.split {w} (m : (tsn, [u, v]) ∈ D) (h : Dr o D w (sn o u v)) : Dr o D w u ∨ Dr o D w v := by
  generalize z : sn o u v = y at h
  cases h with
  | here n e => cases c.nc.inj _ m _ n (z.trans e)
  | l n h => cases c.nc.inj _ m _ n z; exact .inl h
  | r n h => cases c.nc.inj _ m _ n z; exact .inr h
theorem Dr.one {w ws} (m : (1051, ws) ∈ D) (h : Dr o D w (o.H 1051 ws)) : w = o.H 1051 ws := by
  generalize z : o.H 1051 ws = y at h
  cases h with | here => rfl | l n _ => cases c.nc.inj _ m _ n z | r n _ => cases c.nc.inj _ m _ n z
omit c in
/-- row words reached from a root in Sr count as paid (void if Sr is empty; needed for jn only) -/
def Shut (o : Ops W) (D : Cs W) (Sg Sr : W → Prop) : Prop := ∀ a ws, (1051, ws) ∈ D → Rch o D Sg Sr no a (o.H 1051 ws) → Sg (o.H 1051 ws)
/-- a true word owes nothing -/
theorem El.paid (s : Shut o D Sg Sr) {w} (k : Dr o D w t) (h : E0 a t) : Sg w := by
  induction k with
  | here m e => subst e; rd h.read c m rfl; exacts [s _ _ m q, q]
  | l m _ i => exact i (h.open c false m).1
  | r m _ i => exact i (h.open c false m).2
omit c in
/-- Holds: e' holds e -/
inductive Holds (o : Ops W) (D : Cs W) (e : W) : W → Prop
  | refl : Holds o D e e | l {p q} : (tsn, [p, q]) ∈ D → Holds o D e p → Holds o D e (sn o p q) | r {p q} : (tsn, [p, q]) ∈ D → Holds o D e q → Holds o D e (sn o p q)
omit c in
theorem Holds.dr {w} (h : Holds o D e u) (k : Dr o D w e) : Dr o D w u := by
  induction h with | refl => exact k | l m _ i => exact .l m i | r m _ i => exact .r m i
/-- a word opened from bw(x, e), at the top or inside a word already under u, is El at K + dr(u) if u holds e -/
theorem ruleW (m : (1052, [x, e]) ∈ D) (h : EK (add o D K u) a (WideDebts.bw o x e)) (k : Holds o D e u) : EK (add o D K u) a x :=
  (h.unbw c m).mono fun _ z => .inl (z.elim id fun z => .inr (k.dr z))
omit c in
/-- Pend: steps on pending words: split, join, drop 0, drop a popped word (Pp), reorder or add -/
inductive Pend (o : Ops W) (D : Cs W) (Pp : W → Prop) (e : W) : List W → Prop
  | start : Pend o D Pp e [e]
  | split {p q l} : (tsn, [p, q]) ∈ D → Pend o D Pp e (sn o p q :: l) → Pend o D Pp e (p :: q :: l)
  | join {p q l} : (tsn, [p, q]) ∈ D → Pend o D Pp e (p :: q :: l) → Pend o D Pp e (sn o p q :: l)
  | drop {p l} : p = zero o ∨ Pp p → Pend o D Pp e (p :: l) → Pend o D Pp e l
  | sub {l r} : l ⊆ r → Pend o D Pp e l → Pend o D Pp e r
theorem Pend.dr {Pp l w} (s : ∀ p, Pp p → Dr o D w p → Sg w) (h : Pend o D Pp e l) (k : Dr o D w e) : Sg w ∨ ∃ p ∈ l, Dr o D w p := by
  induction h with
  | start => exact .inr ⟨_, .head _, k⟩
  | sub m _ i => exact i.imp_right fun ⟨p, q, r⟩ => ⟨p, m q, r⟩
  | split m _ i => exact i.imp_right (by simp only [exists_mem_cons_iff]; rintro (z | z); exacts [(z.split c m).imp_right .inl, .inr (.inr z)])
  | join m _ i => exact i.imp_right (by simp only [exists_mem_cons_iff]; rintro (z | z | z); exact .inl (.l m z); exacts [.inl (.r m z), .inr z])
  | drop z _ i =>
    simp only [exists_mem_cons_iff] at i
    obtain i | i | i := i
    · exact .inl i
    · exact .inl (z.elim (fun z => ((z ▸ i : Dr o D w (zero o)).nil c).elim) (s _ · i))
    · exact .inr i
/-- what is left is held by u, or nothing is left and x is bare -/
theorem ruleP {Pp l} (s : ∀ w p, Pp p → Dr o D w p → Sg w) (m : (1052, [x, e]) ∈ D) (h : E a (WideDebts.bw o x e)) (k : Pend o D Pp e l) :
    ((1052, [x, u]) ∈ D → (∀ p ∈ l, Holds o D p u) → E a (WideDebts.bw o x u)) ∧ (l = [] → E a x) :=
  ⟨fun n q => .bw n ((h.unbw c m).mono fun w z => z.elim (fun z => .inl (.inl z)) fun z => (k.dr c (s w) z).symm.imp_left fun ⟨p, i, j⟩ => .inr ((q p i).dr j)),
    fun q => (h.unbw c m).mono fun w z => z.elim .inl fun z => .inr ((k.dr c (s w) z).resolve_right (by simp [q]))⟩
end LedgerRules.RecursiveRows.WideDebts
