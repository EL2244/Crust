import LedgerRules.LeakUnfolding
/-! Generic lemmas: relations as frames, matched documents, and the bridges to StaticEq and SameLeak. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Exact
open LedgerRules.AllowedLeakage LedgerRules.Priv LedgerRules.Priv.TallyMatch LedgerRules.Exact.LeakUnfold
section
variable {ι κ : Type} {f g : ι → Term} {f' g' : κ → Term}
theorem rc_map (h : ∀ y, Rel f g (f' y) (g' y)) : ∀ r : Rc κ,
    ∃ q : Rc ι, (r.nv → q.nv) ∧ q.ev f = r.ev f' ∧ q.ev g = r.ev g' := by
  intro r
  induction r with
  | v y => obtain ⟨p, a, b⟩ := h y; exact ⟨p, fun n => n.elim, a, b⟩
  | num k => exact ⟨.num k, id, rfl, rfl⟩
  | adv k => exact ⟨.adv k, id, rfl, rfl⟩
  | nil => exact ⟨.nil, id, rfl, rfl⟩
  | cons a b iha ihb =>
    obtain ⟨p, _, p1, p2⟩ := iha; obtain ⟨q, _, q1, q2⟩ := ihb
    exact ⟨.cons p q, id, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
  | h t a ih => obtain ⟨p, _, p1, p2⟩ := ih; exact ⟨.h t p, id, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
theorem rel_of (h : ∀ y, Rel f g (f' y) (g' y)) {t u} : Rel f' g' t u → Rel f g t u :=
  fun ⟨r, a, b⟩ => let ⟨q, _, c, d⟩ := rc_map h r; ⟨q, c.trans a, d.trans b⟩
theorem blt_of (h : ∀ y, Rel f g (f' y) (g' y)) {t u} : Blt f' g' t u → Blt f g t u :=
  fun ⟨r, n, a, b⟩ => let ⟨q, m, c, d⟩ := rc_map h r; ⟨q, m n, c.trans a, d.trans b⟩
theorem opq_of (h : ∀ y, ∃ r : Rc ι, r.ev f = f' y) {t} (o : Opq f t) : Opq f' t := fun r n e =>
  let ⟨q, m, c, _⟩ := rc_map (g := f) (g' := f') (fun y => let ⟨p, a⟩ := h y; ⟨p, a, a⟩) r; o q (m n) (c.trans e)
theorem sec_of (h : ∀ y, ∃ r : Rc ι, r.ev f = f' y) {t} (o : Sec f t) : Sec f' t := fun r e =>
  let ⟨q, _, c, _⟩ := rc_map (g := f) (g' := f') (fun y => let ⟨p, a⟩ := h y; ⟨p, a, a⟩) r; o q (c.trans e)
end
section
variable {M N : T → T → Prop} {t u : T}
theorem H_eq : AllowedLeakage.SymbolicName.H = H := rfl
theorem rel_base (h : M t u) : RelM M t u := ⟨.v ⟨(t, u), h⟩, rfl, rfl⟩
theorem RelM.of (h : ∀ t u, M t u → RelM N t u) : RelM M t u → RelM N t u := rel_of fun y => h _ _ y.2
theorem BltM.of (h : ∀ t u, M t u → RelM N t u) : BltM M t u → BltM N t u := blt_of fun y => h _ _ y.2
theorem RelM.mono (h : ∀ t u, M t u → N t u) : RelM M t u → RelM N t u := RelM.of fun _ _ m => rel_base (h _ _ m)
theorem BltM.mono (h : ∀ t u, M t u → N t u) : BltM M t u → BltM N t u := BltM.of fun _ _ m => rel_base (h _ _ m)
theorem BltM.rel (h : BltM M t u) : RelM M t u := Blt.rel h
theorem RelM.swap (h : ∀ t u, M t u → N u t) : RelM M t u → RelM N u t := fun ⟨r, a, b⟩ =>
  rel_of (f' := rt M) (g' := lf M) (fun y => rel_base (h _ _ y.2)) ⟨r, b, a⟩
theorem BltM.swap (h : ∀ t u, M t u → N u t) : BltM M t u → BltM N u t := fun ⟨r, n, a, b⟩ =>
  blt_of (f' := rt M) (g' := lf M) (fun y => rel_base (h _ _ y.2)) ⟨r, n, b, a⟩
theorem RelM.flip : RelM M t u → RelM (flip M) u t := RelM.swap fun _ _ m => m
theorem BltM.flip : BltM M t u → BltM (flip M) u t := BltM.swap fun _ _ m => m
theorem relM_num (k : Int) : RelM M (.num k) (.num k) := ⟨.num k, rfl, rfl⟩
theorem relM_adv (k : Nat) : RelM M (.adv k) (.adv k) := ⟨.adv k, rfl, rfl⟩
theorem bltM_H (g : Nat) {xs ys} (h : Priv.All2 (RelM M) xs ys) : BltM M (H g xs) (H g ys) := blt_H g h
theorem relM_H (g : Nat) {xs ys} (h : Priv.All2 (RelM M) xs ys) : RelM M (H g xs) (H g ys) := (bltM_H g h).rel
/-- fewer words on the left keep opaque and secret words so -/
theorem opq_mono (h : ∀ t u, M t u → ∃ u', RelM N t u') : Opq (lf N) t → Opq (lf M) t :=
  opq_of fun y => let ⟨_, r, a, _⟩ := h _ _ y.2; ⟨r, a⟩
theorem sec_mono (h : ∀ t u, M t u → ∃ u', RelM N t u') : Sec (lf N) t → Sec (lf M) t :=
  sec_of fun y => let ⟨_, r, a, _⟩ := h _ _ y.2; ⟨r, a⟩
theorem opq_le (h : ∀ t u, M t u → N t u) : Opq (lf N) t → Opq (lf M) t := opq_mono fun _ _ m => ⟨_, rel_base (h _ _ m)⟩
theorem sec_le (h : ∀ t u, M t u → N t u) : Sec (lf N) t → Sec (lf M) t := sec_mono fun _ _ m => ⟨_, rel_base (h _ _ m)⟩
theorem RelM.not_sec (h : RelM M t u) : ¬Sec (lf M) t := fun s => let ⟨r, a, _⟩ := h; s r a
theorem BltM.not_opq (h : BltM M t u) : ¬Opq (lf M) t := fun s => let ⟨r, n, a, _⟩ := h; s r n a
theorem rel_of_not_sec (h : ¬Sec (lf M) t) : ∃ u, RelM M t u :=
  Classical.byContradiction fun n => h fun r e => n ⟨_, r, e, rfl⟩
theorem blt_of_not_opq (h : ¬Opq (lf M) t) : ∃ u, BltM M t u :=
  Classical.byContradiction fun n => h fun r v e => n ⟨_, r, v, e, rfl⟩
theorem sec_M (o : Opq (lf M) t) (n : ∀ a b, M a b → a ≠ t) : Sec (lf M) t := o.sec fun x => n _ _ x.2
theorem words_M (h : ∀ a b u, ¬M (.cons a b) u) : Words (lf M) := fun x a b e => h a b x.1.2 (e ▸ x.2)
theorem Half.fn (h : Half M) {u'} (a : RelM M t u) (b : RelM M t u') : u = u' := by
  obtain ⟨r, r1, rfl⟩ := a; obtain ⟨s, s1, rfl⟩ := b
  exact half (fun x => h.1 _ _ x.2) (fun x y o e => h.2 _ _ _ o x.2 (show M x.1.1 y.1.2 from (show x.1.1 = y.1.1 from e) ▸ y.2)) t r s r1 s1
theorem se_of_halves' (k : ∀ t u, M t u → N u t) (h1 : Half M) (h2 : Half N) : SEM M := fun r s =>
  ⟨fun e => h1.fn ⟨r, rfl, rfl⟩ ⟨s, e.symm, rfl⟩, fun e => h2.fn (RelM.swap k ⟨r, rfl, rfl⟩) (RelM.swap k ⟨s, rfl, e.symm⟩)⟩
theorem se_of_halves (h1 : Half M) (h2 : Half (flip M)) : SEM M := se_of_halves' (fun _ _ m => m) h1 h2
theorem SEM.bij (E : SEM M) {t' u'} (a : RelM M t u) (b : RelM M t' u') : t = t' ↔ u = u' := by
  obtain ⟨r, rfl, rfl⟩ := a; obtain ⟨s, rfl, rfl⟩ := b; exact E r s
theorem SEM.of (E : SEM N) (h : ∀ t u, M t u → RelM N t u) : SEM M := SE.mono E fun y => h _ _ y.2
theorem SEM.swap (E : SEM N) (h : ∀ t u, M t u → N u t) : SEM M := fun r s =>
  (E.bij (RelM.swap h ⟨r, rfl, rfl⟩) (RelM.swap h ⟨s, rfl, rfl⟩)).symm
theorem SEM.flip (E : SEM M) : SEM (flip M) := E.swap fun _ _ m => m
end

section
variable {α β γ δ : Type} {R S : α → β → Prop}
theorem all2_map {f : γ → α} {g : δ → β} {l m} (h : Priv.All2 (fun a b => R (f a) (g b)) l m) : Priv.All2 R (l.map f) (m.map g) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem all2_len {l m} (h : Priv.All2 R l m) : l.length = m.length := by induction h <;> simp [*]
theorem all2_refl {R : α → α → Prop} : ∀ {l}, (∀ a ∈ l, R a a) → Priv.All2 R l l
  | [], _ => .nil | a :: l, h => .cons (h a (by simp)) (all2_refl fun b m => h b (by simp [m]))
theorem all2_perm {l l'} (p : l.Perm l') : ∀ {m}, Priv.All2 R l m → ∃ m', m.Perm m' ∧ Priv.All2 R l' m' := by
  induction p with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons a _ ih => intro m h; cases h with | cons x y => obtain ⟨k, u, v⟩ := ih y; exact ⟨_ :: k, u.cons _, .cons x v⟩
  | swap a b l => intro m h; cases h with | cons x y => cases y with | cons y z => exact ⟨_, .swap _ _ _, .cons y (.cons x z)⟩
  | trans _ _ p q => intro m h; obtain ⟨k, u, v⟩ := p h; obtain ⟨n, w, z⟩ := q v; exact ⟨n, u.trans w, z⟩
theorem LeakUnfold.Bag2.of_all2 {l m} (h : Priv.All2 R l m) : Bag2 R l m := ⟨_, .refl _, h⟩
theorem LeakUnfold.Bag2.nil : Bag2 R [] [] := .of_all2 .nil
theorem LeakUnfold.Bag2.cons {a b l m} (p : R a b) (h : Bag2 R l m) : Bag2 R (a :: l) (b :: m) := let ⟨k, u, v⟩ := h; ⟨b :: k, u.cons _, .cons p v⟩
theorem LeakUnfold.Bag2.symm {l m} (h : Bag2 R l m) : Bag2 (flip R) m l :=
  let ⟨_, u, v⟩ := h; let ⟨k, p, q⟩ := all2_perm u (LeakUnfold.PairwiseAll.flip v); ⟨k, p.symm, q⟩
theorem LeakUnfold.Bag2.perm {l m l' m'} (h : Bag2 R l m) (p : l.Perm l') (q : m.Perm m') : Bag2 R l' m' :=
  let ⟨_, u, v⟩ := h; let ⟨k, a, b⟩ := all2_perm p v; ⟨k, a.symm.trans (u.trans q), b⟩
theorem LeakUnfold.Bag2.len {l m} (h : Bag2 R l m) : l.length = m.length := let ⟨_, u, v⟩ := h; (all2_len v).trans u.length_eq
theorem LeakUnfold.Bag2.app {l m l' m'} (h : Bag2 R l m) (k : Bag2 R l' m') : Bag2 R (l ++ l') (m ++ m') :=
  let ⟨_, u, v⟩ := h; let ⟨_, p, q⟩ := k; ⟨_, u.append p, LeakUnfold.PairwiseAll.app v q⟩
theorem LeakUnfold.Bag2.map {f : γ → α} {g : δ → β} {l m} (h : Bag2 (fun a b => R (f a) (g b)) l m) : Bag2 R (l.map f) (m.map g) :=
  let ⟨_, u, v⟩ := h; ⟨_, u.map g, all2_map v⟩
theorem LeakUnfold.Bag2.unmap {f : γ → α} {g : δ → β} {l m} (h : Bag2 R (List.map f l) (List.map g m)) : Bag2 (fun a b => R (f a) (g b)) l m := by
  obtain ⟨k, p, q⟩ := h; obtain ⟨n, u, rfl⟩ := perm_unmap p.symm m rfl; exact ⟨n, u.symm, LeakUnfold.PairwiseAll.unmap q⟩
theorem LeakUnfold.Bag2.flatMap {f : γ → List α} {g : δ → List β} {l m} (h : Bag2 (fun a b => Bag2 R (f a) (g b)) l m) : Bag2 R (l.flatMap f) (m.flatMap g) := by
  obtain ⟨k, u, v⟩ := h
  refine Bag2.perm ?_ (.refl _) (u.flatMap_right g); clear u
  induction v with | nil => exact .nil | cons p _ ih => simp only [List.flatMap_cons]; exact p.app ih
theorem LeakUnfold.Bag2.filter {p q l m} (h : Bag2 R l m) (k : ∀ a b, R a b → p a = q b) : Bag2 R (l.filter p) (m.filter q) :=
  let ⟨_, u, v⟩ := h; ⟨_, u.filter q, LeakUnfold.PairwiseAll.filter v k⟩
theorem all2_filterMap {U : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ} {l m} (h : Priv.All2 R l m)
    (k : ∀ a ∈ l, ∀ b ∈ m, R a b → (f a = none ∧ g b = none) ∨ ∃ x y, f a = some x ∧ g b = some y ∧ U x y) : Priv.All2 U (l.filterMap f) (m.filterMap g) := by
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    have := ih fun a s b t => k a (by simp [s]) b (by simp [t])
    rcases k _ (by simp) _ (by simp) p with ⟨x, y⟩ | ⟨_, _, x, y, z⟩ <;> simp only [List.filterMap_cons, x, y]
    · exact this
    · exact .cons z this
theorem LeakUnfold.Bag2.filterMap {U : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ} {l m} (h : Bag2 R l m)
    (k : ∀ a ∈ l, ∀ b ∈ m, R a b → (f a = none ∧ g b = none) ∨ ∃ x y, f a = some x ∧ g b = some y ∧ U x y) : Bag2 U (l.filterMap f) (m.filterMap g) :=
  let ⟨_, u, v⟩ := h; ⟨_, u.filterMap g, all2_filterMap v fun a s b t => k a s b (u.mem_iff.1 t)⟩
theorem bag2_of_bij (B : Bij R) : ∀ {l : List α} {m : List β}, l.Nodup → m.Nodup → (∀ a ∈ l, ∃ b ∈ m, R a b) → (∀ b ∈ m, ∃ a ∈ l, R a b) → Bag2 R l m
  | [], [], _, _, _, _ => .nil
  | [], b :: _, _, _, _, q => by obtain ⟨a, s, _⟩ := q b (by simp); cases s
  | a :: l, m, n, n', p, q => by
    obtain ⟨b, s, r⟩ := p a (by simp)
    obtain ⟨x, y, rfl⟩ := List.append_of_mem s
    have nb := (List.perm_middle.nodup_iff.1 n'); rw [List.nodup_cons] at nb n
    refine (Bag2.cons r (bag2_of_bij B n.2 nb.2 (fun c k => ?_) fun d k => ?_)).perm (.refl _) List.perm_middle.symm
    · obtain ⟨d, v, w⟩ := p c (by simp [k])
      rcases List.mem_cons.1 (List.perm_middle.mem_iff.1 v) with rfl | v
      · exact absurd ((B _ _ _ _ r w).2 rfl ▸ k) n.1
      · exact ⟨d, v, w⟩
    · obtain ⟨c, v, w⟩ := q d (List.perm_middle.mem_iff.2 (by simp only [List.mem_cons]; exact .inr k))
      rcases List.mem_cons.1 v with rfl | v
      · exact absurd ((B _ _ _ _ r w).1 rfl ▸ k) nb.1
      · exact ⟨c, v, w⟩
end

section
variable {α β γ δ : Type} {R S : α → β → Prop}
theorem DQ.dm {d d'} (h : DQ R d d') : DM R d d' := by
  induction h with
  | w h => exact .w h | n k => exact .n k | nil => exact .nil
  | cons _ _ p q => exact .cons p q
  | bag _ u p => exact .set (by simp) p (by simpa using u)
@[simp] theorem nq_w_n {x} {k} : ¬DQ R (.w x) (.n k) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_w_nil {x}  : ¬DQ R (.w x) .nil := fun h => by have := h.dm; simp at this
@[simp] theorem nq_w_cons {x} {a b} : ¬DQ R (.w x) (.cons a b) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_w_set {x} {d} : ¬DQ R (.w x) (.set d) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_n_w {k} {x} : ¬DQ R (.n k) (.w x) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_n_nil {k}  : ¬DQ R (.n k) .nil := fun h => by have := h.dm; simp at this
@[simp] theorem nq_n_cons {k} {a b} : ¬DQ R (.n k) (.cons a b) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_n_set {k} {d} : ¬DQ R (.n k) (.set d) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_nil_w  {x} : ¬DQ R .nil (.w x) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_nil_n  {k} : ¬DQ R .nil (.n k) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_nil_cons  {a b} : ¬DQ R .nil (.cons a b) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_nil_set  {d} : ¬DQ R .nil (.set d) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_cons_w {a b} {x} : ¬DQ R (.cons a b) (.w x) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_cons_n {a b} {k} : ¬DQ R (.cons a b) (.n k) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_cons_nil {a b}  : ¬DQ R (.cons a b) .nil := fun h => by have := h.dm; simp at this
@[simp] theorem nq_cons_set {a b} {d} : ¬DQ R (.cons a b) (.set d) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_set_w {d} {x} : ¬DQ R (.set d) (.w x) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_set_n {d} {k} : ¬DQ R (.set d) (.n k) := fun h => by have := h.dm; simp at this
@[simp] theorem nq_set_nil {d}  : ¬DQ R (.set d) .nil := fun h => by have := h.dm; simp at this
@[simp] theorem nq_set_cons {d} {a b} : ¬DQ R (.set d) (.cons a b) := fun h => by have := h.dm; simp at this
theorem list_inj {l m : List (Doc α)} (h : Doc.list l = Doc.list m) : l = m := by rw [← elems_list l, h, elems_list]
@[simp] theorem dq_w {x y} : DQ R (.w x) (.w y) ↔ R x y := ⟨fun h => by simpa using h.dm, .w⟩
@[simp] theorem dq_n {x y} : DQ R (.n x) (.n y) ↔ x = y := ⟨fun h => by simpa using h.dm, fun h => h ▸ .n _⟩
@[simp] theorem dq_nil : DQ R .nil .nil := .nil
theorem dq_inv {d d'} (h : DQ R d d') : (∀ a b, d = .cons a b → ∃ a' b', d' = .cons a' b' ∧ DQ R a a' ∧ DQ R b b') ∧
    ∀ e, d = .set e → ∃ l k m, e = .list l ∧ d' = .bag m ∧ DQ R (.list l) (.list k) ∧ k.Perm m := by
  cases h with
  | cons p q => exact ⟨fun _ _ e => by injection e with x y; subst x y; exact ⟨_, _, rfl, p, q⟩, nofun⟩
  | bag p q => exact ⟨nofun, fun _ e => by injection e with x; exact ⟨_, _, _, x.symm, rfl, p, q⟩⟩
  | _ => exact ⟨nofun, nofun⟩
@[simp] theorem dq_cons {a b a' b'} : DQ R (.cons a b) (.cons a' b') ↔ DQ R a a' ∧ DQ R b b' :=
  ⟨fun h => by obtain ⟨_, _, e, p⟩ := (dq_inv h).1 _ _ rfl; injection e with x y; subst x y; exact p, fun h => .cons h.1 h.2⟩
theorem dq_list : ∀ {xs ys}, DQ R (.list xs) (.list ys) ↔ Priv.All2 (DQ R) xs ys
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ | _ :: _, [] => ⟨fun h => by simp [Doc.list] at h, nofun⟩
  | _ :: _, _ :: _ => by
    simp only [Doc.list, dq_cons, dq_list]; exact ⟨fun h => .cons h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
theorem dq_bag {xs ys} : DQ R (.bag xs) (.bag ys) ↔ Bag2 (DQ R) xs ys :=
  ⟨fun h => by
    obtain ⟨l, k, m, e, e', p, q⟩ := (dq_inv h).2 _ rfl
    injection e' with e'; rw [list_inj e, list_inj e']; exact ⟨k, q, dq_list.1 p⟩, fun ⟨_, p, q⟩ => .bag (dq_list.2 q) p⟩
theorem dq_tup {g g' xs ys} : DQ R (.tup g xs) (.tup g' ys) ↔ g = g' ∧ Priv.All2 (DQ R) xs ys := by
  simp only [Doc.tup, dq_cons, dq_n, dq_list, Int.natCast_inj]
theorem dq_list_map {f : γ → Doc α} {g : δ → Doc β} {l m} : DQ R (.list (List.map f l)) (.list (List.map g m)) ↔ Priv.All2 (fun a b => DQ R (f a) (g b)) l m :=
  dq_list.trans ⟨LeakUnfold.PairwiseAll.unmap, all2_map⟩
theorem dq_bag_map {f : γ → Doc α} {g : δ → Doc β} {l m} : DQ R (.bag (List.map f l)) (.bag (List.map g m)) ↔ Bag2 (fun a b => DQ R (f a) (g b)) l m :=
  dq_bag.trans ⟨Bag2.unmap, Bag2.map⟩
theorem dq_ws {xs ys} : DQ R (.ws xs) (.ws ys) ↔ Priv.All2 R xs ys := by simp only [Doc.ws, dq_list_map, dq_w]
theorem dm_ws {xs ys} (h : DM R (.ws xs) (.ws ys)) : Priv.All2 R xs ys := by simpa only [dm_w] using LeakUnfold.PairwiseAll.unmap (dm_list h)
theorem DQ.mono {d d'} (h : DQ R d d') (k : ∀ a ∈ d.words, ∀ b ∈ d'.words, R a b → S a b) : DQ S d d' := by
  induction h with
  | w h => exact .w (k _ (by simp [Doc.words]) _ (by simp [Doc.words]) h)
  | n _ => exact .n _ | nil => exact .nil
  | cons _ _ p q =>
    exact .cons (p fun a s b t => k a (by simp [Doc.words, s]) b (by simp [Doc.words, t]))
      (q fun a s b t => k a (by simp [Doc.words, s]) b (by simp [Doc.words, t]))
  | bag _ u p =>
    exact .bag (p fun a s b t => k a s b (by
      obtain ⟨x, v, w⟩ := mem_words_list.1 t; exact mem_words_list.2 ⟨x, u.mem_iff.1 v, w⟩)) u
theorem DQ.symm {d d'} (h : DQ R d d') : DQ (flip R) d' d := by
  induction h with
  | w h => exact .w h | n k => exact .n k | nil => exact .nil
  | cons _ _ p q => exact .cons p q
  | bag _ u p => exact dq_bag.2 ((Bag2.of_all2 (dq_list.1 p)).perm u (.refl _))
theorem DQ.words {d d'} (h : DQ R d d') : Bag2 R d.words d'.words := by
  induction h with
  | w h => exact .cons h .nil | n k => exact .nil | nil => exact .nil
  | cons _ _ p q => exact p.app q
  | bag _ u p => simp only [Doc.bag, Doc.words, Doc.list_words] at p ⊢; exact p.perm (.refl _) (u.flatMap_right _)
theorem items_list (f : α → Obs γ) : ∀ l : List (Doc α), (Doc.list l).items f = l.map (·.toObs f)
  | [] => by simp [Doc.list, Doc.items] | a :: l => by simp [Doc.list, Doc.items, items_list f l]
theorem alL_iff : ∀ {xs : List (Obs α)} {ys : List (Obs β)}, Obs.AlL R xs ys ↔ Priv.All2 (Obs.Al R) xs ys
  | [], _ => by simp only [Obs.AlL]; exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | _ :: _, _ => by
    simp only [Obs.AlL, alL_iff]; exact ⟨fun ⟨_, _, e, p, q⟩ => e ▸ .cons p q, fun h => by cases h; exact ⟨_, _, rfl, ‹_›, ‹_›⟩⟩
/-- the left document in the order of the right one -/
theorem dq_al {d d'} (h : DQ R d d') : (∃ u, Obs.Shuf (d.toObs .word) u ∧ Obs.Al R u (d'.toObs .word)) ∧
    ∃ us, Obs.ShufL (d.items .word) us ∧ Obs.AlL R us (d'.items .word) := by
  induction h with
  | w h => exact ⟨⟨_, .refl _, by simp [Doc.toObs, Obs.Al, h]⟩, _, .refl _, by simp [Doc.items, Obs.Al, Obs.AlL, h]⟩
  | n k => exact ⟨⟨_, .refl _, by simp [Doc.toObs, Obs.Al]⟩, _, .refl _, by simp [Doc.items, Obs.Al, Obs.AlL]⟩
  | nil => exact ⟨⟨_, .refl _, by simp [Doc.toObs, Obs.Al, Obs.AlL]⟩, _, .refl _, by simp [Doc.items, Obs.AlL]⟩
  | cons _ _ p q =>
    obtain ⟨u, a, b⟩ := p.1; obtain ⟨us, c, e⟩ := q.2
    have k := alL_iff.2 (.cons b (alL_iff.1 e))
    exact ⟨⟨.tup 0 (u :: us), by simp only [Doc.toObs]; exact .tup _ (.cons a c), by simp only [Doc.toObs, Obs.Al]; exact ⟨_, rfl, k⟩⟩,
      u :: us, by simp only [Doc.items]; exact .cons a c, by simp only [Doc.items]; exact k⟩
  | @bag l k m _ v p =>
    obtain ⟨us, c, e⟩ := p.2
    rw [items_list _ k, alL_iff] at e
    obtain ⟨ws, x, y⟩ := all2_perm (v.map _) (LeakUnfold.PairwiseAll.flip e)
    obtain ⟨zs, z1, z2⟩ := Obs.ShufL.perm_right x c
    have s : Obs.Shuf (.set ((Doc.list l).items .word)) (.set ws) := .set z1 z2
    have t : Obs.Al R (.set ws) (.set ((Doc.list m).items .word)) := by
      simp only [Obs.Al]; exact ⟨_, rfl, by rw [items_list, alL_iff]; exact LeakUnfold.PairwiseAll.flip y⟩
    exact ⟨⟨_, by simpa only [Doc.bag, Doc.toObs] using s, by simpa only [Doc.bag, Doc.toObs] using t⟩, [.tup 1 [.set ws]],
      by simp only [Doc.bag, Doc.items]; exact .cons (.tup _ (.cons s .nil)) .nil,
      by simp only [Doc.bag, Doc.items, alL_iff]; exact .cons (by rw [Obs.Al]; exact ⟨_, rfl, alL_iff.2 (.cons t .nil)⟩) .nil⟩
end
section
variable {M : T → T → Prop}
mutual
theorem rcp_rel {φ ψ} (h : LedgerRules.All2 (RelM M) φ ψ) : ∀ r : Rcp, RelM M (r.eval φ) (r.eval ψ)
  | .var i => by
    simp only [Rcp.eval]
    cases e : φ[i]? with
    | none => rw [List.getElem?_eq_none_iff, h.length, ← List.getElem?_eq_none_iff] at e; rw [e]; exact relM_num 0
    | some a => obtain ⟨b, p, q⟩ := h.get i a e; rw [p]; exact q
  | .num k => by simp only [Rcp.eval]; exact relM_num k
  | .adv k => by simp only [Rcp.eval]; exact relM_adv k
  | .H g rs => by simp only [Rcp.eval]; exact relM_H g (rcp_relL h rs)
theorem rcp_relL {φ ψ} (h : LedgerRules.All2 (RelM M) φ ψ) : ∀ rs : List Rcp, Priv.All2 (RelM M) (Rcp.evalL φ rs) (Rcp.evalL ψ rs)
  | [] => by simp only [Rcp.evalL]; exact .nil
  | r :: rs => by simp only [Rcp.evalL]; exact .cons (rcp_rel h r) (rcp_relL h rs)
end
theorem static_of_dq {v v'} (E : SEM M) (h : DQ (RelM M) (.list v) (.list v')) : StaticEq v v' := by
  obtain ⟨u, s, a⟩ := (dq_al h).1
  rw [Obs.al_iff] at a
  exact ⟨u, s, a.1, a.2.length, fun r s => E.bij (rcp_rel a.2 r) (rcp_rel a.2 s)⟩
end

section
variable {α β γ : Type} {R : α → β → Prop}
def isL : Doc α → Bool | .nil => true | .cons _ b => isL b | _ => false
/-- every set is a bag of a list -/
def proper : Doc α → Bool | .cons a b => proper a && proper b | .set d => isL d && proper d | _ => true
@[simp] theorem isL_list : ∀ l : List (Doc α), isL (.list l) = true | [] => rfl | _ :: l => isL_list l
theorem list_elems : ∀ {d : Doc α}, isL d = true → .list (elems d) = d
  | .nil, _ => rfl | .cons a b, h => by simp only [elems, Doc.list, list_elems (d := b) h]
@[simp] theorem proper_list : ∀ l : List (Doc α), proper (.list l) = l.all proper
  | [] => rfl | _ :: l => by simp [Doc.list, proper, proper_list l]
@[simp] theorem proper_bag (l : List (Doc α)) : proper (.bag l) = l.all proper := by simp [Doc.bag, proper]
@[simp] theorem proper_tup (g) (l : List (Doc α)) : proper (.tup g l) = l.all proper := by simp [Doc.tup, proper]
@[simp] theorem proper_ws (l : List α) : proper (.ws l) = true := by simp [Doc.ws, proper]
theorem DQ.proper {d d'} (h : DQ R d d') : proper d = true ∧ proper d' = true := by
  induction h with
  | cons _ _ p q => simp [Exact.proper, p, q]
  | bag _ u p => simp only [proper_list, proper_bag] at p ⊢; exact ⟨p.1, u.all_eq ▸ p.2⟩
  | _ => simp [Exact.proper]
theorem dq_of_dm {d d'} (h : DM R d d') : proper d = true → proper d' = true → DQ R d d' := by
  induction h with
  | w h => exact fun _ _ => .w h | n k => exact fun _ _ => .n k | nil => exact fun _ _ => .nil
  | cons _ _ p q => simp only [proper, Bool.and_eq_true]; exact fun a b => .cons (p a.1 b.1) (q a.2 b.2)
  | set u _ v p =>
    simp only [proper, Bool.and_eq_true]; intro a b
    have a' := a.2; have b' := b.2; rw [← list_elems a.1, proper_list] at a'; rw [← list_elems b.1, proper_list] at b'
    rw [← list_elems a.1, ← list_elems b.1]
    exact dq_bag.2 ((Bag2.of_all2 (dq_list.1 (p (by rw [proper_list, ← u.all_eq]; exact a') (by rw [proper_list, v.all_eq]; exact b')))).perm u.symm v)
theorem DQ.comp {S : β → γ → Prop} {a b c} (h : DQ R a b) (k : DQ S b c) : DQ (fun x z => ∃ y, R x y ∧ S y z) a c :=
  dq_of_dm (h.dm.comp k.dm) h.proper.1 k.proper.2
mutual
theorem al_map (F : α → β) : ∀ (u : Obs α) {y}, Obs.Al (fun a b => F a = b) u y → u.bind (fun a => .word (F a)) = y
  | .num _, _, h => by simp only [Obs.Al] at h; simp [Obs.bind, h]
  | .word _, _, h => by simp only [Obs.Al] at h; obtain ⟨_, rfl, rfl⟩ := h; simp [Obs.bind]
  | .tup _ xs, _, h => by simp only [Obs.Al] at h; obtain ⟨_, rfl, h⟩ := h; simp [Obs.bind, alL_map F xs h]
  | .set xs, _, h => by simp only [Obs.Al] at h; obtain ⟨_, rfl, h⟩ := h; simp [Obs.bind, alL_map F xs h]
theorem alL_map (F : α → β) : ∀ (us : List (Obs α)) {ys}, Obs.AlL (fun a b => F a = b) us ys → Obs.bindL (fun a => .word (F a)) us = ys
  | [], _, h => by simp only [Obs.AlL] at h; simp [Obs.bindL, h]
  | u :: us, _, h => by simp only [Obs.AlL] at h; obtain ⟨_, _, rfl, p, q⟩ := h; simp [Obs.bindL, al_map F u p, alL_map F us q]
end
open Classical in
theorem iso_of_bij [Inhabited β] (B : Bij R) {d d'} (h : DQ R d d') : Obs.Iso (d.toObs .word) (d'.toObs .word) := by
  let F : α → β := fun a => if h : ∃ b, R a b then choose h else default
  have k : ∀ a b, R a b → F a = b := fun a b r => by
    have e : ∃ b, R a b := ⟨b, r⟩
    simp only [F, dif_pos e]; exact (B _ _ _ _ (choose_spec e) r).1 rfl
  obtain ⟨u, s, a⟩ := (dq_al (h.mono fun a _ b _ r => k a b r)).1
  refine ⟨F, fun a m b n e => ?_, al_map F u a ▸ Obs.Shuf.bind _ u s⟩
  rw [(Doc.toObs_words d).1] at m n
  obtain ⟨x, _, p⟩ := h.words.mem a m; obtain ⟨y, _, q⟩ := h.words.mem b n
  exact (B _ _ _ _ p q).2 (by rw [← k _ _ p, ← k _ _ q, e])
/-- the pairs of words at matched places -/
theorem dq_pairs {d d'} (h : DQ R d d') : ∃ ps : List (α × β), (ps.map (·.1)).Perm d.words ∧ (ps.map (·.2)).Perm d'.words ∧
    (∀ p ∈ ps, R p.1 p.2) ∧ DQ (fun a b => (a, b) ∈ ps) d d' := by
  induction h with
  | @w x y h => exact ⟨[(x, y)], .refl _, .refl _, by simpa using h, by simp⟩
  | n k => exact ⟨[], .refl _, .refl _, nofun, .n _⟩ | nil => exact ⟨[], .refl _, .refl _, nofun, .nil⟩
  | cons _ _ p q =>
    obtain ⟨l, a, b, c, d⟩ := p; obtain ⟨m, a', b', c', d'⟩ := q
    exact ⟨l ++ m, by simpa [Doc.words] using a.append a', by simpa [Doc.words] using b.append b',
      fun p k => (List.mem_append.1 k).elim (c p) (c' p), .cons (d.mono fun _ _ _ _ k => by simp [k]) (d'.mono fun _ _ _ _ k => by simp [k])⟩
  | bag _ u p =>
    obtain ⟨l, a, b, c, d⟩ := p
    refine ⟨l, a, b.trans ?_, c, .bag d u⟩
    simp only [Doc.bag, Doc.words, Doc.list_words]; exact u.flatMap_right _
theorem once_eq {f : γ → α} {P : α → Bool} : ∀ {l : List γ}, ((l.map f).filter P).Nodup → ∀ {x y}, x ∈ l → y ∈ l → P (f x) = true → f x = f y → x = y
  | z :: l, n, x, y, a, b, p, e => by
    have nl : ((l.map f).filter P).Nodup := n.sublist ((List.sublist_cons_self _ _).filter _)
    have no : ∀ w ∈ l, P (f z) = true → f z ≠ f w := fun w m q k => by
      simp only [List.map_cons, List.filter_cons, q, if_true, List.nodup_cons] at n
      exact n.1 (List.mem_filter.2 ⟨List.mem_map.2 ⟨w, m, k.symm⟩, q⟩)
    rcases List.mem_cons.1 a with a' | a' <;> rcases List.mem_cons.1 b with b' | b'
    · rw [a', b']
    · subst a'; exact absurd e (no _ b' p)
    · subst b'; exact absurd e.symm (no _ a' (e ▸ p))
    · exact once_eq nl a' b' p e
end
def isF : Nm → Bool | .fresh _ => true | _ => false
theorem not_isF {s : Nm} (h : ∀ j, some s ≠ some (.fresh j)) : isF s = false := by cases s <;> simp_all [isF]
theorem rename_shape (f : Wd → Option Nm) : ∀ (d : D) (k : Nat), isL (rename f d k).1 = isL d ∧ proper (rename f d k).1 = proper d
  | .w x, k => by cases e : f x <;> simp [rename, e, isL, proper]
  | .n _, _ | .nil, _ => ⟨rfl, rfl⟩
  | .cons a b, k => by simp [rename, isL, proper, rename_shape f a, rename_shape f b]
  | .set d, k => by simp [rename, isL, proper, rename_shape f d]
theorem rename_fresh (f : Wd → Option Nm) : ∀ (d : D) (k : Nat), (∀ x ∈ d.words, ∀ j, f x ≠ some (.fresh j)) →
    ∃ n, (rename f d k).2 = k + n ∧ (rename f d k).1.words.filter isF = (List.range' k n).map .fresh
  | .w x, k, h => by
    cases e : f x with
    | none => exact ⟨1, by simp [rename, e, Doc.words, isF]⟩
    | some y => exact ⟨0, by have := h x (by simp [Doc.words]); cases y <;> simp_all [rename, Doc.words, isF]⟩
  | .n _, _, _ | .nil, _, _ => ⟨0, rfl, rfl⟩
  | .cons a b, k, h => by
    obtain ⟨n, p, q⟩ := rename_fresh f a k fun x m => h x (by simp [Doc.words, m])
    obtain ⟨m, r, s⟩ := rename_fresh f b (k + n) fun x m => h x (by simp [Doc.words, m])
    exact ⟨n + m, by simp only [rename, p, r, Nat.add_assoc], by simp only [rename, p, Doc.words, List.filter_append, q, s, ← List.map_append, List.range'_append_1]⟩
  | .set d, k, h => by simpa only [rename, Doc.words] using rename_fresh f d k h
theorem fresh_nodup {f : Wd → Option Nm} {d : D} (h : ∀ x ∈ d.words, ∀ j, f x ≠ some (.fresh j)) : ((rename f d 0).1.words.filter isF).Nodup := by
  obtain ⟨n, _, e⟩ := rename_fresh f d 0 h
  rw [e]; exact List.pairwise_map.2 (List.Pairwise.imp (fun k e => k (by injection e)) List.nodup_range')
theorem go_shape (ws : List Nm) : ∀ d : Doc Nm, isL (number.go ws d) = isL d ∧ proper (number.go ws d) = proper d
  | .w _ | .n _ | .nil => ⟨rfl, rfl⟩
  | .cons a b => by simp [number.go, isL, proper, go_shape ws a, go_shape ws b]
  | .set d => by simp [number.go, isL, proper, go_shape ws d]
theorem same_of_bij {π : Nm → Nm → Prop} (B : Bij π) {d d'} (h : DQ π d d') : SameLeak (number d) (number d') := by
  have m := (h.mono (S := fun a b => a ∈ d.words ∧ b ∈ d'.words ∧ π a b) fun _ p _ q r => ⟨p, q, r⟩).dm
  refine iso_of_bij ?_ (dq_of_dm (((dm_go _ d).symm.comp m).comp (dm_go _ d')) ((go_shape _ d).2.trans h.proper.1) ((go_shape _ d').2.trans h.proper.2))
  rintro _ _ _ _ ⟨b, ⟨a, rfl, p⟩, rfl⟩ ⟨b', ⟨a', rfl, q⟩, rfl⟩
  have := B _ _ _ _ p.2.2 q.2.2
  exact ⟨fun e => by rw [this.1 (idx_inj (by simpa using p.1) e)], fun e => by rw [this.2 (idx_inj (by simpa using p.2.1) e)]⟩
theorem iso_of_dq {f f' : Wd → Option Nm} {d d' : D} {π : Nm → Nm → Prop} {R : Wd → Wd → Prop} (B : Bij π)
    (n : ∀ x ∈ d.words, ∀ j, f x ≠ some (.fresh j)) (n' : ∀ x ∈ d'.words, ∀ j, f' x ≠ some (.fresh j)) (h : DQ R d d')
    (k : ∀ x ∈ d.words, ∀ y ∈ d'.words, R x y → (f x = none ∧ f' y = none) ∨ ∃ a b, f x = some a ∧ f' y = some b ∧ π a b) :
    SameLeak (number (rename f d 0).1) (number (rename f' d' 0).1) := by
  have m := (h.mono (S := fun x y => x ∈ d.words ∧ y ∈ d'.words ∧ R x y) fun _ p _ q r => ⟨p, q, r⟩).dm
  have m := dq_of_dm (((dm_rename f d 0).symm.comp m).comp (dm_rename f' d' 0)) ((rename_shape f d 0).2.trans h.proper.1) ((rename_shape f' d' 0).2.trans h.proper.2)
  obtain ⟨ps, a, b, c, e⟩ := dq_pairs m
  have u : ∀ p ∈ ps, (isF p.1 = true ∧ isF p.2 = true) ∨ (isF p.1 = false ∧ isF p.2 = false ∧ π p.1 p.2) := by
    rintro ⟨s, t⟩ v
    obtain ⟨y, ⟨x, r, w⟩, r'⟩ := c _ v
    have i := n x w.1; have i' := n' y w.2.1
    rcases k x w.1 y w.2.1 w.2.2 with ⟨p, q⟩ | ⟨_, _, p, q, z⟩ <;> simp only [flip, Ren, p, q, reduceCtorEq, false_or, true_and, false_and, or_false, Option.some.injEq] at r r'
    · obtain ⟨_, rfl⟩ := r; obtain ⟨_, rfl⟩ := r'; exact .inl ⟨rfl, rfl⟩
    · subst r r'; rw [p] at i; rw [q] at i'
      exact .inr ⟨not_isF i, not_isF i', z⟩
  have na := ((a.filter isF).nodup_iff).2 (fresh_nodup n); have nb := ((b.filter isF).nodup_iff).2 (fresh_nodup n')
  refine same_of_bij (fun s t s' t' p q => ?_) e
  rcases u _ p with x | x <;> rcases u _ q with y | y
  · exact ⟨fun z => congrArg Prod.snd (once_eq na p q x.1 z), fun z => congrArg Prod.fst (once_eq nb p q x.2 z)⟩
  · exact ⟨fun z => by subst z; simp_all, fun z => by subst z; simp_all⟩
  · exact ⟨fun z => by subst z; simp_all, fun z => by subst z; simp_all⟩
  · exact B _ _ _ _ x.2.2 y.2.2

theorem rc_kn {ι} {f : ι → Term} {φ} (h : ∀ x, (f x).kn φ = true) : ∀ r : Rc ι, (r.ev f).kn φ = true := by
  intro r; induction r <;> simp_all [Rc.ev, Term.kn]
/-- the words at equal places of two frames -/
def At (φ ψ : List T) (t u : T) : Prop := ∃ i : Nat, φ[i]? = some t ∧ ψ[i]? = some u
theorem half_at {φ ψ} (w : WfF φ) (E : StatEqF φ ψ) : Half (At φ ψ) := by
  have A : LedgerRules.All2 (RelM (At φ ψ)) φ ψ := .of_get E.1 fun i _ _ p q => rel_base ⟨i, p, q⟩
  have ev : ∀ {t u} (q : Rcp), At φ ψ t u → q.eval φ = t → q.eval ψ = u := fun q ⟨i, a, b⟩ e => by
    simpa [Rcp.eval, b] using (E.2 q (.var i)).1 (by simp [Rcp.eval, a, e])
  refine ⟨fun t u m => ?_, fun t u u' _ m ⟨j, a, b⟩ => by simpa [Rcp.eval, b] using (ev (.var j) m (by simp [Rcp.eval, a])).symm⟩
  have wt := let ⟨_, a, _⟩ := m; w t (List.mem_of_getElem? a)
  cases b : t.made φ
  · refine .inr fun r n e => ?_
    have k := rc_kn (f := lf (At φ ψ)) (φ := φ) fun x => let ⟨_, a, _⟩ := x.2; known_mem (w _ (List.mem_of_getElem? a)) (List.mem_of_getElem? a)
    subst e
    cases r with
    | h g a => simp [Rc.ev, Term.made, k a] at b
    | _ => simp [Rc.ev, Rc.nv, Term.made, Term.swf] at n b wt
  · left
    cases t with
    | num k => rw [← ev (.num k) m (by simp [Rcp.eval])]; exact ⟨.num k, trivial, rfl, by simp [Rcp.eval, Rc.ev]⟩
    | adv k => rw [← ev (.adv k) m (by simp [Rcp.eval])]; exact ⟨.adv k, trivial, rfl, by simp [Rcp.eval, Rc.ev]⟩
    | h g a =>
      simp only [Term.swf, Term.made] at wt b
      obtain ⟨rs, e⟩ := (complete φ a).2 wt b
      have q : (Rcp.H g rs).eval φ = .h g a := by simp [Rcp.eval, e, ofList_args a wt]
      rw [← ev _ m q, ← q]; simp only [Rcp.eval]; exact bltM_H g (rcp_relL A rs)
    | _ => simp [Term.made] at b
theorem dq_of_static {v v' : List (Doc T)} (w : viewWf v = true) (w' : viewWf v' = true) (p : v.all proper = true) (p' : v'.all proper = true)
    (h : StaticEq v v') : ∃ Q, SEM Q ∧ DQ Q (.list v) (.list v') ∧ ∀ t u, Q t u → t ∈ (Doc.list v).words ∧ u ∈ (Doc.list v').words := by
  obtain ⟨u, s, k, E⟩ := h
  have pm := Obs.Shuf.words u s
  have wu : WfF u.words := fun t m => viewWf_wfF w t (pm.mem_iff.2 m)
  have S : SEM (At u.words (viewTree v').words) := se_of_halves' (fun _ _ ⟨i, a, b⟩ => ⟨i, b, a⟩) (half_at wu E)
    (half_at (viewWf_wfF w') ⟨E.1.symm, fun r s => (E.2 r s).symm⟩)
  have ac : ∀ t ∈ u.words, At u.words (viewTree v').words t (across u.words (viewTree v').words t) := fun t m =>
    ⟨_, getElem?_idx m, by
      have l : u.words.idxOf t < (viewTree v').words.length := E.1 ▸ List.idxOf_lt_length_of_mem m
      simp [across, Rcp.eval, List.getElem?_eq_getElem l]⟩
  have a := al_map (across u.words (viewTree v').words) u ((Obs.al_iff u _).2 ⟨k, .of_get E.1 fun i a b x y =>
    (S.bij (rel_base (ac a (List.mem_of_getElem? x))) (rel_base ⟨i, x, y⟩)).1 rfl⟩)
  have s' := Obs.Shuf.bind (fun a => .word (across u.words (viewTree v').words a)) u s
  rw [a, show (viewTree v).bind _ = _ from (map_obs _ id (.list v)).1] at s'
  have e : (viewTree v).words = (Doc.list v).words := (Doc.toObs_words _).1
  refine ⟨_, S, dq_of_dm (((dm_shuf _ id _ _ _ (Nat.lt_succ_self _)).1 s').mono fun t m b _ (q : _ = b) => q ▸ ac t (pm.mem_iff.1 (e ▸ m)))
    (by simpa using p) (by simpa using p'), fun t b ⟨i, x, y⟩ => ⟨e ▸ pm.mem_iff.2 (List.mem_of_getElem? x), (Doc.toObs_words _).1 ▸ List.mem_of_getElem? y⟩⟩
end LedgerRules.Exact
