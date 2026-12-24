import LedgerRules.LeakFrameLemmas
/-! More generic lemmas: well-formed terms, inversion of recipes, proper documents. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Exact
open LedgerRules.AllowedLeakage LedgerRules.Priv LedgerRules.Priv.TallyMatch LedgerRules.Exact.LeakUnfold
theorem DQ.left {R : α → β → Prop} {d d'} (h : DQ R d d') : ∀ a ∈ d.words, ∃ b ∈ d'.words, R a b := h.words.mem
theorem DQ.right {R : α → β → Prop} {d d'} (h : DQ R d d') : ∀ b ∈ d'.words, ∃ a ∈ d.words, R a b := h.words.symm.mem
theorem iso_of_dq' {f f' : Wd → Option Nm} {d d' : D} {π : Nm → Nm → Prop} {R : Wd → Wd → Prop} (B : Bij π)
    (n : ∀ a b, π a b → ∀ j, a ≠ .fresh j ∧ b ≠ .fresh j) (h : DQ R d d')
    (k : ∀ x ∈ d.words, ∀ y ∈ d'.words, R x y → (f x = none ∧ f' y = none) ∨ ∃ a b, f x = some a ∧ f' y = some b ∧ π a b) :
    SameLeak (number (rename f d 0).1) (number (rename f' d' 0).1) := by
  refine iso_of_dq B (fun x m j e => ?_) (fun y m j e => ?_) h k
  · obtain ⟨y, u, r⟩ := h.left x m
    rcases k x m y u r with p | ⟨a, b, p, _, q⟩
    · simp [p.1] at e
    · rw [p] at e; exact (n a b q j).1 (Option.some.inj e)
  · obtain ⟨x, u, r⟩ := h.right y m
    rcases k x u y m r with p | ⟨a, b, _, p, q⟩
    · simp [p.2] at e
    · rw [p] at e; exact (n a b q j).2 (Option.some.inj e)

/-! well-formed terms -/
section
@[simp] theorem wf_H (g xs) : (H g xs).wf = xs.all Term.wf := by
  simp only [H, Term.wf, Term.built, built_ofList, Bool.false_or]
@[simp] theorem wf_coin (a b) : (Term.coin a b).wf = true := rfl
@[simp] theorem wf_seed (a) : (Term.seed a).wf = true := rfl
@[simp] theorem wf_num (a) : (Term.num a).wf = true := rfl
@[simp] theorem wf_adv (a) : (Term.adv a).wf = true := rfl
end

section
variable {M : T → T → Prop}
theorem SEM.H (E : SEM M) {g xs ys u} (h : RelM M (H g xs) u) (a : Priv.All2 (RelM M) xs ys) : u = H g ys := (E.bij h (relM_H g a)).1 rfl
theorem SEM.num (E : SEM M) {k u} (h : RelM M (.num k) u) : u = .num k := (E.bij h (relM_num k)).1 rfl
theorem SEM.adv (E : SEM M) {k u} (h : RelM M (.adv k) u) : u = .adv k := (E.bij h (relM_adv k)).1 rfl
theorem rel_list_inv (w : ∀ t u, M t u → t.wf = true) : ∀ {xs u}, RelM M (.ofList xs) u → ∃ ys, u = .ofList ys ∧ Priv.All2 (RelM M) xs ys
  | [], _, ⟨r, a, b⟩ => by
    cases r with
    | v x => have := w _ _ x.2; rw [show x.1.1 = _ from a] at this; cases this
    | nil => exact ⟨[], b.symm, .nil⟩
    | _ => simp [Rc.ev, Term.ofList] at a
  | x :: xs, _, ⟨r, a, b⟩ => by
    cases r with
    | v x => have := w _ _ x.2; rw [show x.1.1 = _ from a] at this; cases this
    | cons p q =>
      simp only [Rc.ev, Term.ofList, Term.cons.injEq] at a b
      obtain ⟨ys, e, k⟩ := rel_list_inv w ⟨q, a.2, rfl⟩
      exact ⟨_ :: ys, by rw [← b, e]; rfl, .cons ⟨p, a.1, rfl⟩ k⟩
    | _ => simp [Rc.ev, Term.ofList] at a
/-- a rebuilt hash is rebuilt from related arguments -/
theorem blt_H_inv (w : ∀ t u, M t u → t.wf = true) {g xs u} (h : BltM M (H g xs) u) : ∃ ys, u = H g ys ∧ Priv.All2 (RelM M) xs ys := by
  obtain ⟨r, n, a, b⟩ := h
  cases r with
  | h k p =>
    simp only [Rc.ev, H, Term.h.injEq] at a b
    obtain ⟨ys, e, q⟩ := rel_list_inv w ⟨p, a.2, rfl⟩
    exact ⟨ys, by rw [← b, e, a.1]; rfl, q⟩
  | _ => simp [Rc.ev, Rc.nv, H] at a n
theorem RelM.cases {t u} (h : RelM M t u) : M t u ∨ BltM M t u := by
  obtain ⟨r, rfl, rfl⟩ := h
  by_cases n : r.nv
  · exact .inr ⟨r, n, rfl, rfl⟩
  · cases r with
    | v x => exact .inl x.2
    | _ => exact absurd trivial n
theorem RelM.atom {t u} (h : RelM M t u) (o : Opq (lf M) t) : M t u := h.cases.resolve_right fun b => b.not_opq o
theorem words_wf (w : ∀ t u, M t u → t.wf = true) : Words (lf M) := words_M fun _ _ _ m => by cases w _ _ m
end
section
/-- no fresh name, and only change notes in zone 3 -/
def okW : Wd → Bool | (_, .fresh _) => false | (_, .cm _) => true | (z, _) => z != 3
def fine (d : D) : Bool := proper d && d.words.all okW
@[simp] theorem fine_w (t) : fine (.w t) = okW t := by simp [fine, proper, Doc.words]
@[simp] theorem fine_n (k) : fine (.n k) = true := rfl
@[simp] theorem fine_num (b k) : fine (num b k) = true := rfl
@[simp] theorem fine_nil : fine .nil = true := rfl
@[simp] theorem fine_cons (a b) : fine (.cons a b) = (fine a && fine b) := by
  simp only [fine, proper, Doc.words, List.all_append]; ac_rfl
@[simp] theorem fine_list : ∀ l, fine (.list l) = l.all fine | [] => rfl | _ :: l => by simp [Doc.list, fine_list l]
@[simp] theorem fine_bag (l) : fine (.bag l) = l.all fine := by rw [← fine_list]; simp only [fine, Doc.bag, proper, isL_list, Bool.true_and, Doc.words]
@[simp] theorem fine_tup (g l) : fine (.tup g l) = l.all fine := by simp [Doc.tup]
@[simp] theorem fine_ws (l) : fine (.ws l) = l.all okW := by simp [Doc.ws, List.all_map, Function.comp_def]
theorem fine_ite {p : Prop} [Decidable p] {a b} : fine (if p then a else b) = if p then fine a else fine b := apply_ite _ _ _ _
theorem all_ite {p : Prop} [Decidable p] {a b : List D} : (if p then a else b).all fine = if p then a.all fine else b.all fine := by split <;> rfl
@[simp] theorem fine_key (k) : fine (keyD k) = true := by rcases k with _ | ⟨p, j⟩ <;> simp [keyD, okW]
@[simp] theorem fine_ak (k) : fine (akD k) = true := by rcases k with _ | ⟨p, j⟩ <;> simp [akD, okW]
@[simp] theorem fine_open (n) : fine (opening n) = true := by simp [opening, fine_ite, okW]
@[simp] theorem fine_ext (b x) : fine (extD b x) = true := by simp [extD]
theorem fine_memo (z p) (h : z ≠ 3) : fine (memoD z p) = true := by simp [memoD, okW, h]
@[simp] theorem fine_role (r) : fine (roleD r) = true := by cases r <;> simp [roleD]
@[simp] theorem fine_pair (on a e) : (pair on a e).all fine = true := by unfold pair; split <;> simp [okW]
theorem fine_listed (on p) {l : List D} (h : l.all fine = true) : fine (listed on p l) = true := by
  have h := List.all_eq_true.1 h
  unfold listed; dsimp only; split <;> simp only [fine_list, fine_bag, List.all_eq_true, List.mem_filter, List.mem_map]
  · rintro _ ⟨⟨i, _, rfl⟩, _⟩
    rw [List.getD_eq_getElem?_getD]; cases e : l[i]? with
    | none => rfl | some x => exact h x (List.mem_of_getElem? e)
  · exact fun x m => h x m.1
variable {on : On} (S : Std on)
include S
theorem fine_form (f) : fine (form on f) = true := by
  simp only [form, S.t .pairing (by decide), S.t .len (by decide), Bool.not_true, Bool.false_eq_true, if_false, if_true, Bool.false_and,
    fine_tup, List.all_cons, fine_num, fine_ext, fine_memo 0 _ (by decide), fine_w, okW, List.all_nil, fine_ite, fine_nil, ite_self]
  rw [fine_listed]; · rfl
  simp [List.all_map, Function.comp_def, fine_ite, all_ite, okW, -List.all_eq_true]; simp
theorem fine_stamp (b s) : fine (AllowedLeakage.stamp on b s) = true := by
  unfold AllowedLeakage.stamp; cases s.forms <;> simp [fine_ite, fine_form S, okW]
omit S in
theorem fine_plan (p o i r) : (planD on p o i r).all fine = true := by
  simp only [planD, List.all_cons, List.all_nil]; rw [fine_listed] <;> simp [fine_ite, okW]
omit S in
theorem ok_src (s : Src) (e) : okW (1, s.nm on e) = true := by cases s <;> rfl
theorem fine_ev (C) : ∀ x, fine (AllowedLeakage.ev on C x) = true := by
  intro x; induction x with
  | read t s ss c xs => simp [AllowedLeakage.ev, fine_ite, okW]
  | list => simp [AllowedLeakage.ev, fine_ite, ok_src]
  | used => simp [AllowedLeakage.ev, okW, fine_ite]
  | job => simp [AllowedLeakage.ev, fine_ite, all_ite, fine_plan, List.all_map, Function.comp_def, -List.all_eq_true]; simp
  | plan => simp [AllowedLeakage.ev, fine_ite, all_ite, fine_plan, fine_memo, List.all_map, Function.comp_def, -List.all_eq_true]; simp
  | _ => simp [AllowedLeakage.ev, fine_ite, okW, fine_stamp S, fine_form S, S.t .group (by decide), *]
theorem fine_body (C X) : fine (LeakUnfold.body on C X) = true := by
  suffices ∀ X l, List.all l fine = true → (List.foldl (stepE on C) l X).all fine = true by simp [LeakUnfold.body, es, this X [] rfl, -List.all_eq_true]
  intro X; induction X with
  | nil => exact fun _ h => h
  | cons x X ih =>
    refine fun l h => ih _ ?_
    have k : ∀ p, fine (.bag ((l.flatMap Doc.words).eraseDups.filterMap (φO on p))) = true := fun p => by
      simp only [fine_bag, List.all_eq_true, List.mem_filterMap, List.mem_eraseDups, List.mem_flatMap]
      rintro d ⟨t, ⟨c, u, v⟩, e⟩
      have := List.all_eq_true.1 h c u; simp only [fine, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.2 t v
      unfold φO at e; split at e
      · split at e <;> simp at e; subst e; simpa using this
      · split at e <;> simp at e; subst e; simpa using this
      · cases e
    simp only [stepE, List.all_append, h, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    split
    · rfl
    · split <;> simp only [fine_cons, fine_ev S, Bool.true_and] <;> exact k _
theorem vis_ok {C X x} (m : x ∈ vis on C X) : okW (2, x) = true := by
  simp only [vis, List.mem_eraseDups, List.mem_map] at m; obtain ⟨⟨z, y⟩, m, rfl⟩ := m
  have := fine_body S C X; simp only [fine, Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 _ m
  cases y <;> simp_all [okW]
theorem fine_ok {C X} : ∀ {x d}, okK on C X x = some d → fine d = true := by
  intro x; induction x with
  | rdW s e y ih =>
    intro d h; simp only [okK, known.ok] at h; split at h
    · rename_i v; injection h with h; subst h; simp [vis_ok S (C := C) (X := X) (by simpa using v)]
    · obtain ⟨c, p, rfl⟩ := Option.map_eq_some_iff.1 h; simp [ih p]
  | _ => intro d h; simp only [okK, known.ok, Option.map_eq_some_iff, reduceCtorEq] at h <;> (obtain ⟨_, _, rfl⟩ := h; simp [okW])
theorem fine_all (C X) : fine (all on C X) = true := by
  simp only [all, fine_cons, fine_body S, fine_bag, Bool.true_and, List.all_eq_true]
  intro e m
  rcases mem_kno.1 m with m | ⟨l, a, _, rfl, _⟩
  · obtain ⟨x, v, d, p, rfl⟩ := mem_l1.1 m; simp [vis_ok S v, fine_ok S p]
  · simp [e37, kn]; split <;> simp [okW]
/-- The last step of the converse: documents matched zone by zone under a bijection of names are the same leak. -/
theorem same_of_all {C X Y} {π : Nm → Nm → Prop} (B : Bij π) (h : DM (fun x y => x.1 = y.1 ∧ π x.2 y.2) (all on C X) (all on C Y)) :
    SameLeak (number (leakN on C X)) (number (leakN on C Y)) := by
  have f : ∀ X, proper (all on C X) = true ∧ ∀ x ∈ (all on C X).words, okW x = true := fun X => by
    have := fine_all S C X; simpa only [fine, Bool.and_eq_true, List.all_eq_true] using this
  have q := dq_of_dm h (f X).1 (f Y).1
  have c3 : ∀ {X x}, (3, x) ∈ (all on C X).words → ∃ i, x = .cm i := fun {X x} m => by have := (f X).2 _ m; cases x <;> simp_all [okW]
  have n : ∀ X occ, ∀ x ∈ (all on C X).words, ∀ j, keep on occ x ≠ some (.fresh j) := by
    rintro X occ ⟨z, x⟩ m j e
    by_cases k : z = 3
    · subst k; obtain ⟨i, rfl⟩ := c3 m; simp only [keep] at e; split at e <;> simp at e
    · rw [keep_std S _ k] at e; injection e with e; dsimp only at e; subst e; cases (f X).2 _ m
  rw [leakN_eq C X S, leakN_eq C Y S]
  refine iso_of_dq B (n X _) (n Y _) q ?_
  rintro ⟨z, x⟩ m ⟨_, y⟩ m' ⟨rfl, p⟩
  by_cases k : z = 3
  · subst k; obtain ⟨i, rfl⟩ := c3 m; obtain ⟨j, rfl⟩ := c3 m'
    have e : (2, Nm.cm i) ∈ (all on C X).words ↔ (2, Nm.cm j) ∈ (all on C Y).words :=
      ⟨fun u => by obtain ⟨⟨_, y⟩, v, rfl, w⟩ := q.words.mem _ u; rwa [show Nm.cm j = y from (B _ _ _ _ p w).1 rfl],
       fun u => by obtain ⟨⟨_, y⟩, v, rfl, w⟩ := q.words.symm.mem _ u; rwa [show Nm.cm i = y from (B _ _ _ _ p w).2 rfl]⟩
    simp only [keep, List.contains_eq_mem, e]; split
    · exact .inr ⟨_, _, rfl, rfl, p⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, keep_std S _ k, keep_std S _ k, p⟩
end
end LedgerRules.Exact
