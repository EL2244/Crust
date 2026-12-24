import LedgerRules.LeakAlignmentHeights
/-! Names of keys and parties in the rows come from notes and reveals; a derivable account key has an account key as partner. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable (A : Acct → Prop) (B : Nat → Prop)
def okN : AllowedLeakage.Nm → Prop | .key p j => A (p, j) | .party p => B p | _ => True
def AW (d : D) : Prop := ∀ x ∈ d.words, okN A B x.2
def KO (n : Nt) : Prop := ∀ a, n.key = some a → A a
variable {A B} {on : AllowedLeakage.On}
theorem aw_w {x} : AW A B (.w x) ↔ okN A B x.2 := by simp [AW, Doc.words]
theorem aw_n {k} : AW A B (.n k) ↔ True := by simp [AW, Doc.words]
theorem aw_nil : AW A B .nil ↔ True := by simp [AW, Doc.words]
theorem aw_cons {a b} : AW A B (.cons a b) ↔ AW A B a ∧ AW A B b := by simp only [AW, Doc.words, List.forall_mem_append]
theorem aw_list {l} : AW A B (.list l) ↔ ∀ d ∈ l, AW A B d :=
  ⟨fun h d m x k => h x (mem_words_list.2 ⟨d, m, k⟩), fun h x k => let ⟨d, m, k⟩ := mem_words_list.1 k; h d m x k⟩
theorem aw_bag {l} : AW A B (.bag l) ↔ ∀ d ∈ l, AW A B d := aw_list
theorem aw_ite {c : Prop} [Decidable c] {a b} : AW A B (if c then a else b) ↔ (c → AW A B a) ∧ (¬c → AW A B b) := by split <;> simp [*]
theorem all_ite {α} {c : Prop} [Decidable c] {a b : List α} {p : α → Prop} : (∀ x ∈ (if c then a else b), p x) ↔ (c → ∀ x ∈ a, p x) ∧ (¬c → ∀ x ∈ b, p x) := by split <;> simp [*]
theorem aw_listed {p l} (h : ∀ d ∈ l, AW A B d) : AW A B (listed on p l) := by
  refine aw_ite.2 ⟨fun _ => aw_list.2 fun d m => ?_, fun _ => aw_bag.2 fun d m => h d (List.mem_filter.1 m).1⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1
  rw [List.getD_eq_getElem?_getD]; cases e : l[i]?; exact aw_n.2 trivial; exact h _ (List.mem_of_getElem? e)
local macro "aw" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [aw_w, aw_n, aw_nil, aw_cons, aw_list, aw_bag, aw_ite, all_ite, Doc.tup, Doc.ws, num, extD, memoD,
  List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, and_self, okN, $l,*])
theorem aw_key {k} (h : ∀ a, k = some a → A a) : AW A B (keyD k) := by rcases k with _ | ⟨p, j⟩ <;> aw [keyD]; exact h _ rfl
theorem aw_ak (k) : AW A B (akD k) := by rcases k with _ | ⟨p, j⟩ <;> aw [akD]
theorem aw_open {n} (h : KO A n) : AW A B (opening n) := by aw [opening, aw_key h]
theorem aw_form (f) : AW A B (form on f) := by
  aw [form, pair]; refine fun _ => aw_listed ?_; aw [pair]
theorem aw_stamp (b s) : AW A B (stamp on b s) := by unfold stamp; cases s.forms <;> aw [aw_form]
theorem aw_plan {p o i r} (h : ∀ n ∈ p.notes, KO A n) : ∀ d ∈ planD on p o i r, AW A B d := by
  aw [planD, aw_open (h _ (.head _))]; refine aw_listed ?_; aw [aw_ak]
  exact fun a m _ => aw_open (h _ (.tail _ (List.mem_map_of_mem m)))
theorem aw_role (r) : AW A B (roleD r) := by cases r <;> aw [roleD]
def EO (A : Acct → Prop) (B : Nat → Prop) (x : LEv) : Prop := (∀ n ∈ notesOf x, KO A n) ∧ (∀ a, x = .pk a ∨ x = .pak a → A a) ∧ ∀ p, x = .party p → B p
/-- the recursive design's ledger writes no row of extracted notes -/
def noUse : LEv → Prop | .used .. => False | _ => True
theorem aw_ev {C} : ∀ {z}, (∀ x ∈ flat z, EO A B x ∧ noUse x) → AW A B (ev on C z) := by
  intro z h
  induction z with
  | both a b p q => exact aw_cons.2 ⟨p fun x m => h x (List.mem_append_left _ m), q fun x m => h x (List.mem_append_right _ m)⟩
  | used => exact (h _ (.head _)).2.elim
  | _ =>
    obtain ⟨n, k, y⟩ := (h _ (.head _)).1
    aw [ev, aw_stamp, aw_form, aw_role, aw_ak]
    all_goals first
      | exact aw_key fun _ e => by cases e; first | exact k _ (.inl rfl) | exact k _ (.inr rfl)
      | exact y _ rfl
      | exact fun m u => aw_open (n m (by simp [notesOf, u]))
      | exact fun _ => aw_plan fun m u => n m (by simp [notesOf, plans, u])
      | (refine fun _ => ⟨fun a m => aw_key fun _ e => ?_, aw_plan fun m u => n m (by simp [notesOf, plans, forms, u])⟩
         cases e; simp only [inKeys, List.mem_eraseDups, List.mem_filterMap] at m; obtain ⟨b, u, m⟩ := m; split at m <;> try cases m
         exact n b.n (by simp only [notesOf, plans, forms, Plan.notes]; simp; exact .inr (.inr ⟨b, u, rfl⟩)) _ m)
      | (intro _ q _; cases q.2 <;> aw [])
      | (intro v _; refine ⟨fun _ => ?_, ?_⟩ <;> intro q _ <;> cases q.2 <;> trivial)
theorem aw_vis {C T x} (h : ∀ z ∈ T, ∀ y ∈ flat z, EO A B y ∧ noUse y) (m : x ∈ vis on C T) : okN A B x := by
  have : ∀ (T : List LEv) l, (∀ z ∈ T, ∀ y ∈ flat z, EO A B y ∧ noUse y) → (∀ d ∈ l, AW A B d) → ∀ d ∈ T.foldl (stepE on C) l, AW A B d := fun T => by
    induction T with
    | nil => exact fun _ _ => id
    | cons z T ih =>
      refine fun l a b => ih _ (fun y m => a y (.tail _ m)) (List.forall_mem_append.2 ⟨b, ?_⟩)
      have e := aw_ev (on := on) (C := C) (a z (.head _))
      aw []; intro _; split <;> first | exact e | skip
      all_goals
        refine aw_cons.2 ⟨e, aw_bag.2 fun d m => ?_⟩; obtain ⟨_, u, q⟩ := List.mem_filterMap.1 m
        obtain ⟨d', u', t⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 u)
        split at q <;> (try split at q) <;> cases q; aw []; exact aw_w.2 (b d' u' _ t)
  simp only [vis, List.mem_eraseDups, List.mem_map] at m; obtain ⟨y, m, rfl⟩ := m
  exact (show AW A B (body on C T) by aw [body]; exact this T [] h nofun) y m
theorem party_seed (g : CoreLeakView.Dial) {p} : ∀ {l : List Ev} {z}, z ∈ (CoreLeakView.run g l.reverse).t.out → .party p ∈ flat z → .reveal (.seed p) ∈ l
  | e :: l, z, m, f => by
    have r : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    obtain ⟨y, a, b⟩ : ∃ y, (CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e).t.out = y :: (CoreLeakView.run g l.reverse).t.out ∧ (.party p ∈ flat y → e = .reveal (.seed p)) := by
      generalize CoreLeakView.run g l.reverse = s
      cases e with
      | reveal x => cases x <;> simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> exact ⟨_, rfl, by simp [flat, eq_comm]⟩
      | _ => simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (repeat' split) <;> exact ⟨_, rfl, by simp [flat, CoreLeakView.owed, Tab.owed]⟩
    rw [r, a] at m
    exact (List.mem_cons.1 m).elim (fun q => b (q ▸ f) ▸ .head _) fun m => .tail _ (party_seed g m f)
theorem no_use (g : CoreLeakView.Dial) : ∀ {l : List Ev} {z}, z ∈ (CoreLeakView.run g l.reverse).t.out → ∀ y ∈ flat z, noUse y
  | e :: l, z, m => by
    have r : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    obtain ⟨y, a, b⟩ : ∃ y, (CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e).t.out = y :: (CoreLeakView.run g l.reverse).t.out ∧ ∀ u ∈ flat y, noUse u := by
      generalize CoreLeakView.run g l.reverse = s
      cases e with
      | reveal x => cases x <;> simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> exact ⟨_, rfl, by simp [flat, noUse]⟩
      | _ => simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (repeat' split) <;> exact ⟨_, rfl, by simp [flat, CoreLeakView.owed, Tab.owed, noUse]⟩
    rw [r, a] at m
    exact (List.mem_cons.1 m).elim (· ▸ b) (no_use g)
theorem knoAcct {C T T' R π} (S : Std on) (d : DL on C T T' R π) {a : Acct} {b} (v : .party a.1 ∈ vis on C T) (k : π (kn 0 a) b) : e37 0 a ∈ kno on C T := by
  obtain ⟨z, m⟩ := (d.mem _ _ k).1
  simp only [all, Doc.words, Doc.bag, List.mem_append, mem_words_list] at m
  refine mem_kno.2 (.inr ⟨0, _, by omega, rfl, v, ?_⟩)
  rcases m with m | ⟨x, m, w⟩
  · exact .inl (by simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, m, rfl⟩)
  · rcases mem_kno.1 m with n | ⟨l', a, b', rfl, _, n⟩
    · exact .inr ⟨x, n, z, w⟩
    · simp [e37, Doc.tup, Doc.list, Doc.words] at w
      rcases w with w | w
      · rw [w.2]; exact n
      · simp [kn] at w
/-- the partner of an account key -/
theorem pk_partner {X Y : LeakWd} {Al} (h : Hy X Y Al) {a : Acct} {y} (r : RK X Y Al (pkT a.1 a.2) y) :
    (∃ a', Al.ky 0 a a' ∧ y = pkT a'.1 a'.2) ∨ ∃ p', Al.pa a.1 p' ∧ y = pkT p' a.2 := by
  have fn : ∀ {z}, RK X Y Al (pkT a.1 a.2) z → y = z := fun ⟨q, e, e'⟩ => by obtain ⟨s, f, f'⟩ := r; rw [← e', ← f']; exact (simK h s q).1 (f.trans e.symm)
  by_cases p : ∃ a', Al.ky 0 a a'
  · exact .inl (p.imp fun _ k => ⟨k, fn (rk_M (.ky k))⟩)
  by_cases q : Kn Al a
  · rcases q with ⟨a', q⟩ | ⟨p', q⟩
    · exact absurd ⟨a', (h.g.ky _ _ _ q).2.2 rfl⟩ p
    · have s : RK X Y Al (.seed a.1) (.seed p') := rk_M (.pa q)
      have k := fun i : Nat => rkH DomainTagNumber.key (.cons (rkH DomainTagNumber.key (.cons s (.cons (rel_num 4) (.cons (rel_num 0) .nil)))) (.cons (rel_num i) (.cons (rel_num a.2) .nil)))
      exact .inr ⟨p', q, fn (rkH DomainTagNumber.pk (.cons (rkH DomainTagNumber.ow (.cons (rkH 0 (.cons (rkH DomainTagNumber.key (.cons s .nil)) .nil)) (.cons (k 1) .nil))) (.cons (rkH DomainTagNumber.nk (.cons (k 2) .nil)) .nil)))⟩
  · obtain ⟨s, e, _⟩ := r
    exact absurd e (closed_sec h.g.fresh (y := .pk _ _) (nk_hid h q) (hid_ky h (l := 0) (by omega) fun a' k => p ⟨a', k⟩) s)
end LedgerRules.Priv.TallyMatch
