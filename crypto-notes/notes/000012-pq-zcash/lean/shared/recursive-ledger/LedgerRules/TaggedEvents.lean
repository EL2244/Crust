import LedgerRules.LeakAlignmentHeights
/-! Reduction to L0: the design's events as events of the tally with tags; matching carries over. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (g : CoreLeakView.Dial) (cl rl xi : Nat → Nat)
def cvG (t : Nat) (f : Form) : Form := { f with sigs := [(f.p.me, 0)], p.ext.till := t }
def cvF (a : Nat) (f : Form) : Form := cvG (CoreLeakView.tagF g (f, a)).p.ext.till f
def cvS (st : Stamp) : Stamp := { st with anchor := cl st.anchor, rel := rl st.rel, forms := st.forms.map (cvF g (cl st.anchor)) }
def cv : LEv → LEv
  | .send t s => .send t (cvS g cl rl s) | .block b p e ss => .block b p e (ss.map (cvS g cl rl)) | .job t f a => .job t f (cl a)
  | .held fs => .held (fs.map fun f => cvG f.p.ext.till f) | .both x y => .both (cv x) (cv y) | x => x
/-- what C may see in this setting; xi: the index of an anchor -/
def ok0 : LEv → Bool
  | .send _ s => s.forms.all (·.e = xi s.anchor) | .block _ _ _ ss => ss.all fun s => s.forms.all (·.e = xi s.anchor)
  | .both x y => ok0 x && ok0 y | .read _ _ _ c _ => !c | .list .. | .oracle _ | .used .. => false | _ => true
def ns : AllowedLeakage.Nm → Prop | .sig .. | .rel _ | .rdW .. => False | _ => True
def nb : AllowedLeakage.Nm → Prop | .rdW .. => False | _ => True
theorem ns.nb {a} (h : ns a) : nb a := by cases a <;> first | trivial | exact h
/-- the releases whose bytes an event shows -/
def relD : LEv → Doc AllowedLeakage.Nm
  | .send _ s => .w (.zone 7 (.rel s.rel)) | .block _ _ _ ss => .list (ss.map fun s => .w (.zone 7 (.rel s.rel))) | .both x y => .cons (relD x) (relD y) | _ => .nil
def NS (d : D) : Prop := ∀ w ∈ d.words, ns w.2
def RS (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) (x y : AllowedLeakage.Wd) : Prop := (R x y ∧ ns x.2 ∧ ns y.2) ∨
  (∃ r i r' i', x = (0, .sig r i 0) ∧ y = (0, .sig r' i' 0) ∧ π (.plnW r i) (.plnW r' i')) ∨
  ∃ v v', x = (0, .rel v) ∧ y = (0, .rel v') ∧ ρ (.zone 7 (.rel v)) (.zone 7 (.rel v'))
variable {g cl rl xi} {rl' : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
theorem dm_ns {d d'} (h : DM R d d') (a : NS d) (b : NS d') : DM (RS R π ρ) d d' := h.mono fun x u y v r => .inl ⟨r, a x u, b y v⟩
theorem dm_of_all2 {S : α → β → Prop} {l m} (h : All2 (DM S) l m) : DM S (.list l) (.list m) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem dm_of_bag2 {S : α → β → Prop} {f : γ → Doc α} {h : δ → Doc β} {l m} (a : Bag2 (fun x y => DM S (f x) (h y)) l m) : DM S (.bag (l.map f)) (.bag (m.map h)) :=
  let ⟨k, p, q⟩ := a; .set (by rw [elems_list]) (dm_of_all2 (MoveVerdicts.map q)) (by rw [elems_list]; exact p.map h)
theorem ns_open (n : Nt) : NS (opening n) := by
  rcases e : n.key with _ | ⟨p, j⟩ <;> simp [NS, opening, e, keyD, Doc.tup, Doc.list, Doc.words, ns]
theorem ns_list {f : α → D} {l : List α} (h : ∀ a, NS (f a)) : NS (.list (l.map f)) := fun w m => by
  obtain ⟨_, u, v⟩ := mem_words_list.1 m; obtain ⟨a, _, rfl⟩ := List.mem_map.1 u; exact h a w v
theorem ns_rc (t : List LedgerRules.Role) : NS (if on .recv then .list ((t.filter C.contains).map roleD) else .nil) := by
  split
  · exact ns_list fun a => by cases a <;> simp [NS, roleD, Doc.tup, Doc.list, Doc.words]
  · simp [NS, Doc.words]
theorem ns_cons {a b : D} : NS (.cons a b) ↔ NS a ∧ NS b := by simp [NS, Doc.words, or_imp, forall_and]
theorem ns_planD (p ow i r) : NS (.list (planD on p ow i r)) := by
  have z : NS .nil ∧ ∀ k, NS (.n k) := by simp [NS, Doc.words]
  have t : ∀ d ∈ p.acts.map (t24 p ow i r), NS d := fun d m => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; unfold t24; split
    · split <;> simp [NS, Doc.words, ns]
    · simp only [Doc.tup, Doc.list, ns_cons, ns_open, z, true_and, and_true]
      refine ⟨by simp [NS, Doc.words, ns], ?_, by split <;> simp [z]⟩; split <;> rcases a.n.key with _ | ⟨_, _⟩ <;> simp [NS, akD, Doc.words, ns]
  rw [planD_eq]; simp only [Doc.list, ns_cons, z, and_true]
  refine ⟨fun w m => ?_, by split; simp only [ns_cons, ns_open]; simp [NS, Doc.words, ns]; split <;> simp [NS, Doc.words, ns]⟩
  generalize p.acts.map _ = l at t m; unfold listed at m; split at m <;> obtain ⟨d, u, v⟩ := mem_words_list.1 m
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 u).1; rw [List.getD_eq_getElem?_getD] at v
    cases e : l[i]? <;> rw [e] at v
    · cases v
    · exact t _ (List.mem_of_getElem? e) w v
  · exact t d (List.mem_filter.1 u).1 w v
theorem ns_memo (z p) : NS (memoD z p) := by unfold memoD Doc.ws; rw [List.map_map]; exact ns_list fun _ => by simp [NS, Doc.words, ns]
theorem ns_job (t f a) : NS (ev on C (.job t f a)) := by
  have z : NS .nil ∧ ∀ k, NS (.n k) := by simp [NS, Doc.words]
  simp only [ev, Doc.tup, Doc.list, ns_cons, ns_rc, z, true_and, and_true]; split
  · exact z.1
  · exact ns_cons.2 ⟨z.2 _, ns_cons.2 ⟨z.2 _, ns_cons.2 ⟨ns_list fun _ => by simp [NS, keyD, Doc.words, ns], ns_planD _ _ _ _⟩⟩⟩
theorem simple {x} (o : ok0 xi x = true) (l : leaf x) : (cv g cl rl x = x ∧ NS (ev on C x)) ∨ (∃ t s, x = .send t s) ∨ (∃ b p e ss, x = .block b p e ss) ∨ (∃ fs, x = .held fs) ∨ ∃ t f a, x = .job t f a := by
  have n : ∀ k, NS (.n k) := fun _ => by simp [NS, Doc.words]
  have z : NS .nil := by simp [NS, Doc.words]
  cases x <;> simp only [ok0, leaf, Bool.false_eq_true, Bool.not_eq_true', List.isEmpty_iff] at o l
  case send => exact .inr (.inl ⟨_, _, rfl⟩)
  case block => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  case held => exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  case job => exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
  all_goals refine .inl ⟨rfl, ?_⟩; simp only [ev, Doc.tup, Doc.list, ns_cons, n, z, ns_rc, num, true_and, and_true]
  case read => subst o; split
               · exact z
               · refine ns_list (l := _) fun q => ?_; simp only [ns_cons, n, z, Bool.false_and, Bool.false_eq_true, if_false, true_and, and_true]
  case notes => exact ns_list ns_open
  case plan => split; exact z; simp only [ns_cons, n, z, ns_memo, ns_planD, extD, Doc.list, num, and_self]
  all_goals simp [NS, Doc.words, ns, keyD, akD]
def a21 (on : AllowedLeakage.On) (f : Form) (a : AllowedLeakage.Act) : D := .tup 21 [.cons (.w (0, .plnW a.r a.i)) (if f.skip.contains a.r || !on .sig then .nil else
  .w (0, .sig a.r a.i ((f.sigs.lookup a.r <|> f.sigs.lookup f.p.me).getD 0))), .bag (if f.skip.contains a.r then [] else [.w (0, n0 a f.e), .w (0, n1 a f.e)])]
variable (S : Std on)
include S
theorem form_eq (f : Form) : form on f = .tup 22 [.n f.p.pub, .n f.fee, .list [.n f.p.ext.coin, .n f.p.ext.till], memoD 0 f.p, .w (0, .feW f.p.f),
    listed on f.p (f.p.acts.map (a21 on f)), if f.skip.contains f.p.f then .nil else .w (3, .cm f.chg.id)] := by
  simp only [form, S.t .pub (by decide), S.t .fee (by decide), S.t .ext (by decide), S.t .len (by decide), S.t .pairing (by decide), S.f,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Bool.and_true, Bool.or_true, Bool.false_and, num, extD, pair_eq S]
  rfl
theorem listed_map {R' : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {p p' : Plan} {f f' h h' : AllowedLeakage.Act → D} (c : ∀ a, isC (f a) ∧ isC (f' a) ∧ isC (h a) ∧ isC (h' a))
    (m : DM R (listed on p (p.acts.map f)) (listed on p' (p'.acts.map f'))) (k : ∀ a b, DM R (f a) (f' b) → DM R' (h a) (h' b)) :
    DM R' (listed on p (p.acts.map h)) (listed on p' (p'.acts.map h')) := by
  have nn : ∀ {d : D}, isC d = true → d ≠ .nil := fun h e => by rw [e] at h; cases h
  have bg : ∀ {p : Plan} {f : AllowedLeakage.Act → D}, p.ord = [] → (∀ a, isC (f a)) → listed on p (p.acts.map f) = .bag (p.acts.map f) := fun e n => by
    simp only [listed, e, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false]
    rw [List.filter_eq_self.2 fun x m => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; simpa using nn (n a)]
  have ls : ∀ {p : Plan} {f : AllowedLeakage.Act → D}, p.ord ≠ [] → (∀ a, isC (f a)) → listed on p (p.acts.map f) = .list (p.ord.map (sl f p)) := fun e n => by
    rw [listed_eq S e, List.filter_eq_self.2 fun x m => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 m; unfold sl; split <;> simp [nn (n _)]]
  have no : ∀ {l : List D} {d}, ¬DM R (.list l) (.set d) ∧ ¬DM R (.set d) (.list l) := fun {l d} => by cases l <;> simp [Doc.list]
  by_cases o : p.ord = [] <;> by_cases o' : p'.ord = []
  · rw [bg o (c · |>.1), bg o' (c · |>.2.1)] at m; rw [bg o (c · |>.2.2.1), bg o' (c · |>.2.2.2)]
    exact dm_of_bag2 ((dm_bag2 m).imp fun a _ b _ => k a b)
  · rw [bg o (c · |>.1), ls o' (c · |>.2.1)] at m; exact absurd m no.2
  · rw [ls o (c · |>.1), bg o' (c · |>.2.1)] at m; exact absurd m no.1
  · rw [ls o (c · |>.1), ls o' (c · |>.2.1)] at m; rw [ls o (c · |>.2.2.1), ls o' (c · |>.2.2.2)]
    refine dm_of_all2 (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.unmap (dm_list m)) fun i _ j _ q => ?_))
    have := dm_isC q; unfold sl at q this ⊢
    cases a : p.acts[i]? <;> cases b : p'.acts[j]? <;> simp only [a, b, dm_n, c] at q this ⊢ <;> first | exact q | exact k _ _ q | cases this
theorem mem_listed {p : Plan} {f : AllowedLeakage.Act → D} {w} : w ∈ (listed on p (p.acts.map f)).words ↔
    ∃ a ∈ (if p.ord = [] then p.acts else p.ord.filterMap (p.acts[·]?)), w ∈ (f a).words := by
  have fl : ∀ l : List D, (∃ d ∈ l.filter (· != .nil), w ∈ d.words) ↔ ∃ d ∈ l, w ∈ d.words := fun l =>
    ⟨fun ⟨d, m, h⟩ => ⟨d, (List.mem_filter.1 m).1, h⟩, fun ⟨d, m, h⟩ => ⟨d, List.mem_filter.2 ⟨m, by cases d <;> simp [Doc.words] at h ⊢⟩, h⟩⟩
  split
  · rename_i e; simp only [listed, e, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false, Doc.bag, Doc.words, mem_words_list, fl, List.mem_map]
    exact ⟨fun ⟨_, ⟨a, m, rfl⟩, h⟩ => ⟨a, m, h⟩, fun ⟨a, m, h⟩ => ⟨_, ⟨a, m, rfl⟩, h⟩⟩
  · rename_i e; rw [listed_eq S e, mem_words_list, fl]; simp only [List.mem_map, List.mem_filterMap, sl]
    refine ⟨fun ⟨_, ⟨i, m, rfl⟩, h⟩ => ?_, fun ⟨a, ⟨i, m, q⟩, h⟩ => ⟨_, ⟨i, m, rfl⟩, by simpa only [q] using h⟩⟩
    split at h
    · exact ⟨_, ⟨i, m, ‹_›⟩, h⟩
    · cases h
omit S in
theorem ns01 (a : AllowedLeakage.Act) (e) : ns (n0 a e) ∧ ns (n1 a e) := by unfold n0 n1; split <;> simp [nfn, ns]
/-- the words of a form: signatures apart, the tag changes none; none is a bucket -/
theorem form_words (f : Form) (a : Nat) (w : AllowedLeakage.Wd) : (ns w.2 → (w ∈ (form on (cvG a f)).words ↔ w ∈ (form on f).words)) ∧
    (w ∈ (form on f).words → nb w.2) := by
  have e : ∀ (h : Form) (x : AllowedLeakage.Act), w ∈ (a21 on h x).words ↔ w = (0, .plnW x.r x.i) ∨ (h.skip.contains x.r = false ∧ (w = (0, n0 x h.e) ∨ w = (0, n1 x h.e) ∨
      on .sig = true ∧ w = (0, .sig x.r x.i ((h.sigs.lookup x.r <|> h.sigs.lookup h.p.me).getD 0)))) := fun h x => by
    unfold a21; cases h.skip.contains x.r <;> cases on .sig <;> simp [Doc.tup, Doc.list, Doc.bag, Doc.words] <;> grind
  rw [form_eq S, form_eq S]; simp only [Doc.tup, Doc.list, Doc.words, List.mem_append, mem_listed S, e, List.nil_append, List.not_mem_nil, or_false, false_or]
  refine ⟨fun n => ?_, ?_⟩
  · have : ∀ r i k, w ≠ (0, .sig r i k) := fun r i k e => by rw [e] at n; exact n
    simp only [this, and_false, or_false]; exact .rfl
  · rintro (m | m | ⟨x, _, rfl | ⟨_, rfl | rfl | ⟨_, rfl⟩⟩⟩ | m)
    · exact (ns_memo _ _ w m).nb
    · cases List.mem_singleton.1 m; trivial
    · trivial
    · exact (ns01 _ _).1.nb
    · exact (ns01 _ _).2.nb
    · trivial
    · split at m <;> simp [Doc.words] at m; subst m; trivial
variable (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2)
include pi
theorem cv_form {f f' a a'} (e : a = a') (h : DM R (form on f) (form on f')) : DM (RS R π ρ) (form on (cvG a f)) (form on (cvG a' f')) := by
  subst e
  rw [form_eq S, form_eq S] at h ⊢
  simp only [Doc.tup, Doc.list, dm_cons, dm_n, dm_w, dm_nil, Int.natCast_inj, true_and, and_true] at h ⊢
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, ⟨h3, rfl⟩, dm_ns h5 (ns_memo _ _) (ns_memo _ _), .inl ⟨h6, trivial, trivial⟩,
    listed_map S (p := f.p) (p' := f'.p) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) h7 fun x y q => ?_, dm_ns h8 ?_ ?_⟩
  · have z : ∀ (f : Form) (r : Nat), ((cvG a f).sigs.lookup r <|> (cvG a f).sigs.lookup (cvG a f).p.me).getD 0 = 0 := fun f r => by
      simp only [cvG, List.lookup, beq_self_eq_true]; split <;> rfl
    have b : ∀ (c : Bool) (x : AllowedLeakage.Act) e, NS (.bag (if c then [] else [.w (0, n0 x e), .w (0, n1 x e)])) := fun c x e => by
      cases c <;> simp [NS, Doc.bag, Doc.list, Doc.words, ns01]
    simp only [a21, Doc.tup, Doc.list, dm_cons, dm_n, dm_w, dm_nil, true_and, and_true, z] at q ⊢
    refine ⟨⟨.inl ⟨q.1.1, trivial, trivial⟩, ?_⟩, dm_ns q.2 (b _ _ _) (b _ _ _)⟩
    have u := q.1.2; show DM _ (if f.skip.contains _ || _ then _ else _) (if f'.skip.contains _ || _ then _ else _)
    split <;> split <;> simp only [*, if_true, if_false, Bool.false_eq_true, no_nil_w, no_w_nil] at u
    · exact .nil
    · exact .w (.inr (.inl ⟨_, _, _, _, rfl, rfl, pi _ _ q.1.1 (by simp) (by simp)⟩))
  all_goals split <;> simp [NS, Doc.words, ns]
theorem cv_stamp {s s'} (o : ∀ f ∈ s.forms, f.e = xi s.anchor) (o' : ∀ f ∈ s'.forms, f.e = xi s'.anchor) (h : DM R (stamp on true s) (stamp on true s'))
    (r : ρ (.zone 7 (.rel (rl s.rel))) (.zone 7 (.rel (rl' s'.rel)))) :
    DM (RS R π ρ) (stamp on true (cvS g cl rl s)) (stamp on true (cvS g cl rl' s')) := by
  have an := (cov_stamp S h).1.1
  have n : DM (RS R π ρ) (if on .rel then .w (0, .rel (rl s.rel)) else .nil) (if on .rel then .w (0, .rel (rl' s'.rel)) else .nil) := by
    split
    · exact .w (.inr (.inr ⟨_, _, rfl, rfl, r⟩))
    · exact .nil
  have n' : ∀ l : List Int, NS (.list (l.map .n)) := fun l => ns_list fun _ => by simp [NS, Doc.words]
  unfold stamp at h ⊢; unfold cvS
  cases e : s.forms <;> cases e' : s'.forms <;>
    simp only [e, e', ← an, S.t .mark (by decide), if_true, Doc.tup, Doc.list, dm_cons, num, dm_n, dm_nil, no_cons_nil, no_nil_cons, and_false, true_and, and_true,
      List.map_cons, List.map_nil, List.forall_mem_cons, List.map_map, List.all_cons, List.all_map] at h o o' ⊢
  · exact ⟨n, dm_ns h.2 (n' _) (n' _)⟩
  · exact ⟨⟨n, h.1.2.1, dm_ns h.1.2.2 (n' _) (n' _)⟩, cv_form S pi (by simp only [CoreLeakView.tagF, form_till S h.2.1, o.1, o'.1]) h.2.1,
      dm_of_bag2 ((dm_bag2 h.2.2).imp fun a u b v q => cv_form S pi (by simp only [CoreLeakView.tagF, form_till S q, o.2 a u, o'.2 b v]) q)⟩
end LedgerRules.Priv.TallyMatch
