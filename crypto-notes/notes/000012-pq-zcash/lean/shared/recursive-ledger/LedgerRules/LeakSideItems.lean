import LedgerRules.LeakNamingPremises
/-! The design's leak: the items beside the events give the premises that L0 leaves over. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
/-- two ledgers with equal design leaks, and the relations that only the design's leak shows -/
structure KK (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (c : Cx) (π0 : Nm → Nm → Prop) : Prop where
  D : DOk g
  d : DL c.on c.C c.T c.T' c.R c.π
  B : Bij π0
  sub : ∀ a b, c.π a b → π0 a b
  ex : DM π0 (CoreLeakView.extras g s c.C (vK g s c.C)) (CoreLeakView.extras g s' c.C (vK g s' c.C))
  x : KX g s c
  y : KX g s' c.symm
  C : c.X.C = c.Y.C
  ac : ∀ p p', c.ac p p' ↔ π0 (.party p) (.party p') ∧ Au g s c.C p = true ∧ Au g s' c.C p' = true
  rh : ∀ r r', (c.rh r r' ↔ c.al.op r r') ∧ (c.pf r r' ↔ c.al.prs r r') ∧ ¬c.kf r r' ∧ ∀ j j', ¬c.lk r j r' j' ∧ ¬c.cd r j r' j'
  hx : ∀ a, (c.hx a ↔ (.pak a, .host a.1) ∈ zs s) ∧ (c.hy a ↔ (.pak a, .host a.1) ∈ zs s')
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : Nm → Nm → Prop}
theorem KK.symm (k : KK g s s' c π0) : KK g s' s c.symm (flip π0) :=
  ⟨k.D, k.d.symm, fun _ _ _ _ p q => (k.B _ _ _ _ p q).symm, fun a b => k.sub b a, k.ex.symm, k.y, k.x, k.C.symm,
   fun p p' => (k.ac p' p).trans (and_congr_right fun _ => And.comm),
   fun r r' => ⟨(k.rh r' r).1.trans And.comm, (k.rh r' r).2.1.trans And.comm, (k.rh r' r).2.2.1, fun j j' => (k.rh r' r).2.2.2 j' j⟩, fun a => (k.hx a).symm⟩
/-- delivered notes are matched openings, and Rk holds of their words -/
def Ad (c : Cx) (s s' : CoreLeakView.S) (Rk : Term → Term → Prop) : Prop := ∀ y ∈ s.t.got, ∃ y' ∈ s'.t.got, c.al.nt y.2 y'.2 ∧
  Rk (c.X.psi y.2.cls) (c.Y.psi y'.2.cls) ∧ Rk (c.X.rcm y.2.cls) (c.Y.rcm y'.2.cls)
theorem ad_nil {Rk} (e : s.t.got = []) : Ad c s s' Rk := fun y m => by rw [e] at m; cases m
theorem op_n {r r'} (h : c.al.op r r') : c.X.n r = c.Y.n r' := by
  have := MoveVerdicts.len h.1.2.2.1; simp only [Cx.acts, List.length_map, List.length_range] at this; exact this
theorem op_oa {r r' t} (h : c.al.op r r') (l : t < c.X.n r) : c.oa (c.orig r t) (c.symm.orig r' t) := by
  have := MoveVerdicts.get h.1.2.2.1 default default t (by simpa [Cx.acts] using l)
  have l' : t < c.symm.X.n r' := op_n h ▸ l
  simpa [Cx.acts, List.getD_eq_getElem?_getD, l, l'] using this
theorem sum_all2 {S : α → β → Prop} {f : α → Int} {h : β → Int} {l m} (a : All2 S l m) (e : ∀ x y, S x y → f x = h y) : (l.map f).sum = (m.map h).sum := by
  induction a with | nil => rfl | cons p _ ih => simp [e _ _ p, ih]
theorem any_all2 {S : α → β → Prop} {f : α → Bool} {h : β → Bool} {l m} (a : All2 S l m) (e : ∀ x y, S x y → f x = h y) : l.any f = m.any h := by
  induction a with | nil => rfl | cons p _ ih => simp [e _ _ p, ih]
theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by induction p <;> simp_all <;> omega
theorem isC_t24 (p ow i r a) : isC (t24 p ow i r a) = ow a.r := by unfold t24; cases ow a.r <;> cases r <;> rfl
variable (k : KK g s s' c π0)
include k
theorem stdK : Std c.on := k.x.on.1 ▸ (std_K k.D).1
theorem visK {a} (n : ∀ i, a ≠ .cm i) (m : a ∈ vis c.on c.C c.T) : a ∈ vK g s c.C := by
  have := vis_words (stdK k) n m; rwa [k.x.on.1, k.x.on.2] at this
def PZ (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (c : Cx) (π0 : Nm → Nm → Prop) (z z' : LEv × CoreLeakView.Ex) : Prop :=
  EM c.on c.C c.Rb z.1 z'.1 ∧ DM π0 (exD g s c.C (exS c.C z)) (exD g s' c.C (exS c.C z'))
theorem posK : All2 (PZ g s s' c π0) (zs s) (zs s') ∧
    Bag2 (fun y y' => π0 (.clW y.1.cls) (.clW y'.1.cls) ∧ π0 (.rcm (4 * y.2)) (.rcm (4 * y'.2))) (sdK g s c.C) (sdK g s' c.C) := by
  have e := k.ex; rw [extras_eq _ _ k.D, extras_eq _ _ k.D, dm_cons] at e
  have p := MoveVerdicts.unmap (MoveVerdicts.unmap (dm_list e.2))
  have q : All2 (EM c.on c.C c.Rb) c.T c.T' := cov_ev k.d.b
  have t := T_eq k.x; have t' : c.T' = _ := T_eq k.y
  rw [t, t'] at q
  exact ⟨MoveVerdicts.and (MoveVerdicts.unmap (MoveVerdicts.unsnoc (by simpa using MoveVerdicts.len p) q).1) p, (dm_bag2 e.1).imp fun _ _ _ _ h => by simpa [Doc.ws, Doc.list] using h⟩
theorem shK {z} (m : z ∈ zs s) (v : seen c.C z.1 = true) {x} (f : x ∈ flat z.1) : Sh c.C c.T x :=
  ⟨z.1, by rw [T_eq k.x]; exact List.mem_append_left _ (List.mem_map_of_mem m), v, f⟩
theorem op_uniq {r r' r''} (a : c.al.op r r') (b : c.al.op r r'') : r' = r'' := by
  have l : 0 < c.X.n r := by have := (Nat.le_div_iff_mul_le k.x.wf.C).1 (k.x.wf.pos _ a.1.1); have := k.x.wf.C; omega
  have := (k.d.B _ _ _ _ (op_oa a l).2.1 (op_oa b l).2.1).1 rfl; injection this
/-- an opened plan and its like at the same move -/
theorem opn_pair {z z' j r} (m : z ∈ zs s) (m' : z' ∈ zs s') (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) (e : z.2 = .opened j r) :
    ∃ r', z'.2 = .opened j r' ∧ ClN s r ∧ ClN s' r' ∧ c.al.op (2 * r) (2 * r') ∧
      (j ≠ .job → c.al.prs (2 * r) (2 * r') ∧ ∀ t, c.X.sp (2 * r) t → (c.X.acc (2 * r) t).2 = (c.Y.acc (2 * r') t).2) ∧
      (qK s r).ext.coin = (qK s' r').ext.coin ∧ ((qK s r).ext.coin = 0 → π0 (.plnW (2 * r) 0) (.plnW (2 * r') 0)) ∧
      (CoreLeakView.spends s r = true → j ≠ .job → Au g s c.C (s.t.plan r).p = true → c.ac (s.t.plan r).p (s'.t.plan r').p) := by
  have S := stdK k; have F := fitsK k.x; have F' := fitsK k.y
  obtain ⟨v', q⟩ := p.1 v; have u := p.2; have a := (k.x.sh z m).2; have a' := (k.y.sh z' m').2
  simp only [exS, v, v', if_true, e] at u a
  cases e' : z'.2 <;> simp only [e', exD, Doc.list, List.map, dm_cons, dm_n, no_cons_nil, no_cons_n, no_cons_w, and_false, Int.natCast_inj] at u a'
  rename_i j' r'
  have Q := q_facts k.x a.1; have Q' := q_facts k.y a'.1
  obtain rfl : j = j' := by
    have := u.1; rcases a.2 with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> rcases a'.2 with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp at this ⊢
  refine ⟨r', rfl, a.1, a'.1, and_assoc.1 ⟨?_, u.2.2.2.1, fun z => ?_, fun z n w => ?_⟩⟩
  · rw [← Q.2.1, ← Q'.2.1]
    rcases a.2 with ⟨rfl, t, f, n, z1⟩ | ⟨h, t, b, z1⟩ <;> rcases a'.2 with ⟨h', t', f', n', z2⟩ | ⟨h', t', b', z2⟩
    · rw [z1, z2] at q; cases q with | cons q _ =>
      obtain ⟨_, _, i, _, q⟩ := cov_job S (y := .job ..) trivial q; injection i with _ i; subst i
      exact ⟨(cov_op (j := true) S k.d F.2.1 F'.2.1 ⟨t, jobF s r f, n, shK k m v (by rw [z1]; exact .head _), rfl⟩ ⟨t', jobF s' r' f', n', shK k.symm m' v' (by rw [z2]; exact .head _), rfl⟩ q
        (.inl ⟨Q.2.2.2.1, Q'.2.2.2.1⟩)).1, fun n => absurd rfl n⟩
    · rcases h' with h' | h' <;> cases h'
    · subst h'; rcases h with h | h <;> cases h
    · rw [z1, z2] at q; cases q with | cons q _ =>
      have n : (j != .part) = true := by rcases h with rfl | rfl <;> rfl
      obtain ⟨_, _, _, i, _, _, _, q⟩ := cov_plan S (k := j) (y := .plan j t' (qK s' r') b') (by rcases h with rfl | rfl <;> exact S.t _ (by decide)) trivial q
      injection i with i1 _ i2; subst i1 i2
      simp only [n, Bool.true_and, show c.on .index = true by rw [k.x.on.1]; rfl] at q
      have o := cov_op (j := false) S k.d F.2.1 F'.2.1 ⟨j, t, b, shK k m v (by rw [z1]; exact .head _), h⟩ ⟨j, t', b', shK k.symm m' v' (by rw [z2]; exact .head _), h⟩ q (.inl ⟨Q.2.2.2.1, Q'.2.2.2.1⟩)
      refine ⟨o.1, fun _ => ⟨o.2 rfl, fun t sp => ?_⟩⟩
      rw [planD_eq, planD_eq] at q; cases q with | cons q _ =>
      rw [listed_eq S Q.2.2.2.1, listed_eq S Q'.2.2.2.1] at q
      have q := MoveVerdicts.filter (dm_list q) fun _ _ h => dm_isC h
      rw [mine_eq (isC_t24 _ _ _ _), mine_eq (isC_t24 _ _ _ _),
        ← Q.2.2.2.2.1, ← Q'.2.2.2.2.1, ← actsK k.x, ← actsK k.y, ← Q.2.1, ← Q'.2.1] at q
      have l' : t < c.symm.X.n (qK s' r').me := op_n o.1 ▸ sp.1
      have q := MoveVerdicts.get (MoveVerdicts.unmap q) default default t (by simpa [Cx.acts] using sp.1)
      have sp' : (c.symm.X.at_ (qK s' r').me t).spend = true := (op_oa o.1 sp.1).1.symm.trans sp.2
      simp [Cx.acts, List.getD_eq_getElem?_getD, sp.1, l', t24, own, Cx.orig, sp.2, sp', Doc.tup, Doc.list, Int.natCast_inj] at q
      have q := q.2.2.2; unfold LeakWd.acc
      show _ = ((c.symm.X.at_ _ t).n.key.getD (0, 0)).2
      cases p : (c.X.at_ (qK s r).me t).n.key <;> cases p' : (c.symm.X.at_ (qK s' r').me t).n.key <;> simp [p, p'] at q ⊢ <;> omega
  · have := u.2.2.2.2.2.1; rw [← u.2.2.2.1, if_pos z, if_pos z, Q.2.1, Q'.2.1] at this; simpa using this
  · have := u.2.2.2.2.1; rw [if_pos (by simp [z, n, w])] at this
    split at this <;> simp at this
    rename_i y; simp at y; exact (k.ac _ _).2 ⟨this, w, y.2⟩
theorem opn_num {z z' j r j' r'} (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) (e : z.2 = .opened j r) (e' : z'.2 = .opened j' r') :
    (ax s r).cap = (ax s' r').cap ∧ x1K s g.win r = x1K s' g.win r' := by
  have u := p.2; simp only [exS, v, (p.1 v).1, if_true, e, e', exD, Doc.list, dm_cons, dm_n, Int.natCast_inj] at u
  refine ⟨u.2.1, ?_⟩; have := u.2.2.1; unfold x1K ax; split <;> split <;> rename_i n n' <;> simp only [n, n', if_true, if_false] at this
  · rfl
  · omega
  · omega
  · rw [Nat.add_right_cancel this]
theorem host_pair {z z' p} (m : z ∈ zs s) (m' : z' ∈ zs s') (q : PZ g s s' c π0 z z') (e : z.2 = .host p) :
    ∃ p', z'.2 = .host p' ∧ c.ac p p' ∧ ∀ a, z.1 = .pak a → ∃ a', z'.1 = .pak a' ∧ a'.1 = p' ∧ c.al.ky 3 a a' := by
  have au : ∀ {s : CoreLeakView.S} {z p}, (z, CoreLeakView.Ex.host p) ∈ zs s → seen c.C z = true → Au g s c.C p = true := fun m v => by
    simp only [Au, aus, Bool.or_eq_true, List.contains_iff_mem, List.mem_filterMap, List.mem_map]; exact .inl ⟨_, ⟨_, m, rfl⟩, by simp [exS, v]⟩
  have a := k.x.sh z m; have a' := k.y.sh z' m'
  obtain ⟨z, _⟩ := z; obtain ⟨z', e'⟩ := z'; simp only at e; subst e; obtain ⟨b, a, o, rfl⟩ := a
  have v : seen c.C z = true := by rcases unO_pak o with e | e <;> simp only at e <;> rw [e] <;> rfl
  obtain ⟨v', w⟩ := q.1 v; have u := q.2
  simp only [exS, v, v', if_true] at u
  cases e' <;> simp [exD, Doc.list] at u
  obtain ⟨b', a', o', rfl⟩ := a'
  refine ⟨_, rfl, (k.ac _ _).2 ⟨u, au m v, au m' v'⟩, ?_⟩
  rintro a rfl; cases o
  rcases unO_pak o' with e | e <;> simp only at e <;> subst e <;> cases w with | cons w _ => ?_
  · obtain ⟨_, i, _, w⟩ := (cov_small (stdK k) (y := .pak _) trivial w).2.1 _ rfl; injection i with i; subst i
    exact ⟨a', rfl, rfl, ⟨by omega, w.1, by simp, fun _ => .inr ((k.hx a).1.2 m), by simp⟩,
      by omega, w.1, by simp, fun _ => .inr ((k.hx a').2.2 m'), by simp⟩
  · obtain ⟨_, i, _⟩ := (cov_small (stdK k) (y := .oracle _) trivial w).2.1 _ rfl; cases i
theorem opn_pos {j p} (o : Opn c.C c.T j p) : ∃ z ∈ zs s, ∃ i r, seen c.C z.1 = true ∧ z.2 = .opened i r ∧ p.me = 2 * r ∧ (j = false → i ≠ .job) := by
  obtain ⟨x, ⟨z, m, v, f⟩, h⟩ : ∃ x, Sh c.C c.T x ∧ ((j = true ∧ ∃ t f a, x = .job t f a ∧ p = f.p) ∨ ∃ i t b, x = .plan i t p b) := by
    cases j
    · obtain ⟨_, _, _, a, _⟩ := o; exact ⟨_, a, .inr ⟨_, _, _, rfl⟩⟩
    · obtain ⟨_, _, _, a, e⟩ := o; exact ⟨_, a, .inl ⟨rfl, _, _, _, rfl, e⟩⟩
  have op : opens x := by rcases h with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  rw [T_eq k.x, List.mem_append, List.mem_map, List.mem_singleton] at m
  rcases m with ⟨y, m, rfl⟩ | rfl
  · have a := (k.x.sh y m).2
    cases e : y.2 <;> simp only [e] at a <;> (try exact absurd op (a x f))
    · obtain ⟨_, a, _⟩ := a; rcases unO_pak a with a | a <;> rw [a] at f <;> cases List.mem_singleton.1 f <;> cases op
    · refine ⟨y, m, _, _, v, e, ?_⟩; have Q := (q_facts k.x a.1).2.1
      rcases a.2 with ⟨rfl, _, _, _, z1⟩ | ⟨u, _, _, z1⟩ <;> rw [z1] at f <;> cases List.mem_singleton.1 f <;>
        rcases h with ⟨rfl, _, _, _, h, rfl⟩ | ⟨_, _, _, h⟩ <;> cases h
      · exact ⟨Q, nofun⟩
      · exact ⟨Q, fun _ => by rcases u with rfl | rfl <;> nofun⟩
  · cases List.mem_singleton.1 f; cases op
end LedgerRules.Priv.TallyMatch
