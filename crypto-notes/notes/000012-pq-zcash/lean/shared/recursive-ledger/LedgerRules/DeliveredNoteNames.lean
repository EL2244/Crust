import LedgerRules.SimulationFollowsLeak
/-! Names of delivered notes: the machine's table against the ledger's. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
/-- names keep their place, word and note; words do not repeat -/
def NX (a b : List (Name c)) : Prop := (∀ (i : Nat) y, a[i]? = some y → ∃ z, b[i]? = some z ∧ z.nid = y.nid ∧ (∀ m, y.note = some m → z.note = some m) ∧ (y.ref.isSome → z.ref.isSome)) ∧
  ((a.map (·.nid)).Nodup → (b.map (·.nid)).Nodup)
theorem NX.refl {a : List (Name c)} : NX a a := ⟨fun _ y e => ⟨y, e, rfl, fun _ => id, id⟩, id⟩
theorem NX.trans {a b d : List (Name c)} (h : NX a b) (k : NX b d) : NX a d := ⟨fun i y e =>
  let ⟨z, p, q, r⟩ := h.1 i y e; let ⟨u, p', q', r'⟩ := k.1 i z p; ⟨u, p', q'.trans q, fun m x => r'.1 m (r.1 m x), fun x => r'.2 (r.2 x)⟩, fun n => k.2 (h.2 n)⟩
theorem nx_one (x : Name c) : NX w.names (w.nameS [x]).names ∧ ∃ z ∈ (w.nameS [x]).names, z.nid = x.nid ∧ (x.note.isSome → z.note.isSome) ∧ (x.ref.isSome → z.ref.isSome) := by
  simp only [World.nameS, List.foldl_cons, List.foldl_nil]; split <;> rename_i h
  · refine ⟨⟨fun i y e => ⟨_, by rw [List.getElem?_map, e]; rfl, by dsimp only; split <;> rfl, fun m q => by dsimp only; split <;> simp [q], fun q => by dsimp only; split <;> simp [q]⟩, fun n => ?_⟩, ?_⟩
    · rw [List.map_map]; refine (List.map_congr_left fun y _ => ?_) ▸ n; dsimp only [Function.comp]; split <;> rfl
    · obtain ⟨y, m, q⟩ := List.any_eq_true.1 h
      exact ⟨_, List.mem_map_of_mem m, by rw [if_pos q]; exact eq_of_beq q, fun k => by rw [if_pos q]; simp [k], fun k => by rw [if_pos q]; simp [k]⟩
  · refine ⟨⟨fun i y e => ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, rfl, fun _ => id, id⟩, fun n => ?_⟩, x, by simp, rfl, id, id⟩
    rw [List.map_append, List.nodup_append]; exact ⟨n, by simp, by simpa using h⟩
theorem nx_nameS : ∀ (xs : List (Name c)) (w : World c), NX w.names (w.nameS xs).names
  | [], _ => .refl | x :: xs, w => (nx_one x).1.trans (nx_nameS xs (w.nameS [x]))
def NG (w v : World c) : Prop := NX w.names v.names ∧ v.got = w.got
theorem ng_fold {α} {f : World c → α → World c} (hf : ∀ w x, NG w (f w x)) (xs : List α) (w : World c) : NG w (xs.foldl f w) := by
  induction xs generalizing w with
  | nil => exact ⟨.refl, rfl⟩ | cons x l ih => exact ⟨(hf w x).1.trans (ih _).1, (ih _).2.trans (hf w x).2⟩
theorem ng_name (w : World c) (a b d) : NG w (w.name a b d) := ⟨nx_nameS _ _, rfl⟩
macro "unchg " h:ident w:term : tactic => `(tactic| ((try dsimp only at $h:ident); generalize e : World.nameChg $w _ = u at $h:ident; obtain ⟨_, q⟩ := e ▸ nameChg_eq $w _; subst q; clear e))
def dlv : Ev → Bool | .deliver .. => true | _ => false
theorem ng_block {tip b tab held vs hon} : NG w (addBlock E w tip b tab held vs hon) ∧ ∃ e, (addBlock E w tip b tab held vs hon).ev = e :: w.ev ∧ dlv e = false ∧ (addBlock E w tip b tab held vs hon).t = w.t + 1 := by
  unfold addBlock; split
  · exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
  · dsimp only; generalize hw : World.nameChg w _ = w1
    have k : NG w w1 := hw ▸ ng_fold (fun w x => ng_fold (fun w x => ng_name ..) _ w) _ w
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
    exact ⟨⟨k.1.trans ((nx_nameS _ _).trans (nx_nameS _ _)), rfl⟩, _, rfl, rfl, rfl⟩
theorem step_ng {m} (h : step E w m = some v) : (∃ a n tip, m = .deliver a n tip) ∨ NG w v ∧ ∃ e, v.ev = e :: w.ev ∧ dlv e = false ∧ v.t = w.t + 1 := by
  cases m
  case deliver => exact .inl ⟨_, _, _, rfl⟩
  all_goals right; simp only [step] at h
  case plan =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    split at h; · cases h; exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
    split at h; · cases h; exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
    generalize hw : List.foldl _ _ _ = w1 at h
    have k := hw ▸ ng_fold (fun w x => ng_name ..) _ _
    obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h; exact ⟨⟨k.1.trans (nx_nameS _ _), rfl⟩, _, rfl, rfl, rfl⟩
  case join =>
    obtain ⟨_, _, h⟩ := bind_some h; generalize hw : List.foldl _ w _ = w1 at h
    have k : NG w w1 := hw ▸ ng_fold (fun w x => ng_name ..) _ w
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h; exact ⟨⟨k.1.trans (nx_nameS _ _), rfl⟩, _, rfl, rfl, rfl⟩
  case prove =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h; exact ⟨ng_name .., _, rfl, rfl, rfl⟩
  case mine =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; split at h <;> cases h
    · exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
    · exact ng_block
  case forge => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; exact ng_block
  all_goals (repeat' first | (obtain ⟨_, _, h⟩ := bind_some h) | split at h) <;> cases h <;> exact ⟨⟨.refl, rfl⟩, _, rfl, rfl, rfl⟩
theorem step_t {m} (h : step E w m = some v) : v.t = w.t + 1 := by
  rcases step_ng h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, k⟩
  · obtain ⟨_, _, h⟩ := bind_some h; cases h; generalize e : w.nameChg _ = u; obtain ⟨_, rfl⟩ := e ▸ nameChg_eq w _; rfl
  · exact k
end
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S}
theorem low_got' {e} (h : dlv e = false) : (CoreLeakView.lowerEv g s e).t.got = s.t.got ∧ s.t.out ⊆ (CoreLeakView.lowerEv g s e).t.out := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, u.t.got = s.t.got ∧ u.t.out = s.t.out → (CoreLeakView.put? u k x n e o).t.got = s.t.got ∧ s.t.out ⊆ (CoreLeakView.put? u k x n e o).t.out :=
    fun u k x n e o q => by unfold CoreLeakView.put?; split <;> exact ⟨q.1, q.2 ▸ List.subset_cons_self ..⟩
  cases e <;> first | cases h; done | (simp only [CoreLeakView.lowerEv]; (repeat' split) <;> first | exact ⟨rfl, List.subset_cons_self ..⟩ | exact p _ _ _ _ _ _ ⟨rfl, rfl⟩)
theorem cm_inj {m n : Note Term} (e : m.cm (symOps lt) = n.cm (symOps lt)) : m = n := by
  have : cmT m.rcm m.pk m.psi m.v = cmT n.rcm n.pk n.psi n.v := e
  cases m; cases n; simp [cmT, kT, n2_inj] at this; simp [this]
def ownN (a : Acct) (v i : Nat) : Nt := { mkNote (some a) v (4 * i + 3) (4 * i + 3) 0 with id := 2 * i + 1 }
/-- a delivery of a note of the coalition's own making to an account's key: again, or the first of its class -/
def dlvOk (s : CoreLeakView.S) (n : INote) : Bool := match s.t.got.find? (·.1.id = n.id) with
  | some y => CoreLeakView.ext s n == y.2 | none => n.cls == n.id && n.owner.any fun a => CoreLeakView.ext s n == ownN a n.value n.id
structure GI (E : Env Term) (w : World (cD lt P two Kc)) (s : CoreLeakView.S) : Prop where
  nd : (w.names.map (·.nid)).Nodup
  at_ : All2 (fun (y : INote × Nt) (m : Note Term) => (∃ z, w.names[y.1.id]? = some z ∧ z.nid = m.cm (symOps lt) ∧ z.note = some m) ∧
    (∃ a, acctOf (cD lt P two Kc) E m.pk = some a ∧ y.2 = ownN a m.v.toNat y.1.id) ∧ .notes [y.2] ∈ s.t.out) s.t.got w.got
  one : ∀ m ∈ (show List (Note Term) from w.got), ∀ n ∈ (show List (Note Term) from w.got), m.pk = n.pk ∧ m.rcm = n.rcm ∧ m.psi = n.psi → m = n
  rf : ∀ m ∈ (show List (Note Term) from w.got), ∃ z ∈ w.names, z.nid = m.cm (symOps lt) ∧ z.note = some m ∧ z.ref.isSome
theorem gi_step {m G} (h : GI E w s) (st : step E w m = some v) (iv : Inv E v G) (c : ∀ a n tip, v.ev = .deliver a n tip :: w.ev → dlvOk s n = true) :
    ∃ e, v.ev = e :: w.ev ∧ GI E v (CoreLeakView.lowerEv g s e) := by
  have mono : ∀ {l : List (Name (cD lt P two Kc))} {o : List LEv}, NX w.names l → s.t.out ⊆ o → All2 (fun (y : INote × Nt) (m : Note Term) =>
      (∃ z, l[y.1.id]? = some z ∧ z.nid = m.cm (symOps lt) ∧ z.note = some m) ∧
      (∃ a, acctOf (cD lt P two Kc) E m.pk = some a ∧ y.2 = ownN a m.v.toNat y.1.id) ∧ .notes [y.2] ∈ o) s.t.got w.got := fun x o =>
    all2_imp h.at_ fun y m ⟨⟨z, a, b, d⟩, p, q⟩ => ⟨let ⟨u, a', b', d'⟩ := x.1 _ z a; ⟨u, a', b'.trans b, d'.1 _ d⟩, p, o q⟩
  have mr : ∀ {l : List (Name (cD lt P two Kc))}, NX w.names l → ∀ m ∈ (show List (Note Term) from w.got), ∃ z ∈ l, z.nid = m.cm (symOps lt) ∧ z.note = some m ∧ z.ref.isSome :=
    fun x m a => let ⟨z, p, q, r, t⟩ := h.rf m a; let ⟨_, p⟩ := List.getElem?_of_mem p; let ⟨u, a', b', d'⟩ := x.1 _ z p
      ⟨u, List.mem_of_getElem? a', b'.trans q, d'.1 _ r, d'.2 t⟩
  rcases step_ng st with ⟨a, n, tip, rfl⟩ | ⟨k, e, ev, d, _⟩
  case inr => have l := low_got' (g := g) (s := s) d; exact ⟨e, ev, k.1.2 h.nd, by rw [l.1, k.2]; exact mono k.1 l.2, k.2 ▸ h.one, k.2 ▸ mr k.1⟩
  obtain ⟨_, _, st⟩ := bind_some st; dsimp only at st
  generalize hw : w.nameChg _ = w1 at st
  have x0 : NX w.names w1.names := hw ▸ (ng_fold (fun w x => ng_fold (fun w x => ng_name ..) _ w) _ w).1
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
  cases st
  replace c := c _ _ _ rfl; have nm' := iv.name
  obtain ⟨x, z, mz, zn, zs, zr⟩ := nx_one (w := { w with names := ns }) ⟨Note.cm (symOps lt) n, some n, none, some (.got w.got.length)⟩
  replace x := x0.trans x
  change ∀ y ∈ (World.nameS { w with names := ns } [⟨Note.cm (symOps lt) n, some n, none, some (.got w.got.length)⟩]).names, _ at nm'
  change dlvOk s (nmS E (World.nameS { w with names := ns } [⟨Note.cm (symOps lt) n, some n, none, some (.got w.got.length)⟩]) (Note.cm (symOps lt) n, n.v.toNat)) = true at c
  refine ⟨_, rfl, ?_⟩
  suffices q : ∀ N : INote, N = nmS E (World.nameS { w with names := ns } [⟨Note.cm (symOps lt) n, some n, none, some (.got w.got.length)⟩]) (Note.cm (symOps lt) n, n.v.toNat) →
      ((∃ z, (World.nameS { w with names := ns } [⟨Note.cm (symOps lt) n, some n, none, some (.got w.got.length)⟩]).names[N.id]? = some z ∧ z.nid = Note.cm (symOps lt) n ∧ z.note = some n) ∧
      ∃ a, acctOf (cD lt P two Kc) E n.pk = some a ∧ CoreLeakView.ext s N = ownN a n.v.toNat N.id) ∧
      ∀ m ∈ (show List (Note Term) from w.got), m.pk = n.pk ∧ m.rcm = n.rcm ∧ m.psi = n.psi → m = n by
    have q := q _ rfl
    refine ⟨x.2 h.nd, all2_app (mono x (List.subset_cons_self ..)) (.cons ⟨q.1.1, q.1.2, .head _⟩ .nil), fun m a k b e => ?_, fun m a => (List.mem_append.1 a).elim (mr x m) fun a => by
      cases List.mem_singleton.1 a; obtain ⟨n', e'⟩ := Option.isSome_iff_exists.1 (zs rfl)
      exact ⟨z, mz, zn, cm_inj (((nm' _ mz).nid n' e').trans zn) ▸ e', zr rfl⟩⟩
    rcases List.mem_append.1 a with a | a <;> rcases List.mem_append.1 b with b | b
    · exact h.one m a k b e
    · cases List.mem_singleton.1 b; exact q.2 m a e
    · cases List.mem_singleton.1 a; exact (q.2 k b ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩).symm
    · cases List.mem_singleton.1 a; cases List.mem_singleton.1 b; rfl
  generalize World.nameS (c := cD lt P two Kc) _ _ = u at x mz nm' c; intro N hN; rw [← hN] at c
  have nd := x.2 h.nd; have mo := mono x (List.Subset.refl _)
  have li : u.names.findIdx (·.nid == Note.cm (symOps lt) n) < u.names.length := List.findIdx_lt_length.2 ⟨z, mz, by simp [zn]⟩
  have ei := List.getElem?_eq_getElem li; have ni := eq_of_beq (List.findIdx_getElem (w := li))
  obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem mz
  have ij : u.names.findIdx (·.nid == Note.cm (symOps lt) n) = j := (List.getElem?_inj (by simpa using li) nd).1 (by
    rw [List.getElem?_map, List.getElem?_map, ei, List.getElem?_eq_getElem lj]; exact congrArg some (ni.trans zn.symm))
  obtain ⟨n', e'⟩ := Option.isSome_iff_exists.1 (zs rfl)
  obtain rfl : n' = n := cm_inj (((nm' _ mz).nid n' e').trans zn)
  have ej := List.getElem?_eq_getElem lj
  simp only [nmS, ij, ej, Option.bind_some, e'] at hN
  have id : N.id = j := by rw [hN]
  unfold dlvOk at c; split at c <;> rename_i f
  · rename_i y; obtain ⟨m, mm, ⟨z', p1, p2, _⟩, ⟨a, p3, p4⟩, _⟩ := all2_l mo y (List.mem_of_find?_eq_some f)
    have yi : y.1.id = N.id := by simpa using List.find?_some f
    rw [yi, id, ej] at p1; cases p1; obtain rfl : m = n' := cm_inj (p2.symm.trans zn)
    exact ⟨⟨⟨_, id ▸ ej, zn, e'⟩, a, p3, (eq_of_beq c).trans (yi ▸ p4)⟩, fun k b e => h.one k b m mm e⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at c; obtain ⟨c1, a, c2, c3⟩ := c
    refine ⟨⟨⟨_, id ▸ ej, zn, e'⟩, a, by rw [hN] at c2; exact c2, by rw [c3, hN]⟩, fun m b e => Classical.byContradiction fun ne => ?_⟩
    obtain ⟨z', p1, p2, p3, p4⟩ := mr x m b
    rw [hN] at c1; dsimp only at c1
    cases q : List.findIdx? _ u.names <;> rw [q] at c1
    · have := List.findIdx?_eq_none_iff.1 q z' p1
      have e2 : (cD lt P two Kc).cls m = (cD lt P two Kc).cls n' := by show (symOps lt).H _ [m.rcm, m.psi] = _; rw [e.2.1, e.2.2]; rfl
      simp [p2, p3, p4] at this; have := this fun z => ne (cm_inj z)
      first | exact this e2 | (change (_ == _) = false at this; simp [e2] at this)
    · rw [Option.getD_some] at c1; subst c1; obtain ⟨_, k, _⟩ := List.findIdx?_eq_some_iff_getElem.1 q; simp [zn] at k
theorem gi_run {ms} (r : run E (World.start _) ms = some w) (c : ∀ a n tip l, .deliver a n tip :: l <:+ w.ev → dlvOk (CoreLeakView.run g l.reverse) n = true) :
    GI E w (CoreLeakView.run g w.ev.reverse) := by
  have : ∀ b (u : World (cD lt P two Kc)) G, Inv E u G → run E u b = some w → GI E u (CoreLeakView.run g u.ev.reverse) → GI E w (CoreLeakView.run g w.ev.reverse) := fun b => by
    induction b with
    | nil => intro u _ _ e o; cases e; exact o
    | cons m b ih =>
      intro u G i rb o; obtain ⟨v, st, rb⟩ := LedgerRules.run_cons rb; have iv := (LedgerRules.step_ok i st).inv
      obtain ⟨e, ev, k⟩ := gi_step (g := g) o st iv fun a n tip ev => c a n tip _ (ev ▸ (run_ok iv rb).1.le.ev)
      exact ih v _ iv rb (run_cons ev ▸ k)
  exact this ms _ _ inv_start r ⟨.nil, .nil, nofun, nofun⟩
#print axioms gi_run
end LedgerRules.Priv.DeliverySim.PostAnswers
