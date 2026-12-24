import LedgerRules.HonestSoloFit
/-! taken and fits give kTakes (and dAll). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {t : AllowedLeakage.Tab} {s : CoreLeakView.S}
def Tk (t : AllowedLeakage.Tab) : Prop := (∀ n ∈ t.nos, n.1 = 0) ∧ ∀ l, .no l ∉ t.out
theorem Pl.mono {s'} (l : SLe s s') {f} : Pl s f → Pl s' f := fun ⟨r, n, p, q⟩ => have := l r (no_lt n); ⟨r, this.1.trans n, by rw [this.2.1]; exact p, q⟩
theorem InvTab.frame (j : InvTab t s) {t' s'} (l : SLe s s') (e : s'.t.plans.length = s.t.plans.length) (n : t'.nodes.map (fun n => (n.ep, n.fs.map c0)) = s'.t.nodes.map fun n => (n.ep, n.fs))
    (c : t'.credits = s'.t.credits) (f : ∀ n ∈ s'.t.nodes, ∀ f ∈ n.fs, Pl s f) : InvTab t' s' := by
  have p : ∀ r, (s'.t.plan r).part = (s.t.plan r).part := fun r => by
    by_cases k : r < s.t.plans.length
    · exact (l r k).2.1
    · simp only [Tab.plan, List.getElem?_eq_none (Nat.le_of_not_lt k), List.getElem?_eq_none (e ▸ Nat.le_of_not_lt k :)]
  exact ⟨n, c, fun n m x y => (f n m x y).mono l, by simp only [p]; exact j.u, fun r n => by
    have := l r (e ▸ no_lt n); dsimp only at this; rw [this.2.2.2.1, this.2.2.2.2.1]; exact j.k r (this.1 ▸ n)⟩
variable (h : InvRun t s) (j : InvTab t s)
include h j
theorem take_step (ow : g.own = false) {e} (f : fitE g t s e = true) (k : Tk (lowerEv onA t e))
    (ag : ∀ b p n u v c, e = .block b p n u v true c → (CoreLeakView.lowerEv g s e).ok.head? = some (some c)) :
    dE g false t s e = true ∧ (CoreLeakView.lowerEv g s e).ok.head? ≠ some (some false) ∧ (SLe s (CoreLeakView.lowerEv g s e) → InvTab (lowerEv onA t e) (CoreLeakView.lowerEv g s e)) := by
  have an := @Bool.and_eq_true_iff
  have acc : ∀ {n c l}, (lowerEv onA t e).nos = (n, c) :: l → n = 0 ∧ (lowerEv onA t e).nos.head?.map (·.1) = some 0 := fun {n c l} q => by
    have : (n, c).1 = 0 := k.1 _ (by rw [q]; exact .head _); exact ⟨this, by rw [q]; exact congrArg some this⟩
  cases e with
  | part | pressX | offer | deliver | job | agg | ask | absorb => cases f
  | nop => exact ⟨rfl, nofun, fun l => j.frame l rfl j.n j.c j.f⟩
  | send => refine ⟨rfl, ?_⟩; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact ⟨nofun, fun l => j.frame l rfl j.n j.c j.f⟩
  | reveal x => cases x with
    | pk => exact ⟨rfl, nofun, fun l => j.frame l rfl j.n j.c j.f⟩
    | note => refine ⟨rfl, ?_⟩; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact ⟨nofun, fun l => j.frame l rfl j.n j.c j.f⟩
    | _ => cases f
  | press r to ok =>
    obtain ⟨_, _, p3, p4, _⟩ := h.p.2.2 r
    have n : why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] = 0 := Decidable.of_not_not fun n => k.2 to (by simp only [lowerEv, emit_A, p3, p4, n, if_false]; exact .head _)
    refine ⟨f, ?_⟩; simp only [CoreLeakView.lowerEv, CoreLeakView.put?, n, if_true]; exact ⟨nofun, fun l => j.frame l (List.length_set ..) j.n j.c j.f⟩
  | join r hon hos ord ok =>
    obtain ⟨a, b⟩ := acc rfl
    have n : (s.t.plan r).no = 0 := (h.p.2.2 r).2.2.2.1 ▸ (DeliverySim.why_zero.1 a).2 _ (.head _)
    have v : (CoreLeakView.lowerEv g s (.join r hon hos ord ok)).ok.head? = some (some true) := by simp [CoreLeakView.lowerEv, CoreLeakView.put, n]
    exact ⟨by simpa only [dE, fitE, b, v, decide_true, Bool.true_and] using f, by rw [v]; nofun, fun l => j.frame l (List.length_set ..) j.n j.c j.f⟩
  | credit a n tip ok =>
    have i : idle s (CoreLeakView.ref s n).1.cls = true := by cases n <;> first | exact f | cases f
    obtain ⟨z, -⟩ := acc (by simp only [lowerEv, Tab.mark, Tab.emit]; rfl)
    have w := ((DeliverySim.why_zero.1 z).1 _ (.head _)).resolve_right nofun
    have sp : CoreLeakView.spent s tip (CoreLeakView.ref s n).1 = false := unspent h j fun _ _ _ _ _ _ _ m p => idle_no i m p
    simp only [ref_eq h, born_eq h j, Bool.and_eq_true, List.contains_iff_mem, List.mem_map, List.mem_filter, h.b.1, path_eq h.n] at w
    obtain ⟨⟨⟨w1, x, w2, w3⟩, w4⟩, w5⟩ := w
    have bx : (s.t.inbox.any fun x => x.1 = a && x.2.1.id = (CoreLeakView.ref s n).1.id && (s.t.node tip).path.contains x.2.2) = true :=
      List.any_eq_true.2 ⟨x, w2.1, by simp [(Prod.mk.inj w3).1, (Prod.mk.inj w3).2, w2.2.2]⟩
    refine ⟨(by cases n <;> first | rfl | cases f), ?_⟩
    simp only [lowerEv]; erw [z]
    simp only [CoreLeakView.lowerEv, w1, bx, w4, w5, sp, Bool.not_false, Bool.and_self, if_true, show t.takes 0 = true by simp [Tab.takes], ref_eq h]
    exact ⟨nofun, fun l => j.frame l rfl j.n (congrArg (_ :: ·) j.c) j.f⟩
  | prove v r fee tip a e help ok =>
    obtain ⟨z, b⟩ := acc rfl
    obtain ⟨f, f3⟩ := an.1 f; obtain ⟨f1, f2⟩ := an.1 f
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.p.2.2 r
    obtain rfl : help = [] := of_decide_eq_true (an.1 (an.1 f3).1).1
    have w := DeliverySim.why_zero.1 z; simp only [List.forall_mem_cons] at w
    have n := w.2.1; have P := h.ok.plan r (p4 ▸ n)
    have ms : ∀ m ∈ (((s.t.plan r).q.ord.filterMap ((s.t.plan r).q.acts[·]?)).filter (·.spend)).map (·.n), ∃ (i : Nat) (y : AllowedLeakage.Act), (s.t.plan r).q.acts[i]? = some y ∧ y.spend = true ∧ y.n = m := fun m q0 => by
      obtain ⟨y, q, rfl⟩ := List.mem_map.1 q0; obtain ⟨q, u⟩ := List.mem_filter.1 q; obtain ⟨i, _, q⟩ := List.mem_filterMap.1 q; exact ⟨i, y, q, u, rfl⟩
    have pv : CoreLeakView.provable g s r fee tip a = 0 := DeliverySim.why_zero.2 ⟨by
      simp only [List.forall_mem_cons]
      refine ⟨.inl ?_, .inl (List.all_eq_true.2 fun m q0 => ?_), .inl (an.2 ⟨an.2 ⟨List.all_eq_true.2 fun m q0 => ?_, (an.1 f1).1⟩, (an.1 f1).2⟩), nofun⟩
      · have := j.k r (p4 ▸ n); simpa [(p7 n).1, p1, ← this, ax] using w.1.2.1
      · obtain ⟨i, y, q, u, rfl⟩ := ms m q0
        rw [unspent h j fun o o1 x o2 r' c y' m' u' d => ?_]; rfl
        obtain ⟨i', m'⟩ := List.getElem?_of_mem m'
        have := (j.u _ _ _ r i y m' (by rw [P.q] at q; exact q) u' u d).1
        exact bne_iff_ne.1 (List.all_eq_true.1 (List.all_eq_true.1 f2 o o1) x o2) (this ▸ c)
      · obtain ⟨i, y, q, u, rfl⟩ := ms m q0
        have := List.all_eq_true.1 (w.1.2.2.1.resolve_right nofun) y.n (List.mem_map_of_mem (List.mem_filter.2 ⟨p1 ▸ List.mem_of_getElem? q, by simp [u, p1, (P.act i y q).1, P.f.2]⟩))
        rw [Tab.provable, Tab.since, born_eq h j] at this; cases c : s.t.born a y.n; simp [c] at this; rfl, nofun⟩
    have v' : (CoreLeakView.lowerEv g s (.prove v r fee tip a e [] ok)).ok.head? = some (some true) := by
      have : (s.t.plan r).signed > 0 := p5.2.1.1 (by simpa using w.1.1)
      simp [CoreLeakView.lowerEv, CoreLeakView.put, pv, ← p4, n, this, why]
    exact ⟨Bool.or_eq_true_iff.2 (.inl (by simpa only [b, v', decide_true, Bool.true_and] using f3)), by rw [v']; nofun, fun l => j.frame l rfl j.n j.c j.f⟩
  | block b par e packs fm hon ok =>
    have K := h.k.2.2
    have pu : (packs.map fun v => (t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.1]
    have pk : (packs.map fun v => (s.t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.2.1]
    have f3 := (an.1 f).2; obtain rfl : hon = true := (an.1 (an.1 f3).1).1
    obtain ⟨z, b'⟩ := acc rfl
    simp only [pu, Bool.and_self, if_true] at z
    have z := (DeliverySim.why_zero.1 z).2; simp only [List.forall_mem_cons, List.forall_mem_map] at z
    have no : why [] (CoreLeakView.minable g s par (packs.map (CoreLeakView.ents s)) :: packs.map fun v => (s.t.pack v).2) = 0 :=
      DeliverySim.why_zero.2 ⟨nofun, List.forall_mem_cons.2 ⟨min_ok h j f z.2 z.1, List.forall_mem_map.2 fun v m => (K v).1.1 (z.2 v m)⟩⟩
    have v' : (CoreLeakView.lowerEv g s (.block b par e packs fm true ok)).ok.head? = some (some true) := by simp only [CoreLeakView.lowerEv, pk, Bool.and_self, if_true, no, CoreLeakView.put?]; rfl
    cases v'.symm.trans (ag _ _ _ _ _ _ rfl)
    have fk : (packs.map fun v => (s.t.pack v).1).flatMap (·.forms) = ((packs.map fun v => (t.pack v).1).flatMap (·.forms)).map c0 := by
      simp only [List.flatMap_map, List.map_flatMap]; exact congrArg List.flatten (List.map_congr_left fun v m => ((K v).2.2.2 (z.2 v m)).1)
    refine ⟨Bool.or_eq_true_iff.2 (.inl (by simpa only [b', v', decide_true, Bool.true_and, Bool.not_true, Bool.false_or] using f3)), by rw [v']; nofun, ?_⟩
    simp only [lowerEv, CoreLeakView.lowerEv, pu, pk, fk, Bool.and_self, if_true, no, CoreLeakView.put?, Bool.not_true, Bool.false_eq_true, if_false, List.filter_nil, List.map_nil, List.append_nil]
    refine fun l => j.frame l rfl (by simp only [CoreLeakView.put, Tab.emit?, Tab.emit, Tab.mark, List.map_append, j.n]; rfl) j.c (List.forall_mem_append.2 ⟨j.f, List.forall_mem_singleton.2 (List.forall_mem_map.2 fun x m => ?_)⟩)
    obtain ⟨_, u, m⟩ := List.mem_flatMap.1 m; obtain ⟨v, u', rfl⟩ := List.mem_map.1 u
    exact ent_pl h (y := (c0 x, _)) (z.2 v u') (by rw [ents_eq h.k (z.2 v u')]; exact List.mem_map_of_mem m)
  | plan r p tip ins outs pub cap chg memo len ext hk tape ok =>
    obtain ⟨z, b⟩ := acc rfl
    obtain ⟨f, f3⟩ := an.1 f; obtain ⟨f1, f2⟩ := an.1 f; obtain rfl : tape = 0 := of_decide_eq_true (an.1 f3).1
    have w := (DeliverySim.why_zero.1 z).1; simp only [List.forall_mem_cons, ref_eq h, cred_eq h j] at w
    have id := List.all_eq_true.1 (an.1 f2).1; have nd := of_decide_eq_true (an.1 f2).2
    have v' : (CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk 0 ok)).ok.head? = some (some true) := by
      have ft : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l := by simp
      have sm : ∀ (l : List (Option Acct × Nat × Nat)) j, ((l.zipIdx j).map fun y => (y.1.2.1 : Int)).sum = ((l.map (·.2.1)).sum : Nat) := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons a l ih => intro j; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; omega
      simp only [CoreLeakView.lowerEv, ow, Bool.false_and, Bool.not_false, ft, CoreLeakView.put, List.head?_cons, Option.some.injEq, beq_iff_eq]
      refine DeliverySim.why_zero.2 ⟨?_, nofun⟩; simp only [List.forall_mem_cons]
      refine ⟨w.1, .inl (an.2 ⟨(an.1 (w.2.1.resolve_right nofun)).1, List.all_eq_true.2 fun m q => by
        rw [unspent h j fun _ _ _ _ _ _ _ u p => idle_no (id m q) u p]; rfl⟩), .inl ?_, nofun⟩
      simp only [Bool.and_eq_true, List.map_map, Function.comp_def, mkNote, sm, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map] at f1 ⊢
      obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := f1
      exact ⟨⟨⟨⟨⟨⟨a1, by omega⟩, a3⟩, fun y m => a4 _ (List.fst_mem_of_mem_zipIdx m)⟩, by cases ins <;> cases outs <;> simp at a5 ⊢⟩, a6⟩, a7⟩
    refine ⟨by simpa only [dE, b, v', decide_true, Bool.true_and] using f3, by rw [v']; nofun, fun l => ?_⟩
    obtain ⟨q, src, no, e, -, -, eq, n⟩ := plan_new (g := g) h.ok ow r p tip ins outs pub cap chg memo len ext hk ok
    generalize CoreLeakView.lowerEv g s _ = u at *; generalize u.seeds = sd at e; subst e
    have ln := h.ok.len
    have sp : ∀ {i : Nat} {a}, q.acts[i]? = some a → a.spend = true → (ins.map fun x => (CoreLeakView.ref s x.2).1)[i]? = some a.n := fun {i a} c d => by
      rw [eq] at c; simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_append, Option.map_eq_some_iff] at c ⊢
      obtain ⟨_, ⟨y, c, rfl⟩, rfl⟩ := c; split at c <;> obtain ⟨x, c1, rfl⟩ := Option.map_eq_some_iff.1 c; exact ⟨x, c1, rfl⟩; cases d
    refine ⟨j.n, j.c, fun n m x y => (j.f n m x y).mono l, fun r i a r' i' a' c c' d d' x => ?_, fun r => ?_⟩
    · simp only [CoreLeakView.put, Tab.emit, addPlan, Tab.plan, DeliverySim.get_snoc] at c c'
      split at c <;> split at c'
      · have y := sp c d; have y' := sp c' d'
        exact ⟨by omega, (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 y).1) nd).1 (by rw [List.getElem?_map, List.getElem?_map (l := List.map _ _), y, y']; exact congrArg some x)⟩
      · exact absurd x.symm (idle_no (id _ (List.mem_of_getElem? (sp c d))) (List.mem_of_getElem? c') d')
      · exact absurd x (idle_no (id _ (List.mem_of_getElem? (sp c' d'))) (List.mem_of_getElem? c) d)
      · exact j.u _ _ _ _ _ _ c c' d d' x
    · have := j.k r; simp only [CoreLeakView.put, Tab.emit, addPlan, Tab.plan, ax, List.getD_eq_getElem?_getD, DeliverySim.get_snoc, ln] at this ⊢
      split; exact fun z => (n z).2.1.symm; exact this
omit h j
variable (g) (dc : Decl)
def fAll : List Ev → Bool | [] => true | e :: l => fitE g (runTally dc l.reverse) (CoreLeakView.run g l.reverse) e && fAll l
def fits (x : List Ev) : Bool := fAll g dc x.reverse
variable {g dc}
theorem grow (t : AllowedLeakage.Tab) (e) : t.nos ⊆ (lowerEv onA t e).nos ∧ t.out ⊆ (lowerEv onA t e).out := by
  have a : ∀ {α : Type} {x : α} {l}, l ⊆ x :: l := List.mem_cons_of_mem _
  cases e with
  | reveal x => cases x <;> exact ⟨fun _ => id, a⟩
  | absorb _ _ _ b => cases b <;> exact ⟨fun _ => id, a⟩
  | block _ _ _ _ _ b c => cases b <;> cases c <;> first | exact ⟨a, a⟩ | exact ⟨fun _ => id, a⟩
  | credit => simp only [lowerEv, Tab.mark, Tab.emit, apply_ite Tab.nos, apply_ite Tab.out, ite_self]; exact ⟨a, a⟩
  | _ => first | exact ⟨a, a⟩ | exact ⟨fun _ => id, a⟩
theorem tk_of {x} (k : taken dc x = true) : Tk (runTally dc x) := by
  have s : ∀ (l : List Ev) t u, strip t = strip u → strip (l.foldl (lowerEv onAnchor) t) = strip (l.foldl (lowerEv onCore) u) := fun l => by
    induction l with
    | nil => exact fun _ _ => id
    | cons e _ i => exact fun _ u h => i _ _ ((strip_step h e).trans (congrArg strip (by cases e with | reveal x => cases x <;> rfl | _ => rfl)))
  have s := s x { d := dc } _ rfl
  simp only [taken, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
  have s1 : (runTally dc x).nos = (x.foldl (lowerEv onCore) { d := dc }).nos := (congrArg Tab.nos s :)
  have s2 : (runTally dc x).out.map er = (x.foldl (lowerEv onCore) { d := dc }).out.map er := (congrArg Tab.out s :)
  refine ⟨fun n m => k.2 n (s1 ▸ m), fun l m => ?_⟩
  obtain ⟨y, u, v⟩ := List.mem_map.1 (s2 ▸ List.mem_map_of_mem (f := er) m :)
  cases y <;> cases v; cases k.1.2 _ (List.mem_flatMap.2 ⟨_, u, .head _⟩)
/-- honest blocks carry the verdict of the design's ledger (a part of CoreLeakView.agrees on each prefix) -/
def bAll (g : CoreLeakView.Dial) : List Ev → Prop | [] => True | e :: l => (∀ b p n u v c, e = .block b p n u v true c → (CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e).ok.head? = some (some c)) ∧ bAll g l
theorem takeL (mx : g.MAX < 2 ^ 64) (ow : g.own = false) : ∀ l, fAll g dc l = true → Tk (runTally dc l.reverse) → bAll g l →
    dAll g dc false l = true ∧ InvTab (runTally dc l.reverse) (CoreLeakView.run g l.reverse) ∧ kTakes g l.reverse = true
  | [], _, _, _ => ⟨rfl, ⟨rfl, rfl, fun _ m => by cases List.mem_singleton.1 m; nofun, fun r => by cases r <;> nofun, fun r => by cases r <;> nofun⟩, rfl⟩
  | e :: l, f, k, b => by
    have e1 : runTally dc (e :: l).reverse = lowerEv onA (runTally dc l.reverse) e := by simp [runTally]
    have e2 : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    obtain ⟨f, f'⟩ := Bool.and_eq_true_iff.1 f; rw [e1] at k
    obtain ⟨d, j, o⟩ := takeL mx ow l f' ⟨fun n m => k.1 n ((grow ..).1 m), fun x m => k.2 x ((grow ..).2 m)⟩ b.2
    have h := (run2L mx ow l d).1; obtain ⟨x, y, z⟩ := take_step h j ow f k b.1
    obtain ⟨_, _, _, _, q, _⟩ := step_h g (CoreLeakView.run g l.reverse) e
    refine ⟨Bool.and_eq_true_iff.2 ⟨x, d⟩, by rw [e1, e2]; exact z (PassiveNames.step_ok mx h.ok (evk h x)).2, ?_⟩
    rw [kTakes, e2, q]; rw [q] at y; exact Bool.and_eq_true_iff.2 ⟨by simpa using y, o⟩
theorem bAll_of : ∀ l, CoreLeakView.agrees g (List.reverse l) = true → bAll g l
  | [], _ => trivial
  | e :: l, a => by
    obtain ⟨_, _, _, _, q, _⟩ := step_h g (CoreLeakView.run g l.reverse) e
    rw [CoreLeakView.agrees, show CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e by simp [CoreLeakView.run], q, List.reverse_cons, List.reverse_cons,
      List.zip_append (by simp [ok_len]), List.all_append, Bool.and_eq_true] at a
    exact ⟨fun _ _ _ _ _ _ z => by subst z; rw [q]; simpa using a.2, bAll_of l a.1⟩
/-- Taken, fits and agrees (with own = false and MAX < 2^64): the design's ledger refuses nothing, and the design accepts every step -/
theorem takes_of (mx : g.MAX < 2 ^ 64) (ow : g.own = false) {x} (k : taken dc x = true) (f : fits g dc x = true) (a : CoreLeakView.agrees g x = true) :
    kTakes g x = true ∧ ∀ e ∈ x, okE e = true := by
  have := (takeL mx ow _ f (by rw [List.reverse_reverse]; exact tk_of k) (bAll_of _ (by rwa [List.reverse_reverse]))).2.2
  rw [List.reverse_reverse] at this; exact ⟨this, oks_of a this⟩
#print axioms takes_of
end LedgerRules.Priv.TallyMatch
