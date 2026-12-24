import LedgerRules.DeliveredNoteNames
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
/-! Names of delivered notes: the machine's table against the ledger's. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
open LedgerRules.BuiltQuadSlot LedgerRules.Priv.DeliverySim.PostAnswers
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S}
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
end LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
