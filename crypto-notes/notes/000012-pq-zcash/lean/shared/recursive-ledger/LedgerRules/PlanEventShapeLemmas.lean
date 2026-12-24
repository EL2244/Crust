import LedgerRules.HonestShownWords
/-! One world: the shape of a plan or version in terms of its events; places of shown words. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p q : KP P Hs accts roles}
structure Has (p : KP P Hs accts roles) (r : Nat) (d : PD) : Prop extends
    PlanIs p r d.q d.pl d.ins d.outs d.pub d.cap d.chg d.len d.ext d.hk d.ord where
  shut : Shut p r d.q d.pl
theorem Forms.has (F : Forms p) {r a pl} (s : Shut p r a pl) : ∃ d : PD, d.q = a ∧ d.pl = pl ∧ Has p r d :=
  let ⟨_, _, _, _, _, _, _, _, _, h⟩ := F.plan r a pl s; ⟨⟨a, pl, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, h, s⟩
variable (F : Forms p)
include F
theorem _root_.LedgerRules.Criterion.PlanWorlds.Ver.eqW {k v r f an e k' v' r' f' an' e'} (x : Ver p k v r f an e) (y : Ver p k' v' r' f' an' e') (h : v = v' ∨ r = r') :
    k = k' ∧ v = v' ∧ r = r' ∧ f = f' ∧ an = an' ∧ e = e' := by
  obtain ⟨_, _, a⟩ := id x; obtain ⟨_, _, b⟩ := id y
  cases F.one _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b) h
  exact ⟨F.once _ _ _ (.inl ⟨_, _, _, _, x⟩) (.inl ⟨_, _, _, _, y⟩), rfl, rfl, rfl, rfl, rfl⟩
variable {r : Nat} {d : PD} (h : Has p r d)
include h
theorem Has.ordE : shOrd (fx p) r = d.ord := by
  unfold shOrd; rw [find_one h.ev.2.1 fun b m s => ?_]; · simp
  split at s
  · split at s
    · exact F.oneX _ m _ h.ev.2.1 (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.planE : shPlan (fx p) r = some (d.ins.map fun y => (y.1, ren P p.x y.2), d.outs, d.pub, d.cap, d.chg, d.len, d.ext, d.ord) := by
  obtain ⟨tip, m⟩ := h.ev.2.2
  unfold shPlan; rw [find_one m fun b mb s => ?_]; · simp [h.ordE F]
  split at s
  · split at s
    · exact F.oneX _ mb _ m (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.hkE (i) : shHk (fx p) r i = .n ((d.hk[i]?).getD 0 : Nat) := by
  obtain ⟨tip, m⟩ := h.ev.2.2
  unfold shHk; rw [find_one m fun b mb s => ?_]; · simp
  split at s
  · split at s
    · exact F.oneX _ mb _ m (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.packE {k v f an e} (x : Ver p k v r f an e) :
    shPack (fx p) v = packD (fx p) r f an (d.ins, d.outs, d.pub, d.cap, d.chg, d.len, d.ext, d.ord) := by
  obtain ⟨_, _, m⟩ := x; have m : Ev.prove .. ∈ fx p := List.mem_map_of_mem (List.mem_of_getElem? m)
  unfold shPack; rw [find_one m fun b mb s => ?_]; · simp [h.planE F, packD]
  split at s
  · split at s
    · exact F.oneX _ mb _ m (.inl (beq_iff_eq.1 ‹_›).symm)
    · cases s
  · cases s
omit F
theorem Has.len : d.ord.length = d.ins.length + d.outs.length := by simpa using h.perm.1.length_eq
theorem Has.idx {t i : Nat} (e : d.ord[t]? = some i) : d.ord.idxOf i = t := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact (h.perm.1.nodup_iff.2 List.nodup_range).idxOf_getElem _ l
theorem Has.at {i} (l : i < d.ins.length + d.outs.length) : d.ord[d.ord.idxOf i]? = some i :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 (h.perm.1.mem_iff.2 (List.mem_range.2 l)); (h.idx e).symm ▸ e
/-- the output at a place, and its request -/
theorem Has.outAt {t n} (o : OutAt p r t n) : ∃ i y, d.ord[t]? = some (d.ins.length + i) ∧ d.outs[i]? = some y ∧
    (∀ i0, rn P p.x r i0 = i → noteAt p.w (.out r i0) = some n) ∧ n.v = .ofNat y.2.1 ∧ KeyIs p y.1 d.hk[i]? n.pk := by
  obtain ⟨_, _, a, j, s, e, sp, rfl⟩ := o
  cases (s.eq h.shut).2
  have l : t < d.ord.length := h.perm.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  have e0 := List.getElem?_eq_getElem l
  by_cases c : d.ord[t] < d.ins.length
  · exact nomatch sp.symm.trans (h.sp t _ a j e0 e c).1
  · obtain ⟨i, ei⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    obtain ⟨_, u, y, v⟩ := h.out t i a j (ei ▸ e0) e
    exact ⟨i, y, ei ▸ e0, v.1, u, v.2⟩
theorem Has.outOf {i y} (e : d.outs[i]? = some y) : ∃ n, OutAt p r (d.ord.idxOf (d.ins.length + i)) n ∧
    (∀ i0, rn P p.x r i0 = i → noteAt p.w (.out r i0) = some n) ∧ n.v = .ofNat y.2.1 ∧ KeyIs p y.1 d.hk[i]? n.pk := by
  have e0 := h.at (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 e).1 d.ins.length)
  have e1 := List.getElem?_eq_getElem (h.perm.2.1 ▸ (List.getElem?_eq_some_iff.1 e0).1 : _ < (wired d.pl).length)
  obtain ⟨sp, u, y', v⟩ := h.out _ i _ _ e0 e1
  cases e.symm.trans v.1
  exact ⟨_, ⟨_, _, _, _, h.shut, e1, sp, rfl⟩, u, v.2⟩
omit h
theorem pack_or (g : inPlain p.x = true) (v) : (∃ k r f an e, Ver p k v r f an e) ∨ shPack (fx p) v = .w (3 * v + 2) := by
  unfold shPack
  cases e : List.findSome? _ (fx p) with
  | none => exact .inr rfl
  | some y =>
    obtain ⟨b, m, h⟩ := List.exists_of_findSome?_eq_some e
    split at h
    · split at h
      · cases beq_iff_eq.1 ‹_›
        obtain ⟨_, m, u⟩ := List.mem_map.1 m
        cases (unfold_ev u :); cases (plain_ev g m :)
        obtain ⟨k, m⟩ := List.mem_iff_getElem?.1 m
        exact .inl ⟨k, _, _, _, _, _, _, m⟩
      · cases h
    · cases h

include F
theorem _root_.LedgerRules.Criterion.PlanWorlds.PV.fnW {h h' s a b} (x : PV p h s a) (y : PV p h' s b) : a = b := by
  obtain ⟨ν, n, _, u⟩ := x; obtain ⟨μ, m, _, v⟩ := y
  cases n <;> cases m <;> try exact u.fn v
  case cm.nf => cases u; exact (kind_clash v ‹_›).elim
  case pad.nf => cases u; exact (kind_clash v ‹_›).elim
  case nf.cm => cases v; exact (kind_clash u ‹_›).elim
  case nf.pad => cases v; exact (kind_clash u ‹_›).elim
  all_goals (rename_i s _ _ _ _ _ _ t _; obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eqW F t (.inr rfl); exact u.fn v)
theorem _root_.LedgerRules.Criterion.PlanWorlds.PV.injW (T : Table p) {h s s' a} (x : PV p h s a) (y : PV p h s' a) : s = s' := by
  obtain ⟨ν, n, u, v⟩ := x; obtain ⟨μ, m, u', v'⟩ := y
  have e := T.inj h _ _ _ u u' v v'
  cases n <;> cases m <;> injection e <;> try (subst_vars; rfl)
  case nf.nf b s _ _ _ _ _ _ _ b' t e1 e2 e3 =>
    subst e1 e2; obtain ⟨_, _, _, _, _, rfl⟩ := s.eqW F t (.inr rfl)
    cases b <;> cases b' <;> first | rfl | (simp at e3)
  case relV.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t; rfl
  case relV.relO s _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; cases s.symm.trans t
  case relO.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t
  case relV.relA s _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, t⟩ := t; cases s.symm.trans t
  case relA.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; obtain ⟨_, s⟩ := s; cases s.symm.trans t
  all_goals (rename_i e; cases Nat.succ.inj e; rfl)
end LedgerRules.Criterion.PlanWorlds.ReadBack
