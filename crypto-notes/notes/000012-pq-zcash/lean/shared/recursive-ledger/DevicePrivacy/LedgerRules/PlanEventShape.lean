import DevicePrivacy.LedgerRules.PrivacyLeakShape
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One world: the shape of a plan or version in terms of its events; places of shown words. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles}
theorem find_one {α β} {f : α → Option β} {l : List α} {a} (m : a ∈ l) (u : ∀ b ∈ l, (f b).isSome = true → b = a) : l.findSome? f = f a := by
  cases e : l.findSome? f with
  | none => exact (List.findSome?_eq_none_iff.1 e a m).symm
  | some y => obtain ⟨b, mb, h⟩ := List.exists_of_findSome?_eq_some e; rw [← u b mb (by rw [h]; rfl), h]
structure PD where
  (q : Nat) (pl : Plan Term) (ins : List (Acct × NRef)) (outs : List (Option Acct × Nat × Nat)) (pub : Int) (cap : Nat)
  (chg : Option Acct) (len : Nat) (ext : Ext) (hk ord : List Nat)
structure Has (p : KP P two R accts roles) (r : Nat) (d : PD) : Prop extends
    PlanIs p r d.q d.pl d.ins d.outs d.pub d.cap d.chg d.len d.ext d.hk d.ord where
  shut : Shut p r d.q d.pl
theorem Shut.eq {r a b pl pl'} (x : Shut p r a pl) (y : Shut p r b pl') : a = b ∧ pl = pl' := by
  obtain ⟨_, e, _, rfl, rfl⟩ := x; obtain ⟨_, e', _, rfl, rfl⟩ := y; cases e.symm.trans e'; exact ⟨rfl, rfl⟩
theorem Forms.has (F : Forms p) {r a pl} (s : Shut p r a pl) : ∃ d : PD, d.q = a ∧ d.pl = pl ∧ Has p r d :=
  let ⟨_, _, _, _, _, _, _, _, _, h⟩ := F.plan r a pl s; ⟨⟨a, pl, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, h, s⟩
theorem OutAt.eq {r t n n'} (x : OutAt p r t n) (y : OutAt p r t n') : n = n' := by
  obtain ⟨_, _, _, _, s, e, _, rfl⟩ := x; obtain ⟨_, _, _, _, s', e', _, rfl⟩ := y
  cases (s.eq s').2; cases e.symm.trans e'; rfl
theorem ChgOf.eq {r n n'} (x : ChgOf p r n) (y : ChgOf p r n') : n = n' := by
  obtain ⟨_, _, s, e⟩ := x; obtain ⟨_, _, s', e'⟩ := y; cases (s.eq s').2; exact Option.some.inj (e.symm.trans e')
theorem Val.fn {ν a b} (x : Val p ν a) (y : Val p ν b) : a = b := by
  cases x <;> cases y <;> try rfl
  case A.A s e _ _ s' e' => cases (s.eq s').2; exact Option.some.inj (e.symm.trans e')
  case nf.nf s e _ _ _ _ _ _ s' e' => obtain ⟨rfl, rfl⟩ := s.eq s'; cases e.symm.trans e'; rfl
  all_goals (rename_i u _ v; rw [u.eq v])
variable (F : Forms p)
include F
theorem Ver.eq {k v r f an e k' v' r' f' an' e'} (x : Ver p k v r f an e) (y : Ver p k' v' r' f' an' e') (h : v = v' ∨ r = r') :
    k = k' ∧ v = v' ∧ r = r' ∧ f = f' ∧ an = an' ∧ e = e' := by
  obtain ⟨_, _, a⟩ := id x; obtain ⟨_, _, b⟩ := id y
  cases F.one _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b) h
  exact ⟨F.once _ _ _ (.inl ⟨_, _, _, _, x⟩) (.inl ⟨_, _, _, _, y⟩), rfl, rfl, rfl, rfl, rfl⟩
variable {r : Nat} {d : PD} (h : Has p r d)
include h
theorem Has.ordE : shOrd p.x r = d.ord := by
  unfold shOrd; rw [find_one h.ev.2 fun b m s => ?_]; · simp
  split at s
  · split at s
    · exact F.one _ m _ h.ev.2 (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.planE : shPlan p.x r = some (d.ins, d.outs, d.pub, d.cap, d.chg, d.len, d.ext, d.ord) := by
  obtain ⟨tip, m⟩ := h.ev.1
  unfold shPlan; rw [find_one m fun b mb s => ?_]; · simp [h.ordE F]
  split at s
  · split at s
    · exact F.one _ mb _ m (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.hkE (i) : shHk p.x r i = .n ((d.hk[i]?).getD 0 : Nat) := by
  obtain ⟨tip, m⟩ := h.ev.1
  unfold shHk; rw [find_one m fun b mb s => ?_]; · simp
  split at s
  · split at s
    · exact F.one _ mb _ m (beq_iff_eq.1 ‹_›).symm
    · cases s
  · cases s
theorem Has.packE {k v f an e} (x : Ver p k v r f an e) :
    shPack p.x v = packD p.x r f an (d.ins, d.outs, d.pub, d.cap, d.chg, d.len, d.ext, d.ord) := by
  obtain ⟨_, _, m⟩ := x; have m := List.mem_of_getElem? m
  unfold shPack; rw [find_one m fun b mb s => ?_]; · simp [h.planE F]
  split at s
  · split at s
    · exact F.one _ mb _ m (.inl (beq_iff_eq.1 ‹_›).symm)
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
    noteAt p.w (.out r i) = some n ∧ n.v = .ofNat y.2.1 ∧ KeyIs p y.1 d.hk[i]? n.pk := by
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
    noteAt p.w (.out r i) = some n ∧ n.v = .ofNat y.2.1 ∧ KeyIs p y.1 d.hk[i]? n.pk := by
  have e0 := h.at (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 e).1 d.ins.length)
  have e1 := List.getElem?_eq_getElem (h.perm.2.1 ▸ (List.getElem?_eq_some_iff.1 e0).1 : _ < (wired d.pl).length)
  obtain ⟨sp, u, y', v⟩ := h.out _ i _ _ e0 e1
  cases e.symm.trans v.1
  exact ⟨_, ⟨_, _, _, _, h.shut, e1, sp, rfl⟩, u, v.2⟩
omit h
theorem plain_ev {x e} (g : inPlain x = true) (m : e ∈ x) : match e with
    | .prove _ _ _ _ _ _ _ ok | .block _ _ _ _ _ true ok | .agg _ _ _ _ _ ok => ok = true | _ => True := by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 g).2 e m
  split
  · simp only [Bool.and_eq_true] at this; exact this.1
  · exact this
  · exact this
  · trivial
theorem pack_or (g : inPlain p.x = true) (v) : (∃ k r f an e, Ver p k v r f an e) ∨ shPack p.x v = .w (3 * v + 2) := by
  unfold shPack
  cases e : List.findSome? _ p.x with
  | none => exact .inr rfl
  | some y =>
    obtain ⟨b, m, h⟩ := List.exists_of_findSome?_eq_some e
    split at h
    · split at h
      · cases beq_iff_eq.1 ‹_›; cases (plain_ev g m :)
        obtain ⟨k, m⟩ := List.mem_iff_getElem?.1 m
        exact .inl ⟨k, _, _, _, _, _, _, m⟩
      · cases h
    · cases h

/-- places of shown words -/
inductive Plc | A (r j : Nat) | g (r t : Nat) (b : Bool) | rcm (r t : Nat) | cmF (r : Nat) | rcmF (r : Nat) | memo (r i : Nat)
  | pw (r : Nat) | relV (r : Nat) | relO (k : Nat) | pk (a : Acct)
inductive Nm (p : KP P two R accts roles) : Plc → N → Prop
  | A {r j} : Nm p (.A r j) (.A r j)
  | cm {r t} : Nm p (.g r t false) (.cm r t)
  | pad {r t} : Nm p (.g r t true) (.pad r t)
  | nf {r t k v f an e} (b : Bool) : Ver p k v r f an e → Nm p (.g r t b) (.nf r t (e + b.toNat))
  | rcm {r t} : Nm p (.rcm r t) (.rcm r t)
  | cmF {r k v f an e} : Ver p k v r f an e → Nm p (.cmF r) (.cmF r f)
  | rcmF {r : Nat} : Nm p (.rcmF r) (.rcmF r)
  | memo {r i} : Nm p (.memo r i) (.memo r i)
  | relV {r k v f an e} : Ver p k v r f an e → Nm p (.relV r) (.rel (k + 1))
  | pw {r k v f an e} : Ver p k v r f an e → Nm p (.pw r) (.pw (k + 1))
  | relO {k v l} : p.x[k]? = some (.offer v l) → Nm p (.relO k) (.rel (k + 1))
  | relA {k v t op l} : Agg p k v t op l → Nm p (.relO k) (.rel (k + 1))
  | pk {a} : Nm p (.pk a) (.pk a)
def PV (p : KP P two R accts roles) (h : Nat) (s : Plc) (a : Term) : Prop := ∃ ν, Nm p s ν ∧ Shown p h ν ∧ Val p ν a
theorem PV.vals {h s a} (x : PV p h s a) : Vals p h a := let ⟨ν, _, u, v⟩ := x; ⟨ν, u, v⟩
theorem Vals.pv {h a} (x : Vals p h a) : ∃ s, PV p h s a := by
  obtain ⟨ν, u, v⟩ := x
  have : ∃ s, Nm p s ν := by
    cases ν with
    | nf r t e => obtain ⟨_, _, ⟨_, _, _, _, _, _, _, y⟩, rfl | rfl⟩ := u; exact ⟨_, .nf false y⟩; exact ⟨_, .nf true y⟩
    | cmF => obtain ⟨_, _, _, _, _, _, _, _, y⟩ := u; exact ⟨_, .cmF y⟩
    | rel => obtain ⟨_, rfl, ⟨_, _, _, _, _, _, _, _, _, y⟩ | ⟨_, _, _, y⟩ | ⟨⟨_, _, _, _, y⟩, _⟩⟩ := u; exact ⟨_, .relV y⟩; exact ⟨_, .relO y⟩; exact ⟨_, .relA y⟩
    | pw => obtain ⟨_, rfl, _, _, _, _, _, _, _, _, y⟩ := u; exact ⟨_, .pw y⟩
    | _ => exact ⟨_, by constructor⟩
  exact let ⟨s, n⟩ := this; ⟨s, ν, n, u, v⟩
theorem kind_clash {r t e a n} (x : Val p (.nf r t e) a) (y : OutAt p r t n) : False := by
  cases x with | nf _ s u v =>
  obtain ⟨_, _, _, _, s', u', v', _⟩ := y
  cases (s.eq s').2; cases u.symm.trans u'; cases v.symm.trans v'
include F
theorem PV.fn {h h' s a b} (x : PV p h s a) (y : PV p h' s b) : a = b := by
  obtain ⟨ν, n, _, u⟩ := x; obtain ⟨μ, m, _, v⟩ := y
  cases n <;> cases m <;> try exact u.fn v
  case cm.nf => cases u; exact (kind_clash v ‹_›).elim
  case pad.nf => cases u; exact (kind_clash v ‹_›).elim
  case nf.cm => cases v; exact (kind_clash u ‹_›).elim
  case nf.pad => cases v; exact (kind_clash u ‹_›).elim
  all_goals (rename_i s _ _ _ _ _ _ t _; obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eq F t (.inr rfl); exact u.fn v)
theorem PV.inj (T : Table p) {h s s' a} (x : PV p h s a) (y : PV p h s' a) : s = s' := by
  obtain ⟨ν, n, u, v⟩ := x; obtain ⟨μ, m, u', v'⟩ := y
  have e := T.inj h _ _ _ u u' v v'
  cases n <;> cases m <;> injection e <;> try (subst_vars; rfl)
  case nf.nf b s _ _ _ _ _ _ _ b' t e1 e2 e3 =>
    subst e1 e2; obtain ⟨_, _, _, _, _, rfl⟩ := s.eq F t (.inr rfl)
    cases b <;> cases b' <;> first | rfl | (simp at e3)
  case relV.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t; rfl
  case pw.pw s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t; rfl
  case relV.relO s _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; cases s.symm.trans t
  case relO.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t
  case relV.relA s _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, t⟩ := t; cases s.symm.trans t
  case relA.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; obtain ⟨_, s⟩ := s; cases s.symm.trans t
  all_goals (rename_i e; cases Nat.succ.inj e; rfl)
end DevicePrivacy.LedgerRules.Criterion
