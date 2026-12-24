import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Induction
import LedgerRules.GameWin
/-! Core-generic reductions: the Bool wins of the games are false under Prop hypotheses.
Led (ledger laws of one branch), CreditSound, NidInj, ClsInj, SameId, PlanMatch, Agrees, Cover. The tree facts come from the facts of witnessed chains. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List

section lists
variable {α : Type} [BEq α] [LawfulBEq α] {l xs r : List α}
theorem take?_cons (x : α) : take? l (x :: xs) = if l.contains x then take? (l.erase x) xs else none := by
  unfold take?; rw [foldlM_cons]; split <;> rfl
theorem take?_perm (h : take? l xs = some r) : l ~ xs ++ r := by
  induction xs generalizing l with
  | nil => cases h; exact .refl _
  | cons x xs ih =>
    rw [take?_cons] at h
    split at h
    · next c => exact (perm_cons_erase (by simpa using c)).trans ((ih h).cons x)
    · cases h
theorem take?_of_subperm (h : xs <+~ l) : ∃ r, take? l xs = some r := by
  induction xs generalizing l with
  | nil => exact ⟨l, rfl⟩
  | cons x xs ih =>
    have m : x ∈ l := h.subset (.head _)
    rw [take?_cons, ite_eq_left (by simpa using m)]
    exact ih ((subperm_cons x).1 ((perm_cons_erase m).subperm_left.1 h))
theorem take?_subperm (h : take? l xs = some r) : xs <+~ l :=
  (take?_perm h).subperm_left.2 (sublist_append_left xs r).subperm
theorem take?_isSome : (take? l xs).isSome = true ↔ xs <+~ l :=
  ⟨fun h => let ⟨_, e⟩ := Option.isSome_iff_exists.1 h; take?_subperm e,
   fun h => let ⟨_, e⟩ := take?_of_subperm h; e ▸ rfl⟩
theorem same_iff : same l xs = true ↔ l ~ xs := by
  unfold same
  constructor
  · intro h
    cases e : take? l xs with
    | none => simp [e] at h
    | some r => simp [e] at h; subst h; simpa using take?_perm e
  · intro h
    obtain ⟨r, e⟩ := take?_of_subperm h.symm.subperm
    have := (h.symm.trans (take?_perm e)).length_eq
    simp [e, length_eq_zero_iff.1 (show r.length = 0 by simp at this; simp [this])]
theorem nodup_eraseDups (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [eraseDups_cons, nodup_cons]
      exact ⟨by simp, ih _ (h ▸ Nat.lt_succ_of_le (length_filter_le _ _)) _ rfl⟩
omit [BEq α] [LawfulBEq α] in
theorem subperm_flatMap {β} {a b : List α} (h : a ~ b) (f : α → List β) {s t : List β} :
    (s <+~ a.flatMap f ↔ s <+~ b.flatMap f) ∧ (a.flatMap f <+~ t ↔ b.flatMap f <+~ t) :=
  ⟨(h.flatMap_right f).subperm_left, (h.flatMap_right f).subperm_right⟩
omit [BEq α] [LawfulBEq α] in
theorem mem_subs : xs ∈ subs l ↔ xs <+ l := by
  induction l generalizing xs with
  | nil => simp [subs]
  | cons a l ih => simp only [subs, mem_append, mem_map, ih, sublist_cons_iff]; grind
omit [BEq α] [LawfulBEq α] in
theorem perm_sum_int {a b : List Int} (h : a ~ b) : a.sum = b.sum := by
  induction h <;> simp_all
  omega
end lists

variable {W : Type} [DecidableEq W] {c : Core W}
def Exec.made (x : Exec c) : List (W × Nat) := x.mv.outs ++ x.mv.chg
def made (xs : List (Exec c)) : List (W × Nat) := xs.flatMap Exec.made
def spent (xs : List (Exec c)) : List W := (xs.flatMap (·.mv.ins)).map c.nid
def unspent (xs : List (Exec c)) : List (W × Nat) := (made xs).filter fun s => s.1 ∉ spent xs
def outflow (xs : List (Exec c)) : Int := (xs.map fun x => x.head.pub + (x.head.fee : Int)).sum

/-- the ledger laws of one branch (oldest first) -/
structure Led (xs : List (Exec c)) : Prop where
  born : ∀ a x b, xs = a ++ x :: b → ∀ m ∈ x.mv.ins, sv m ∈ made a
  sN : (spent xs).Nodup
  mN : ((made xs).map Prod.fst).Nodup
  bal : ∀ x ∈ xs, total x.mv.ins = totalS x.mv.outs + totalS x.mv.chg + x.head.pub + x.head.fee
  tN : (xs.map (·.head.txid)).Nodup

variable (E : Env W) (w : World c)
/-- shape of the block tree (from Wch) -/
structure Tree : Prop where
  anc : ∀ n ∈ w.nodes, ∀ u ∈ n.path, ∃ n', w.nodes[u]? = some n' ∧ n.exec = n'.exec ++ after n u
  frs : ∀ n ∈ w.nodes, ∀ x ∈ n.exec, ∃ n' ∈ w.nodes, x ∈ fresh n'
def Leds : Prop := ∀ n ∈ w.nodes, Led n.exec
/-- a credited note is the account's, made and not spent at the node of the credit -/
def CreditSound : Prop := ∀ y ∈ w.credits, ∀ n, w.nodes[y.2.2]? = some n →
  c.owner y.2.1 = pkOf c E y.1 ∧ sv y.2.1 ∈ made n.exec ∧ c.nid y.2.1 ∉ spent n.exec
def CreditIn : Prop := ∀ y ∈ w.credits, y.2.1 ∈ allNotes w
def NidInj : Prop := ∀ a ∈ allNotes w, ∀ b ∈ allNotes w, c.nid a = c.nid b → a = b
def ClsInj : Prop := ∀ n ∈ w.nodes, ∀ x ∈ w.credits, ∀ y ∈ w.credits, x.2.2 ∈ n.path → y.2.2 ∈ n.path →
  x.1 = y.1 → c.cls x.2.1 = c.cls y.2.1 → x.2.1 = y.2.1
def SameId : Prop := ∀ n ∈ w.nodes, ∀ n' ∈ w.nodes, ∀ x ∈ n.exec, ∀ y ∈ n'.exec, x.head.txid = y.head.txid →
  x.head.pub = y.head.pub ∧ x.head.memo = y.head.memo ∧ x.head.ext = y.head.ext ∧ x.mv.ins ~ y.mv.ins ∧ x.mv.outs ~ y.mv.outs
def PlanMatch : Prop := ∀ n ∈ w.nodes, ∀ x ∈ n.exec, ∀ (i : Nat) r, w.plan? i = some r → r.id = some x.head.txid →
  x.head.memo = r.req.memo ∧ x.mv.outs ~ (c.made r.plan x.head.fee).1.map sv ∧ x.mv.chg ~ (c.made r.plan x.head.fee).2.map sv
/-- the transaction does what the display says -/
structure Agrees (x : Exec c) (D : Display c.Note W) : Prop where
  txid : D.txid = x.head.txid
  pub : D.pub = x.head.pub
  memo : D.memo = x.head.memo
  ext : D.ext = x.head.ext
  last : ∀ e, D.last = some e → x.epoch ≤ e
  net : total D.ins = total D.outs + total D.chg.toList + D.net
  chg : ∀ k, D.chg = some k → x.head.fee ≤ D.cap ∧ c.owner (c.atFee k x.head.fee) = c.owner k ∧
    c.value (c.atFee k x.head.fee) + x.head.fee = c.value k ∧ pos x.mv.chg = pos [sv (c.atFee k x.head.fee)]
  none : D.chg = none → 0 < D.rest
  ins : D.ins <+~ x.mv.ins
  outs : (D.outs ++ D.conds).map sv <+~ x.mv.outs
  /-- not shown: all actions less the shown ones, or the same with outputs of value 0 left out -/
  rest : x.mv.ins.length + x.mv.outs.length ≤ D.rest + D.ins.length + D.outs.length + D.conds.length ∨
    x.mv.ins.length + (pos x.mv.outs).length ≤ D.rest + D.ins.length + (pos ((D.outs ++ D.conds).map sv)).length
def need (x : Exec c) : List (Nat × c.Note) := x.mv.ins.filterMap fun m => (honestAcct E w m).map fun a => (a.1, m)
/-- presses Ds cover every honest input and coin of x; nothing is counted twice -/
structure Cover (x : Exec c) (Ds : List (Nat × Display c.Note W)) : Prop where
  sub : Ds <+~ w.presses
  agree : ∀ y ∈ Ds, Agrees x y.2
  all : need E w x <+~ Ds.flatMap fun y => y.2.ins.map fun m => (y.1, m)
  coin : x.head.ext.coin % 2 = 1 → ∃ y ∈ Ds, y.1 = coinOwner x.head.ext.coin
  ins : Ds.flatMap (·.2.ins) <+~ x.mv.ins
  outs : Ds.flatMap (fun y => y.2.outs.map sv) <+~ x.mv.outs
  chg : (Ds.filter (·.2.chg.isSome)).length ≤ 1
  net : Ds.Pairwise fun y z => y.1 = z.1 → 0 < y.2.net → 0 < z.2.net → False
def Covered : Prop := ∀ n ∈ w.nodes, ∀ x ∈ n.exec, ∃ Ds, Cover E w x Ds
variable {E w}

theorem made_append (a b : List (Exec c)) : made (a ++ b) = made a ++ made b := flatMap_append
theorem spent_append (a b : List (Exec c)) : spent (a ++ b) = spent a ++ spent b := by simp [spent]
theorem mem_spent {xs : List (Exec c)} {s} : s ∈ spent xs ↔ ∃ x ∈ xs, ∃ m ∈ x.mv.ins, c.nid m = s := by
  simp only [spent, mem_map, mem_flatMap]; grind
theorem mem_made {xs : List (Exec c)} {s} : s ∈ made xs ↔ ∃ x ∈ xs, s ∈ x.made := mem_flatMap
theorem mem_unspent {xs : List (Exec c)} {s} : s ∈ unspent xs ↔ s ∈ made xs ∧ s.1 ∉ spent xs := by simp [unspent]
theorem totalS_append (a b : List (W × Nat)) : totalS (a ++ b) = totalS a + totalS b := by simp [totalS]
theorem totalS_perm {a b : List (W × Nat)} (h : a ~ b) : totalS a = totalS b := perm_sum_int (h.map _)
theorem totalS_sv (l : List c.Note) : totalS (l.map sv) = total l := by simp [totalS, total, sv, Function.comp_def]
theorem totalS_nonneg (a : List (W × Nat)) : 0 ≤ totalS a := by
  induction a with
  | nil => simp [totalS]
  | cons x a ih => simp [totalS] at *; omega
theorem totalS_subperm {a b : List (W × Nat)} (h : a <+~ b) : totalS a ≤ totalS b := by
  obtain ⟨r, e⟩ := take?_of_subperm h
  have := totalS_nonneg r
  rw [totalS_perm (take?_perm e), totalS_append]; omega

theorem Led.pre {a b : List (Exec c)} (h : Led (a ++ b)) : Led a where
  born p x q e := h.born p x (q ++ b) (by simp [e])
  sN := by have := h.sN; rw [spent_append] at this; exact this.of_append_left
  mN := by have := h.mN; rw [made_append, map_append] at this; exact this.of_append_left
  bal x hx := h.bal x (mem_append_left _ hx)
  tN := by have := h.tN; rw [map_append] at this; exact this.of_append_left
/-- every input of the branch is a note made before the last transaction -/
theorem Led.born_init {a : List (Exec c)} {x} (h : Led (a ++ [x])) {y} (hy : y ∈ a ++ [x]) {m} (hm : m ∈ y.mv.ins) :
    sv m ∈ made a := by
  rcases mem_append.1 hy with hy | hy
  · obtain ⟨p, q, rfl⟩ := append_of_mem hy
    rw [made_append]; exact mem_append_left _ (h.born p y (q ++ [x]) (by simp) m hm)
  · cases mem_singleton.1 hy; exact h.born a x [] rfl m hm
theorem Led.born_all {xs : List (Exec c)} (h : Led xs) {y} (hy : y ∈ xs) {m} (hm : m ∈ y.mv.ins) : sv m ∈ made xs := by
  obtain ⟨p, q, rfl⟩ := append_of_mem hy
  rw [made_append]; exact mem_append_left _ (h.born p y q rfl m hm)
theorem Led.unspent_nodup {xs : List (Exec c)} (h : Led xs) : (unspent xs).Nodup := (h.mN.of_map _).filter _

/-- the multiset ledger of the games never fails, holds the unspent notes, and these are worth the pool -/
theorem Led.live_ok {xs : List (Exec c)} (h : Led xs) :
    ∃ l, live xs = some l ∧ l ~ unspent xs ∧ outflow xs + totalS l = 0 := by
  induction xs using reverseRecOn with
  | nil => exact ⟨[], rfl, .refl _, rfl⟩
  | append_singleton a x ih =>
    obtain ⟨l, e, p, s⟩ := ih h.pre
    have sN := h.sN
    have mN := h.mN
    rw [spent_append, nodup_append] at sN
    rw [made_append, map_append, nodup_append] at mN
    have sx : spent [x] = x.mv.ins.map c.nid := by simp [spent]
    have mx : made [x] = x.made := by simp [made]
    rw [sx] at sN; rw [mx] at mN
    have bx : ∀ m ∈ x.mv.ins, sv m ∈ made a := fun m hm => h.born_init (by simp) hm
    have nd : (x.mv.ins.map sv).Nodup := Nodup.of_map Prod.fst (by rw [map_map]; exact sN.2.1)
    obtain ⟨r, er⟩ := take?_of_subperm (subperm_of_subset nd fun s hs => by
      obtain ⟨m, hm, rfl⟩ := mem_map.1 hs
      exact p.symm.subset (mem_unspent.2 ⟨bx m hm, fun g => sN.2.2 _ g _ (mem_map_of_mem hm) rfl⟩) : _ <+~ l)
    have q := take?_perm er
    have lN := nodup_append.1 (q.nodup_iff.1 (p.nodup_iff.2 h.pre.unspent_nodup))
    refine ⟨r ++ x.mv.outs ++ x.mv.chg, ?_, ?_, ?_⟩
    · unfold live at e ⊢; rw [foldlM_append, e]; simp [er]
    · rw [append_assoc, unspent, made_append, mx, filter_append]
      refine Perm.append ((perm_ext_iff_of_nodup lN.2.1 ((mN.1.of_map _).filter _)).2 fun s => ?_) (Perm.of_eq ?_)
      · have u : s ∈ x.mv.ins.map sv ∨ s ∈ r ↔ s ∈ made a ∧ s.1 ∉ spent a := by
          rw [← mem_append, ← q.mem_iff, p.mem_iff, mem_unspent]
        simp only [mem_filter, decide_eq_true_eq, spent_append, sx, mem_append, not_or]
        constructor
        · intro hs
          obtain ⟨u1, u2⟩ := u.1 (.inr hs)
          refine ⟨u1, u2, fun g => ?_⟩
          obtain ⟨m, hm, g⟩ := mem_map.1 g
          exact lN.2.2 _ (mem_map_of_mem hm) _ hs (inj_on_of_nodup_map mN.1 (bx m hm) u1 g)
        · rintro ⟨u1, u2, u3⟩
          refine (u.2 ⟨u1, u2⟩).resolve_left fun g => u3 ?_
          obtain ⟨m, hm, rfl⟩ := mem_map.1 g
          exact mem_map_of_mem hm
      · refine (filter_eq_self.2 fun s hs => ?_).symm
        rw [decide_eq_true_eq]; intro g
        obtain ⟨y, hy, m, hm, g⟩ := mem_spent.1 g
        exact mN.2.2 _ (mem_map_of_mem (h.born_init hy hm)) _ (mem_map_of_mem hs) g
    · have b := h.bal x (by simp)
      have := totalS_perm q
      simp only [totalS_append, totalS_sv] at this ⊢
      simp only [outflow, map_append, sum_append, map_cons, map_nil, sum_cons, sum_nil] at s ⊢
      omega

variable {mde : Mode}
theorem win_false {g} (h : ∀ t n, w.nodes[t]? = some n → winAt E w t n g = false) : win mde E w g = false := by
  unfold win
  rw [Bool.and_eq_false_iff]; right
  rw [any_eq_false]
  rintro ⟨n, t⟩ hx
  simp [h t n (mem_zipIdx_iff_getElem?.1 hx)]
theorem win_at {g} (h : win mde E w g = true) : (g.classI || g == .key || if g.ever then fair0 mde w else fair mde w) = true ∧ ∃ t n, w.nodes[t]? = some n ∧ winAt E w t n g = true := by
  unfold win at h
  rw [Bool.and_eq_true, any_eq_true] at h
  obtain ⟨f, ⟨n, t⟩, hx, h⟩ := h
  exact ⟨f, t, n, mem_zipIdx_iff_getElem?.1 hx, h⟩
theorem fresh_sub {n : Node c} {x} (h : x ∈ fresh n) : x ∈ n.exec := (mem_filter.1 h).1
theorem planAt_some {x : Exec c} {r} (h : planAt w x = some r) : ∃ i, w.plan? i = some r ∧ r.id = some x.head.txid := by
  obtain ⟨i, hi, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, p, _⟩ := findIdx?_eq_some_iff_getElem.1 hi
  refine ⟨i, e, ?_⟩
  simp only [World.plan?, getElem?_eq_getElem l, Option.join_some] at e
  simpa [e] using p
theorem acctOf_some {k a} (h : acctOf c E k = some a) : a ∈ E.accts ∧ pkOf c E a = k :=
  ⟨mem_of_find?_eq_some h, by simpa using find?_some h⟩
theorem honestAcct_some {m a} (h : honestAcct E w m = some a) : a ∈ E.accts ∧ pkOf c E a = c.owner m ∧ a.1 ∉ w.bad :=
  let ⟨e, b⟩ := Option.filter_eq_some_iff.1 h; ⟨(acctOf_some e).1, (acctOf_some e).2, by simpa using b⟩
theorem ins_allNotes (T : Tree w) {n} (hn : n ∈ w.nodes) {x} (hx : x ∈ n.exec) {m} (hm : m ∈ x.mv.ins) : m ∈ allNotes w := by
  obtain ⟨n', a, b⟩ := T.frs n hn x hx
  simp only [allNotes, mem_append, mem_flatMap]
  exact .inl (.inr ⟨n', a, x, b, hm⟩)

theorem no_balance (L : Leds w) : win mde E w .balance = false := win_false fun t n h => by
  simp only [winAt, any_eq_false]
  intro x hx
  simpa using (L n (mem_of_getElem? h)).bal x (fresh_sub hx)
theorem no_oneSpend (L : Leds w) : win mde E w .oneSpend = false := win_false fun t n h => by
  obtain ⟨l, e, _⟩ := (L n (mem_of_getElem? h)).live_ok
  simp [winAt, e]
theorem filter_le_one {α β} [DecidableEq β] {l : List α} {f : α → β} (h : (l.map f).Nodup) (b : β) :
    (l.filter fun x => f x == b).length ≤ 1 := by
  have := nodup_iff_count_le_one.1 h b
  rwa [count, countP_map, countP_eq_length_filter] at this
theorem no_once (L : Leds w) : win mde E w .once = false := win_false fun t n h => by
  simp only [winAt, any_eq_false]
  rintro ⟨p, D⟩ _
  have := filter_le_one (L n (mem_of_getElem? h)).tN D.txid
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _ g; omega
theorem no_phantom (L : Leds w) (C : CreditSound E w) : win mde E w .phantom = false := win_false fun t n h => by
  obtain ⟨l, e, p, _⟩ := (L n (mem_of_getElem? h)).live_ok
  simp only [winAt, any_eq_false, e]
  intro y hy
  by_cases q : y.2.2 = t
  · obtain ⟨a, b, d⟩ := C y hy n (q ▸ h)
    simp [a, p.symm.subset (mem_unspent.2 ⟨b, d⟩)]
  · simp [q]
/-- a held note is unspent on the branch -/
theorem held_unspent (T : Tree w) (C : CreditSound E w) (I : CreditIn w) (J : NidInj w) {n} (hn : n ∈ w.nodes)
    {y} (hy : y ∈ held w n) : sv y.2.1 ∈ unspent n.exec := by
  simp only [held, mem_filter, Bool.and_eq_true, all_eq_true, contains_iff_mem, Bool.not_eq_true'] at hy
  obtain ⟨hy, ⟨_, pa⟩, af⟩ := hy
  obtain ⟨n', e, q⟩ := T.anc n hn _ pa
  obtain ⟨_, b, d⟩ := C y hy n' e
  refine mem_unspent.2 ⟨by rw [q, made_append]; exact mem_append_left _ b, fun g => ?_⟩
  rw [q, spent_append] at g
  obtain ⟨x, hx, m, hm, g⟩ := mem_spent.1 ((mem_append.1 g).resolve_left d)
  have := J _ (ins_allNotes T hn (mem_filter.1 hx).1 hm) _ (I y hy) g
  simpa [← this, hm] using af x hx
theorem no_supply (T : Tree w) (L : Leds w) (C : CreditSound E w) (I : CreditIn w) (J : NidInj w) :
    win mde E w .supply = false := win_false fun t n h => by
  have hn := mem_of_getElem? h
  obtain ⟨l, _, p, s⟩ := (L n hn).live_ok
  have al : ∀ m ∈ ((held w n).map (·.2.1)).eraseDups, m ∈ allNotes w ∧ sv m ∈ l := fun m hm => by
    obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_eraseDups.1 hm)
    exact ⟨I y (mem_filter.1 hy).1, p.symm.subset (held_unspent T C I J hn hy)⟩
  have := totalS_subperm (subperm_of_subset (l₂ := l)
    ((nodup_eraseDups _).map_on fun a ha b hb e => J a (al a ha).1 b (al b hb).1 (congrArg Prod.fst e))
    fun s hs => by obtain ⟨m, hm, rfl⟩ := mem_map.1 hs; exact (al m hm).2)
  rw [totalS_sv] at this
  simp only [winAt, decide_eq_false_iff_not]
  unfold outflow at s; omega
theorem no_twin (J : ClsInj w) : win mde E w .twin = false := win_false fun t n h => by
  simp only [winAt, any_eq_false, Bool.not_eq_true]
  intro x hx y hy
  have := J n (mem_of_getElem? h) x hx y hy
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Bool.and_eq_true, contains_iff_mem, beq_iff_eq, bne_iff_ne]
  exact fun ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩ => e (this a b d f)
theorem plansOf_iff {id x r} : (x, r) ∈ plansOf w id ↔ w.plan? r = some x ∧ x.id = some id := by
  simp only [plansOf, World.planL, World.plan?, mem_filter, mem_filterMap, beq_iff_eq, Option.join_eq_some_iff,
    Option.map_eq_some_iff]
  exact and_congr_left' ⟨fun ⟨⟨_, _⟩, a, _, b, e⟩ => by cases e; cases b; exact mem_zipIdx_iff_getElem?.1 a,
    fun a => ⟨(_, _), mem_zipIdx_iff_getElem?.2 a, _, rfl, rfl⟩⟩
theorem take?_all {α : Type} [BEq α] [LawfulBEq α] {l xs : List α} (h : l ~ xs) (b : Bool) : ∃ k, take? l xs = some k ∧ (¬ b = true ∨ k.isEmpty = true) :=
  let ⟨k, e, g⟩ := (Option.any_eq_true _ _).1 (same_iff.2 h); ⟨k, e, .inr g⟩
theorem no_nm (J : NidInj w) (S : SameId w) (M : PlanMatch w) : win mde E w .nm = false := win_false fun t n h => by
  have hn := mem_of_getElem? h
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.or_eq_true, Bool.and_eq_true, any_eq_true, Option.any_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true', Bool.eq_false_iff, same_iff]
  rintro (⟨_, a, ha, b, hb, ⟨⟨ne, e⟩, _⟩, _⟩ | ⟨x, hx, ⟨n', hn', y, hy, e, g⟩ | ⟨⟨r, i⟩, e, g⟩⟩)
  · exact ne (J a ha b hb e)
  · obtain ⟨a, b, d, f, k⟩ := S n hn n' hn' x (fresh_sub hx) y (fresh_sub hy) e
    exact g ⟨⟨⟨⟨a, b⟩, d⟩, f⟩, k⟩
  · obtain ⟨u, v⟩ := plansOf_iff.1 e
    obtain ⟨a, b, d⟩ := M n hn x (fresh_sub hx) i r u v
    exact g ⟨⟨a, take?_all b _⟩, take?_all d _⟩

theorem pos_append (a b : List (W × Nat)) : pos (a ++ b) = pos a ++ pos b := filter_append ..
theorem agrees_of {x : Exec c} {D} (h : Agrees x D) : agrees x D = true := by
  obtain ⟨i, ei⟩ := take?_of_subperm h.ins
  obtain ⟨k, ek⟩ := take?_of_subperm h.outs
  have li := (take?_perm ei).length_eq
  have lk := (take?_perm ek).length_eq
  have lp : (pos x.mv.outs).length = (pos (_ ++ k)).length := ((take?_perm ek).filter _).length_eq
  have lq : (pos k).length ≤ k.length := length_filter_le _ _
  have rs := h.rest
  rw [pos_append] at lp
  simp only [length_append, length_map] at li lk lp
  have la : D.last.all (x.epoch ≤ ·) = true := by
    cases e : D.last with
    | none => rfl
    | some y => simpa using h.last y e
  simp only [agrees, ei, ek, la, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨h.txid, h.pub⟩, h.memo⟩, h.ext⟩, trivial⟩, h.net⟩, ?_⟩, by omega⟩
  cases e : D.chg with
  | none => simpa using h.none e
  | some y => obtain ⟨a, b, d, f⟩ := h.chg y e; simp [a, b, d, f]
theorem filter_le_one_of_pairwise {α} {l : List α} {p : α → Bool} (h : l.Pairwise fun a b => p a = true → p b = true → False) :
    (l.filter p).length ≤ 1 := by
  have := pairwise_filter.2 h
  match e : l.filter p with
  | [] | [_] => simp
  | a :: b :: r => rw [e] at this; exact ((pairwise_cons.1 this).1 b (.head _)).elim
theorem approved_of {x : Exec c} {Ds} (h : Cover E w x Ds) : approved E w x = true := by
  have s := h.sub.filter fun y => agrees x y.2
  rw [filter_eq_self.2 fun D hD => agrees_of (h.agree D hD)] at s
  obtain ⟨Es, q, s⟩ := s
  simp only [approved, any_eq_true, Bool.and_eq_true, take?_isSome, decide_eq_true_eq]
  refine ⟨Es, mem_subs.2 s, ⟨⟨⟨⟨(q.flatMap_right _).subperm_left.2 h.all, ?_⟩, (q.flatMap_right _).subperm_right.2 h.ins⟩,
    (q.flatMap_right _).subperm_right.2 h.outs⟩, ?_⟩, all_eq_true.2 fun y _ => decide_eq_true ?_⟩
  rotate_right
  · rw [(q.filter _).length_eq]
    exact filter_le_one_of_pairwise (h.net.imp fun g u v => by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at u v; exact g (u.1.trans v.1.symm) u.2 v.2)
  · rcases Nat.mod_two_eq_zero_or_one x.head.ext.coin with e | e
    · simp [e]
    · obtain ⟨y, m, u⟩ := h.coin e
      exact Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨y, q.symm.subset m, beq_iff_eq.2 u⟩))
  rw [(q.filter _).length_eq]
  refine Nat.le_trans ?_ h.chg
  rw [← countP_eq_length_filter, ← countP_eq_length_filter]
  refine countP_mono_left fun D _ g => ?_
  cases e : D.2.chg with
  | none => simp [e, total] at g
  | some y => rfl
theorem no_authority (h : Covered E w) : win mde E w .authority = false := win_false fun t n hn => by
  simp only [winAt, any_eq_false]
  intro x hx
  obtain ⟨Ds, d⟩ := h n (mem_of_getElem? hn) x (fresh_sub hx)
  simp [approved_of d]

/-- a won graft: a transaction makes a seal that names a plan's note, unexcused, and its own plan does not make it -/
theorem graft_read (h : win mde E w .graft = true) : fair0 mde w = true ∧ ∃ n ∈ w.nodes, ∃ x ∈ fresh n, ∃ s ∈ x.made,
    ∃ y ∈ w.names, ∃ r m, y.nid = s.1 ∧ y.src = some r ∧ y.note = some m ∧
      (.reveal (.plan r) ∉ w.ev ∧ m ∉ madeBy w x.head ∧
      ∀ z ∈ w.presses, z.2.txid = x.head.txid → ∀ q, w.plan? r = some q → q.p ≠ z.1) ∧
      (∃ q, w.plan? r = some q ∧ q.p ∉ w.bad ∧ (q.req.ext.coin = 0 ∨ q.req.ext.coin % 2 = 1)) ∧
      ∀ q, planAt w x = some q → m ∉ madeAll c q.plan x.head.fee := by
  obtain ⟨f, t, n, hn, h⟩ := win_at h
  simp only [winAt, any_eq_true, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨x, hx, s, hs, sr, m, e, ⟨k, g⟩, p⟩ := h
  have id : (nmS E w s).id = w.names.findIdx (·.nid == s.1) := by unfold nmS; dsimp only; split <;> rfl
  rw [id] at e
  have src : (nmS E w s).src = (w.names[w.names.findIdx (·.nid == s.1)]?).bind (·.src) := by
    unfold nmS; dsimp only; rw [e]
  rw [src] at sr k p
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  rw [hy] at sr k p
  obtain ⟨q0, sr, lv⟩ := sr
  obtain ⟨r, sr, hq⟩ := Option.bind_eq_some_iff.1 sr
  rw [sr] at k p
  have g : m ∉ madeBy w x.head := by simpa using g
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  refine ⟨f, n, mem_of_getElem? hn, x, hx, s, hs, _, getElem_mem l, r, m, by simpa using findIdx_getElem (w := l), sr, e,
    ⟨by simpa using k, g, fun z hz t q a b => any_eq_false.1 p z hz (by simp [t, a, b])⟩,
    ⟨q0, hq, by simpa using lv⟩, fun q a b => g ?_⟩
  obtain ⟨i, u, v⟩ := planAt_some a
  exact mem_eraseDups.2 (mem_flatMap.2 ⟨(q, i), plansOf_iff.2 ⟨u, v⟩, b⟩)

theorem flatMap_subperm {α β} {a b : List α} (h : a <+~ b) (f : α → List β) : a.flatMap f <+~ b.flatMap f := by
  obtain ⟨l, p, s⟩ := h
  refine ⟨l.flatMap f, p.flatMap_right f, ?_⟩
  clear p
  induction s with
  | slnil => exact .slnil
  | cons x s ih => exact ih.trans (sublist_append_right _ _)
  | cons_cons x s ih => exact ih.append_left _
theorem flatMap_subperm_left {α β} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a <+~ g a) : l.flatMap f <+~ l.flatMap g := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (h a (.head _)).append (ih fun b hb => h b (.tail _ hb))
/-- Cells 0..k-1 have inputs I and outputs O. R y s: press y was computed on the cells s. Ranges that meet are equal
    and of one party, and each cell with an honest input lies in a range that its owner pressed. -/
theorem cover_of_ranges {x : Exec c} (k : Nat) (I : Nat → List c.Note) (O : Nat → List (W × Nat))
    (R : Nat × Display c.Note W → List Nat → Prop) (nd : x.mv.ins.Nodup)
    (hI : x.mv.ins ~ (range k).flatMap I) (hO : x.mv.outs ~ (range k).flatMap O)
    (shape : ∀ y s, R y s → y ∈ w.presses ∧ s.Nodup ∧ (∀ j ∈ s, j < k) ∧ Agrees x y.2 ∧ y.2.ins ~ s.flatMap I ∧
      y.2.outs.map sv <+~ s.flatMap O ∧ (y.2.chg.isSome = true → k - 1 ∈ s))
    (tile : ∀ y s y' s', R y s → R y' s' → ∀ j ∈ s, j ∈ s' → s = s' ∧ y.1 = y'.1)
    (cov : ∀ j < k, ∀ m ∈ I j, ∀ a, honestAcct E w m = some a → ∃ y s, R y s ∧ y.1 = a.1 ∧ j ∈ s)
    (coin : x.head.ext.coin % 2 = 1 → ∃ y s, R y s ∧ y.1 = coinOwner x.head.ext.coin)
    (one : ∀ y s y' s', R y s → R y' s' → y.1 = y'.1 → 0 < y.2.net → 0 < y'.2.net → ∃ j ∈ s, j ∈ s') : ∃ Ds, Cover E w x Ds := by
  have pick : ∀ t ≤ k, ∃ Z : List ((Nat × Display c.Note W) × List Nat), (∀ z ∈ Z, R z.1 z.2) ∧
      (Z.Pairwise fun z _ => z.1.2.ins ≠ []) ∧ (x.head.ext.coin % 2 = 1 → ∃ z ∈ Z, z.1.1 = coinOwner x.head.ext.coin) ∧
      (Z.flatMap (·.2)).Nodup ∧ ∀ j < t, ∀ m ∈ I j, ∀ a, honestAcct E w m = some a → j ∈ Z.flatMap (·.2) := by
    intro t ht
    induction t with
    | zero =>
      by_cases o : x.head.ext.coin % 2 = 1
      · obtain ⟨y, s, r, u⟩ := coin o
        exact ⟨[(y, s)], by simpa using r, by simp, fun _ => ⟨_, .head _, u⟩, by simpa using (shape y s r).2.1, nofun⟩
      · exact ⟨[], nofun, .nil, fun g => (o g).elim, .nil, nofun⟩
    | succ t ih =>
      obtain ⟨Z, a, a', o, b, d⟩ := ih (by omega)
      by_cases q : ∀ m ∈ I t, ∀ a, honestAcct E w m = some a → t ∈ Z.flatMap (·.2)
      · exact ⟨Z, a, a', o, b, fun j hj => if e : j = t then e ▸ q else d j (by omega)⟩
      · simp only [Classical.not_forall] at q
        obtain ⟨m, hm, ac, mi, q⟩ := q
        obtain ⟨D, s, r, _, ts⟩ := cov t ht m hm ac mi
        obtain ⟨_, sn, _, _, di, _⟩ := shape D s r
        refine ⟨(D, s) :: Z, forall_mem_cons.2 ⟨r, a⟩,
          .cons (fun _ _ => ne_nil_of_mem (di.symm.subset (mem_flatMap.2 ⟨t, ts, hm⟩))) a', fun g => (o g).imp fun _ v => ⟨.tail _ v.1, v.2⟩,
          nodup_append.2 ⟨sn, b, fun j hj j' hj' e => ?_⟩, fun j hj n hn an mn => ?_⟩
        · obtain ⟨z, hz, g⟩ := mem_flatMap.1 hj'
          exact q (mem_flatMap.2 ⟨z, hz, (tile D s _ _ r (a z hz) j hj (e ▸ g)).1 ▸ ts⟩)
        · exact mem_append.2 (if e : j = t then .inl (e ▸ ts) else .inr (d j (by omega) n hn an mn))
  obtain ⟨Z, a, a', o, b, d⟩ := pick k (Nat.le_refl _)
  have sh := fun z hz => shape _ _ (a z hz)
  have U : Z.flatMap (·.2) <+~ range k := subperm_of_subset b fun j hj =>
    let ⟨z, hz, g⟩ := mem_flatMap.1 hj; mem_range.2 ((sh z hz).2.2.1 j g)
  have pi : (Z.map (·.1)).flatMap (·.2.ins) ~ (Z.flatMap (·.2)).flatMap I := by
    rw [flatMap_map, flatMap_assoc]; exact Perm.flatMap_left _ fun z hz => (sh z hz).2.2.2.2.1
  have si : (Z.map (·.1)).flatMap (·.2.ins) <+~ x.mv.ins := pi.subperm_right.2 (hI.subperm_left.2 (flatMap_subperm U I))
  refine ⟨Z.map (·.1), subperm_of_subset ?_ fun D hD => ?_, fun D hD => ?_, subperm_of_subset (nd.filterMap ?_) fun m hm => ?_,
    fun g => let ⟨z, m, u⟩ := o g; ⟨z.1, mem_map_of_mem m, u⟩, si, hO.subperm_left.2 (Subperm.trans ?_ (flatMap_subperm U O)),
    filter_le_one_of_pairwise (pairwise_map.2 ?_), pairwise_map.2 ((nodup_flatMap.1 b).2.imp_of_mem fun {z z'} hz hz' g e u v =>
      let ⟨_, m, m'⟩ := one _ _ _ _ (a z hz) (a z' hz') e u v; g m m')⟩
  · obtain ⟨l, q, s⟩ := si
    refine pairwise_map.2 (((pairwise_map.1 (nodup_flatMap.1 (q.nodup_iff.1 (nd.sublist s))).2).and a').imp fun {z z'} g e => ?_)
    obtain ⟨m, hm⟩ := exists_mem_of_ne_nil _ g.2
    exact g.1 hm (e ▸ hm)
  · obtain ⟨z, hz, rfl⟩ := mem_map.1 hD; exact (sh z hz).1
  · obtain ⟨z, hz, rfl⟩ := mem_map.1 hD; exact (sh z hz).2.2.2.1
  · intro m m' y u v
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨_, _, v⟩ := Option.map_eq_some_iff.1 v
    exact (congrArg Prod.snd v).symm
  · obtain ⟨m, hm', e0⟩ := mem_filterMap.1 hm
    obtain ⟨ac, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨j, hj, g⟩ := mem_flatMap.1 (hI.subset hm')
    obtain ⟨z, hz, jz⟩ := mem_flatMap.1 (d j (mem_range.1 hj) m g ac e)
    obtain ⟨y, s, r, p, js⟩ := cov j (mem_range.1 hj) m g ac e
    exact mem_flatMap.2 ⟨_, mem_map_of_mem hz, mem_map.2 ⟨m, (sh z hz).2.2.2.2.1.symm.subset (mem_flatMap.2 ⟨j, jz, g⟩),
      by rw [← p, (tile y s _ _ r (a z hz) j js jz).2]⟩⟩
  · rw [flatMap_map, flatMap_assoc]; exact flatMap_subperm_left fun z hz => (sh z hz).2.2.2.2.2.1
  · exact (nodup_flatMap.1 b).2.imp_of_mem fun {z z'} hz hz' g u v => g ((sh z hz).2.2.2.2.2.2 u) ((sh z' hz').2.2.2.2.2.2 v)
theorem Led.ins_nodup {xs : List (Exec c)} (h : Led xs) {x} (hx : x ∈ xs) : x.mv.ins.Nodup :=
  (nodup_flatMap.1 (h.sN.of_map _)).1 x hx

/-- the display of a plain plan shows the request -/
structure Shows (r : PlanRec c) (D : Display c.Note W) : Prop where
  ins : D.ins ~ r.req.ins.map (·.2)
  rest : D.rest = 0
  conds : D.conds = []
  pub : D.pub = r.req.pub
  net : D.net = r.req.pub
  cap : D.cap = r.req.cap
  chg : ∃ k, D.chg = some k ∧ c.owner k = r.req.chg
  memo : D.memo = r.req.memo
  ext : D.ext = r.req.ext
  paid : (split r.req.chg ((r.req.chg, r.req.cap) :: r.req.outs.map fun x => (x.1, x.2.1))).1 ~
    (split r.req.chg ((D.chg.toList ++ D.outs).map fun m => (c.owner m, c.value m))).1
  kept : (split r.req.chg ((r.req.chg, r.req.cap) :: r.req.outs.map fun x => (x.1, x.2.1))).2 =
    (split r.req.chg ((D.chg.toList ++ D.outs).map fun m => (c.owner m, c.value m))).2
  made : pos (D.outs.map sv) ~ pos ((c.made r.plan 0).1.map sv)
  own : pos ((r.outs.filterMap id).map sv) <+~ D.outs.map sv
variable (E w) in
structure Faithful : Prop where
  plan : ∀ (i : Nat) r, w.plan? i = some r → r.closed = true →
    ∃ D ss, c.sign (E.seed r.p) (c.sreq r.plan r.p) = some (D, ss) ∧ Shows r D
  pack : ∀ k, some k ∈ w.packs → ∀ (i : Nat) r, k.plan = some i → w.plan? i = some r →
    (c.packTxs k.pack).map (fun x => some (c.head x).txid) = [r.txid]
theorem of_zipL {α} {l : List (Option α)} {x i} (h : (x, i) ∈ l.zipIdx.filterMap fun y => y.1.map (·, y.2)) :
    l[i]? = some (some x) := by
  obtain ⟨⟨a, j⟩, u, v⟩ := mem_filterMap.1 h
  obtain ⟨b, rfl, e⟩ := Option.map_eq_some_iff.1 v
  cases e; exact mem_zipIdx_iff_getElem?.1 u
theorem no_faithful (h : Faithful E w) : win mde E w .faithful = false := win_false fun t n _ => by
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.and_eq_true, Bool.or_eq_true, any_eq_true, Option.any_eq_true, bne_iff_ne]
  rintro ⟨_, ⟨⟨r, i⟩, hr, b, g⟩ | ⟨⟨k, v⟩, hk, r, e, g⟩⟩
  · obtain ⟨D, ss, e, s⟩ := h.plan i r (by simp [World.plan?, of_zipL hr]) b
    obtain ⟨k, u, v⟩ := s.chg
    simp only [e, same_iff.2 s.ins, same_iff.2 s.paid, same_iff.2 s.made, take?_isSome.2 s.paid.subperm, take?_isSome.2 s.own,
      s.pub, s.memo, s.ext, s.kept, s.cap, s.rest, s.conds, s.net] at g
    simp at g; exact g.1 k u v
  · obtain ⟨i, a, b⟩ := Option.bind_eq_some_iff.1 e
    exact g (h.pack k (mem_of_getElem? (of_zipL hk)) i r a b)
end LedgerRules
