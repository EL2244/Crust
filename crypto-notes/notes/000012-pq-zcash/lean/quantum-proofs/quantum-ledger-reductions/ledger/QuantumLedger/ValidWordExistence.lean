import QuantumLedger.SingleWitness
/-! What EXISTENCE of a valid word for each form gives under BIND: no equal cm, no leaf spent twice, no Sup. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

theorem sum_le_of_sub {α : Type} {l l' : List α} (f : α → ℕ) (nd : l.Nodup) (sub : l ⊆ l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨m, pm, sl⟩ := nd.subperm sub
  rw [← (pm.map f).sum_eq]
  exact (sl.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem sum_filterMap {α β : Type} (l : List α) (g : α → Option β) (v : β → ℕ) :
    ((l.filterMap g).map v).sum = (l.map fun a => (g a).elim 0 v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h, ih]
theorem either {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    R a b ∨ R b a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases lt_trichotomy i j with c | rfl | c
  exacts [.inl (List.pairwise_iff_getElem.mp h i j hi hj c), absurd rfl ne, .inr (List.pairwise_iff_getElem.mp h j i hj hi c)]
theorem pool_eq (vi vo : P.Leaf → ℕ) (Z : List P.Item) (h : ∀ u ∈ Z, (∑ i ∈ Finset.range u.1.f.sd.n, vi (u, i) : ℕ) =
    ((∑ j ∈ Finset.range u.1.f.sd.n, vo (u, j) : ℕ) : ℤ) + u.1.f.fee + u.1.f.sd.vbal) :
    pool (chain Z) = (((leaves Z).map vo).sum : ℕ) - (((leaves Z).map vi).sum : ℕ) := by
  induction Z with
  | nil => simp [pool, leaves]
  | cons u Z ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have b := h u List.mem_cons_self
    simp only [pool, leaves, List.map_cons, List.flatMap_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_map, Function.comp_def, Nat.cast_add] at ih ⊢
    rw [sum_range, sum_range]
    omega

abbrev Leaf.t (a : P.Leaf) : ℕ := a.1.1.t
abbrev Leaf.slot (a : P.Leaf) : Slot := a.1.1.slot a.2
/-- Slot a shows the names N at their dates, of a leaf of era β, unfiled from β to the anchor's index. -/
structure Spends (ch : List P.Mined) (a : P.Leaf) (N : ℕ → ℕ) (β : ℕ) : Prop where
  n0 : a.1.1.f.nf0 a.2 = N (P.ix a.1.1.f.l)
  n1 : P.pb a.1.1.f.l = true → a.1.1.f.nf1 a.2 = N (P.ix a.1.1.f.l + 1)
  born : β ≤ P.era a.t
  gap : ∀ g, β ≤ g → g < P.ix a.1.1.f.l → N g ∉ F ch g

section native
variable {len : ℕ} {Z : List P.Item} (v : Valid len (chain Z))
include v
theorem order : (leaves Z).Pairwise fun a b => a.t ≤ b.t ∧ P.Passes a.slot b.slot := by
  refine List.Pairwise.and ?_ ?_
  · refine List.pairwise_flatMap.mpr ⟨fun y _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl),
      (List.pairwise_map.mp v.sorted).imp fun h a ha b hb => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
    exact h
  · have : slots (chain Z) = (leaves Z).map (·.slot) := by
      rw [slots, List.flatMap_map, leaves, List.map_flatMap]
      exact List.flatMap_congr fun y _ => by rw [List.map_map]; rfl
    exact List.pairwise_map.mp (this ▸ v.names)
theorem okL {a} (ha : a ∈ leaves Z) : a.1.1.Ok := v.each _ (List.mem_map_of_mem (mem_leaves.mp ha).1)
theorem nodup : (leaves Z).Nodup := (order v).imp_of_mem fun {a b} ha _ h e => by
  subst e
  rcases era_window (P := P) (okL v ha).since (okL v ha).till with c | c
  · exact h.2.1 ⟨c, if_pos c⟩
  · exact h.2.2 ⟨c.1, c.2, if_neg (by simp only [Mined.slot]; omega)⟩
theorem files {a N β} (ha : a ∈ leaves Z) (s : Spends (chain Z) a N β) : P.filed a.slot = N (P.era a.t) := by
  rcases era_window (P := P) (okL v ha).since (okL v ha).till with h | h
  · simp [filed, Mined.slot, h, s.n0]
  · simp [filed, Mined.slot, h.2, s.n1 h.1]
theorem filedF {a N β} (ha : a ∈ leaves Z) (s : Spends (chain Z) a N β) : N (P.era a.t) ∈ F (chain Z) (P.era a.t) :=
  mem_F.mpr ⟨_, List.mem_map_of_mem (mem_leaves.mp ha).1, _, (mem_leaves.mp ha).2, rfl, files v ha s⟩
/-- One sequence of names from one era is spent by one slot. -/
theorem window {a b N β} (ha : a ∈ leaves Z) (hb : b ∈ leaves Z) (s : Spends (chain Z) a N β) (s' : Spends (chain Z) b N β) :
    a = b := by
  have key : ∀ {a b}, a ∈ leaves Z → b ∈ leaves Z → Spends (chain Z) a N β → Spends (chain Z) b N β →
      ¬ (a.t ≤ b.t ∧ P.Passes a.slot b.slot) := fun {a b} ha hb s s' ⟨le, ps⟩ => by
    have fl := files v ha s
    have e2 : P.era a.t ≤ P.era b.1.1.t := era_mono le
    by_cases c : P.era a.t < P.ix b.1.1.f.l
    · exact s'.gap _ s.born c (filedF v ha s)
    · by_cases c' : P.era a.t = P.ix b.1.1.f.l
      · exact ps.1 ⟨c', by rw [fl, c']; exact s'.n0.symm⟩
      · rcases era_window (P := P) (okL v hb).since (okL v hb).till with h | h
        · omega
        · have c'' : P.era a.t = P.ix b.1.1.f.l + 1 := by omega
          exact ps.2 ⟨h.1, c'', by rw [fl, c'']; exact (s'.n1 h.1).symm⟩
  by_contra ne
  exact (either (order v) ha hb ne).elim (key ha hb s s') (key hb ha s' s)
end native

theorem leaves_upto {Z : List P.Item} {l z} : z ∈ leaves (upto Z l) ↔ z ∈ leaves Z ∧ z.t < l := by
  simp only [mem_leaves, mem_upto]; tauto

/-- Clear calls do not collide, BIND holds, and Ω u passes Val for each form u. -/
structure Ex (V : View P) (C C1 : List P.Cl) (Ω : P.Item → P.Omega) : Prop extends Clear V C C1 where
  b : P.Bind
  val : ∀ u ∈ V.items, Val (V.label u) (Ω u)
/-- The leaf that slot a takes. -/
def inp (V : View P) (Ω : P.Item → P.Omega) (a : P.Leaf) : Option P.Leaf := (Ω a.1).leaf (upto V.items a.1.1.f.l) a.1.2 a.2
def Differ (V : View P) (t : ℕ) : Prop :=
  ∀ z ∈ leaves V.items, ∀ z' ∈ leaves V.items, z.t < t → z'.t < t → z.cm = z'.cm → z = z'
namespace Ex
variable {V : View P} {C C1 : List P.Cl} {Ω : P.Item → P.Omega} (X : Ex V C C1 Ω)
include X
theorem norep {t l} (D : Differ V t) (h : l ≤ t) : ¬ Rep (upto V.items l) := fun c =>
  c (((nodup X.cl.valid).sublist (List.filter_sublist.flatMap _)).map_on fun z hz z' hz' e =>
    D z (leaves_upto.mp hz).1 z' (leaves_upto.mp hz').1 (by have := (leaves_upto.mp hz).2; omega)
      (by have := (leaves_upto.mp hz').2; omega) e)
theorem val0 {t} (D : Differ V t) {u} (hu : u ∈ V.items) (ht : u.1.t ≤ t) : Val0 (upto V.items u.1.f.l) u.1.f u.2 (Ω u) :=
  (X.val u hu).resolve_left fun c => c ⟨X.cl.sound hu, X.norep D ((X.ok hu).since.trans ht)⟩
theorem spends {t} (D : Differ V t) {a z} (ha : a ∈ leaves V.items) (ht : a.t ≤ t) (h : inp V Ω a = some z) :
    z ∈ leaves V.items ∧ z.t < a.t ∧ ∀ nk rcm, Opens z.op nk rcm → P.rv ((Ω a.1).rcm a.2) = P.rv rcm ∧
      Spends V.ch a (fun g => P.name (P.yf nk rcm z.cm g)) (P.era z.t) := by
  obtain ⟨hu, hi⟩ := mem_leaves.mp ha
  have v := X.val0 D hu ht
  have t := X.cl.tie _ hu
  obtain ⟨m, lt⟩ := leaves_upto.mp (leaf_spec h).1
  have lt' := lt.trans_le (X.ok hu).since
  refine ⟨m, lt', fun nk rcm o => ?_⟩
  obtain ⟨-, e1, e2⟩ := (v.opens _ hi z h).same X.b o
  rw [← e2]
  exact ⟨e1, by rw [t.n0 _ hi, v.y0 _ hi z h], fun hp => by rw [t.n1 hp _ hi, v.y1 _ hi z h hp], era_mono lt'.le,
    fun g g0 g1 hm => v.gap _ hi z h g g0 g1 (chain_upto _ _ ▸ F_pre g1 hm)⟩
theorem once {t} (D : Differ V t) {a a' z z'} (ha : a ∈ leaves V.items) (ha' : a' ∈ leaves V.items) (ht : a.t ≤ t)
    (ht' : a'.t ≤ t) (h : inp V Ω a = some z) (h' : inp V Ω a' = some z') (e : z.cm = z'.cm) : a = a' := by
  obtain ⟨m, lt, s⟩ := X.spends D ha ht h
  obtain ⟨m', lt', s'⟩ := X.spends D ha' ht' h'
  obtain rfl := D z m z' m' (by omega) (by omega) e
  have o := (X.val0 D (mem_leaves.mp ha).1 ht).opens _ (mem_leaves.mp ha).2 z h
  exact window X.cl.valid ha ha' (s _ _ o).2 (s' _ _ o).2
/-- A nonzero word c_i names a leaf. -/
theorem named {t} (D : Differ V t) {u} (hu : u ∈ V.items) (ht : u.1.t ≤ t) {i} (hi : i < u.1.f.sd.n) {c}
    (e : (Ω u).c u.2 i = P.cw (some c)) : ∃ z, inp V Ω (u, i) = some z ∧ z.cm = c := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((X.val0 D hu ht).there i hi (e ▸ P.leaf_ne _ _))
  exact ⟨z, hz, Option.some.inj (cw_inj ((leaf_spec hz).2.trans e))⟩
/-- Two forms with one a are one form. -/
theorem plan_once {t} (D : Differ V t) {u u'} (hu : u ∈ V.items) (hu' : u' ∈ V.items) (ht : u.1.t ≤ t) (ht' : u'.1.t ≤ t)
    (ea : u.1.f.sd.a = u'.1.f.sd.a) : u = u' := by
  obtain ⟨eB, -, -, id, en⟩ := Call.na.inj (X.same_a hu (X.parts.2.2.2.2.1 u' hu' (by simp [tieCalls, acall]))
    (ea.trans (X.cl.tie u' hu').a))
  have v := X.val0 D hu ht
  have k := X.b _ _ _ (v.tag.symm.trans (eB ▸ (X.val0 D hu' ht').tag))
  by_cases hr : ∃ i < u.1.f.sd.n, ∃ z, inp V Ω (u, i) = some z
  · obtain ⟨i, hi, z, hz⟩ := hr
    obtain ⟨z', hz', e⟩ := X.named D hu' ht' (en ▸ hi) (c := z.cm) (by rw [(leaf_spec hz).2]; simp only [Ports.c, eB, k])
    exact congrArg Prod.fst (X.once D (a := (u, i)) (a' := (u', i)) (mem_leaves.mpr ⟨hu, hi⟩)
      (mem_leaves.mpr ⟨hu', en ▸ hi⟩) ht ht' hz hz' e.symm)
  · have b := v.bal
    rw [Finset.sum_eq_zero fun i hi => by
      unfold Omega.vin
      cases h : (Ω u).leaf (upto V.items u.1.f.l) u.2 i with
      | none => rfl
      | some z => exact absurd ⟨i, Finset.mem_range.mp hi, z, h⟩ hr] at b
    have f0 := (X.ok hu).fee0
    have f1 := v.chg
    have ne := X.cl.tr.funded _ (List.mem_map_of_mem hu) (by omega)
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ne
    simp only [idOf, hd, List.head?_cons] at id
    have m1 : d ∈ P.tins u.1.f.sd.rest := by rw [hd]; simp
    have m2 : d ∈ P.tins u'.1.f.sd.rest := List.mem_of_mem_head? (by rw [← id]; simp)
    by_contra ne
    exact (either (List.pairwise_map.mp (List.pairwise_flatMap.mp X.cl.tr.once).2) hu hu' ne).elim
      (fun c => c d m1 d m2 rfl) fun c => c d m2 d m1 rfl
theorem differ (t : ℕ) : Differ V t := by
  induction t with
  | zero => intro _ _ _ _ h; omega
  | succ t ih =>
    intro z hz z' hz' ht ht' e
    obtain ⟨-, a, b⟩ := ccall_inj (X.nc _ (X.parts.2.1 (List.mem_map_of_mem hz)) _ (X.parts.2.1 (List.mem_map_of_mem hz')) e)
    exact Prod.ext (X.plan_once ih (mem_leaves.mp hz).1 (mem_leaves.mp hz').1 (Nat.le_of_lt_succ ht) (Nat.le_of_lt_succ ht') a) b
theorem cm_inj {z z'} (hz : z ∈ leaves V.items) (hz' : z' ∈ leaves V.items) (e : z.cm = z'.cm) : z = z' :=
  X.differ (z.t + z'.t + 1) z hz z' hz' (by omega) (by omega) e
/-- No two equal cm. -/
theorem no_equal : (V.ch.flatMap (·.f.cms)).Nodup :=
  cms_eq X.cl.tie ▸ (nodup X.cl.valid).map_on fun _ hz _ hz' => X.cm_inj hz hz'
theorem v0 {u} (hu : u ∈ V.items) : Val0 (upto V.items u.1.f.l) u.1.f u.2 (Ω u) := X.val0 (X.differ _) hu le_rfl
/-- The value of a leaf, by its maker's word, is that of every opening of its ports. -/
theorem value {z} (hz : z ∈ leaves V.items) {nk rcm} (o : Opens z.op nk rcm) :
    (Ω z.1).vout z.1.2 z.2 = P.unm z.op.x (P.rv rcm) :=
  X.b.unm (((X.v0 (mem_leaves.mp hz).1).tv _ (mem_leaves.mp hz).2).symm.trans o.tv) _
theorem dead {a z} (ha : a ∈ leaves V.items) (hz : z ∈ leaves V.items) {o : P.Opening} (e : z.cm = o.cm)
    (s : Spends V.ch a o.nf (P.era z.t)) : ¬ Live V.ch o := by
  rintro ⟨β, h1, h2⟩
  obtain ⟨z', hz', rfl, e'⟩ := (note_leaf X.cl.tie).mp h1
  obtain rfl := X.cm_inj hz hz' (e.trans e'.symm)
  exact h2 _ s.born (by have := (okL X.cl.valid ha).eras; unfold Leaf.t; omega) (filedF X.cl.valid ha s)
theorem takes {a z} (ha : a ∈ leaves V.items) (h : inp V Ω a = some z) {o} (ho : o ∈ V.named) (e : z.cm = o.cm) :
    Spends V.ch a o.nf (P.era z.t) ∧ ¬ Live V.ch o := by
  obtain ⟨m, -, s⟩ := X.spends (X.differ _) ha le_rfl h
  have := (s _ _ (leaf_op X.nc X.parts.2.1 m (X.calls ho) e ▸ o.opens)).2
  rw [e] at this
  exact ⟨this, X.dead ha m e this⟩

theorem no_sup {cl : List P.Opening} (hc : cl ⊆ V.named) : ¬ Sup V.ch cl := by
  rintro ⟨nd, lv, big⟩
  let vo : P.Leaf → ℕ := fun z => (Ω z.1).vout z.1.2 z.2
  have mi : ∀ z ∈ (leaves V.items).filterMap (inp V Ω), z ∈ leaves V.items := fun z hz => by
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hz
    exact (X.spends (X.differ _) ha le_rfl h).1
  have le := sum_le_of_sub (l := ((leaves V.items).filterMap (inp V Ω)).map (fun z => (z.cm, vo z)) ++ cl.map fun o => (o.cm, o.v))
    (l' := (leaves V.items).map fun z => (z.cm, vo z)) (·.2)
    (List.nodup_append.mpr ⟨List.pairwise_map.mpr (List.pairwise_filterMap.mpr ((nodup X.cl.valid).imp_of_mem
        fun {a a'} ha ha' ne z h z' h' e => ne (X.once (X.differ (a.t + a'.t)) ha ha' (by omega) (by omega) h h' (Prod.mk.inj e).1))),
      nd.map_on fun o ho o' ho' e => opening_eq X.b X.nc (X.calls (hc ho)) (X.calls (hc ho')) (X.cl.fits o (hc ho))
        (X.cl.fits o' (hc ho')) (Prod.mk.inj e).1, fun a ha b hb e => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hz
        exact (X.takes ha h (hc ho) (Prod.mk.inj e).1).2 (lv o ho)⟩)
    (List.append_subset.mpr ⟨List.map_subset _ mi, fun z hz => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
      obtain ⟨β, h1, -⟩ := lv o ho
      obtain ⟨z, hz, -, e⟩ := (note_leaf X.cl.tie).mp h1
      have eo := leaf_op X.nc X.parts.2.1 hz (X.calls (hc ho)) e
      refine List.mem_map.mpr ⟨z, hz, Prod.ext e ((X.value hz (eo ▸ o.opens)).trans ?_)⟩
      rw [eo]; exact unm_msk (X.cl.fits o (hc ho)).1 _⟩)
  rw [pool_eq (fun a => (inp V Ω a).elim 0 vo) vo _ fun u hu => ?_, ← sum_filterMap] at big
  · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at le
    change ((_ : List P.Leaf).map vo).sum + _ ≤ ((_ : List P.Leaf).map vo).sum at le
    omega
  · have v := X.v0 hu
    have b := v.bal
    have c := v.chg
    have two := (X.ok hu).fmt.two
    have o : ∑ j ∈ Finset.range u.1.f.sd.n, vo (u, j) = (Ω u).vout u.2 0 + ∑ j ∈ Finset.Ico 1 u.1.f.sd.n, (Ω u).vout u.2 j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have d : ∑ i ∈ Finset.range u.1.f.sd.n, (inp V Ω (u, i)).elim 0 vo =
        ∑ i ∈ Finset.range u.1.f.sd.n, (Ω u).vin (upto V.items u.1.f.l) u.2 i := Finset.sum_congr rfl fun i hi => by
      unfold inp Omega.vin
      cases h : (Ω u).leaf (upto V.items u.1.f.l) u.2 i with
      | none => rfl
      | some z => exact X.value (leaves_upto.mp (leaf_spec h).1).1 (v.opens i (Finset.mem_range.mp hi) z h)
    rw [o, d]; omega
end Ex
end BindingLedger.Par
