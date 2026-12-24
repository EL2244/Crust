import LedgerRules.DelegGameWireOrder
import LedgerRules.LightSync
import LedgerRules.LiveGames
/-! Games sync and syncList: private reads in one or two sessions, then a sweep from keys, items and pruned data. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {E : Env W}
theorem runSteps_known {c : Core W} {w : World c} {K held held'} (s : held ⊆ held') {st : Steps c} {tab tb}
    (h : runSteps E w none held tab st = some tb)
    (k : ∀ y ∈ st, ∃ f x, y = .own f x ∧ can E K (c.docWit x) = true ∧ can E K (c.docFact f) = true) :
    runSteps E w (some K) held' tab st = some tb := by
  induction st generalizing tab with
  | nil => exact h
  | cons y r ih =>
    obtain ⟨f, x, rfl, a, b⟩ := k y (.head _)
    obtain ⟨_, _, h⟩ := bind_some h
    obtain ⟨u, e, h⟩ := bind_some h
    obtain ⟨_, g, h⟩ := bind_some h
    have g : u.all (sigOk E w held') = true := all_eq_true.2 fun z m => Bool.or_eq_true_iff.2
      ((Bool.or_eq_true_iff.1 (all_eq_true.1 (guard_some.1 g) z m)).imp_left fun q => contains_iff_mem.2 (s (contains_iff_mem.1 q)))
    simp only [runSteps, Option.all_some, a, b, e, guard, ih h fun y m => k y (.tail _ m), bind, Option.bind_some, g]; rfl
theorem runSteps_free {c : Core W} {w : World c} {st : Steps c} (tab) (k : ∀ y ∈ st, ∃ f x, y = .own f x ∧ c.R f x = some []) :
    ∃ tb, runSteps E w none [] tab st = some tb ∧ ∀ y, y ∈ tb ↔ .own y.1 y.2 ∈ st ∨ y ∈ tab := by
  induction st generalizing tab with
  | nil => exact ⟨tab, rfl, by simp⟩
  | cons y r ih =>
    obtain ⟨f, x, rfl, a⟩ := k y (.head _)
    obtain ⟨tb, e, q⟩ := ih ((f, x) :: tab) fun y m => k y (.tail _ m)
    exact ⟨tb, by simp [runSteps, a, guard, e], fun y => by simp [q, Prod.ext_iff, or_assoc, or_left_comm]⟩

variable {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)} {G Q : W → Prop} {mde : Mode}
  {w v : World (core o P Hs low)} {Gh : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
variable (o) in
def hits (y : Nat × W) (x : Fact W × Wit W) : Bool := (rowKey o x.1).any fun k => k.1 == y.1 &&
  (k.2.1 == some y.2 || k.2.1.all (o.lt · y.2) && k.2.2.all (o.lt y.2 ·))
theorem hit_iff {i l y u} : hits o y (.d i l, u) = true ↔ i = y.1 ∧ Hit o l y.2 := by
  match l with
  | [] | [_] => simp [hits, rowKey, Hit]
  | a :: b :: r => by_cases p : a = zero o <;> by_cases q : b = zero o <;> simp [hits, rowKey, Hit, inGap, Option.filter, p, q]
abbrev Item' (n : Node (core o P Hs low)) (i : Nat) (l : List W) : Prop := Step.own (.d i l) .d ∈ (ar n).store o P Hs
/-- for each word asked, if the store holds an item, one is known -/
def Read (Q : W → Prop) (n : Node (core o P Hs low)) (q : List (Nat × W)) : Prop :=
  ∀ y ∈ q, (∃ l, Item' n y.1 l ∧ Hit o l y.2) → ∃ l, Item' n y.1 l ∧ Hit o l y.2 ∧ AllQ Q l
abbrev askOf (E : Env W) (n : Node (core o P Hs low)) (a : Acct) (m : Note W) (mode lo hi : Nat) (birth : Bool) : List (Nat × W) :=
  wants o P Hs (kOfA o E a) m ((ar n).born P (m.cm o)) { lo, hi, mode, birth } fun _ => zero o
theorem mem_ask {a m mode lo hi birth y} : y ∈ askOf E n a m mode lo hi birth ↔ (birth = true ∧ y = (3 * (ar n).born P (m.cm o), m.cm o)) ∨
    (∃ j, lo ≤ j ∧ j < hi ∧ y = (3 * j + 2, zero o)) ∨ ∃ j ∈ Hs.asks (if birth then lo else lo + 2 - Hs.kept) hi,
      y = (3 * j + 1, Hs.Nf (val o) ((kOfA o E a).mkk o P m) (.ofNat j)) := by
  simp only [askOf, wants, ite_true, range_zero, map_nil, append_nil, flatMap_singleton, mem_append, mem_map, mem_range'_1,
    mem_ite_nil_right, mem_singleton, or_assoc, eq_comm (a := y)]
  exact or_congr_right (or_congr_left (exists_congr fun j => by rw [← and_assoc]; exact and_congr_left fun _ => by omega))
theorem Read.parts (ho : Gap.Ord o.lt) {a m mode lo hi birth} (r : Read Q n (askOf E n a m mode lo hi birth))
    (nz : zero o ∉ (ar n).leaves.flatten) (le : hi ≤ P.x (ar n).views.length) :
    (birth = true → m.cm o ∈ (ar n).leaves.flatten → ∀ p, (ar n).find o P (ar n).views.length (m.cm o) = some p → PathQ Q p) ∧
    (∀ j, lo ≤ j → j < hi → Q (epRoot o P (ar n).views j) ∧ AllQ Q (Hs.pub o (ar n).views j)) ∧
    ∀ j ∈ Hs.asks (if birth then lo else lo + 2 - Hs.kept) hi, Got o Hs Q (ar n).views ((kOfA o E a).mkk o P m) j := by
  refine ⟨fun b mx p f => ?_, fun j x y => ?_, fun j mj ⟨l, ml, h⟩ => ?_⟩
  · obtain ⟨l, ml, ⟨x, _, _, e, h⟩, k⟩ := r _ (mem_ask.2 (.inl ⟨b, rfl⟩))
      ⟨_, mem_store.2 ⟨_, _, rfl, .inl ⟨_, mx, p, f, rfl, rfl⟩⟩, _, _, _, rfl, .inl ⟨rfl, fun e => nz (e ▸ mx)⟩⟩
    obtain ⟨_, _, q, ⟨_, mx', p', f', _, rfl⟩ | ⟨_, _, u⟩ | ⟨_, _, u, _⟩⟩ := mem_store.1 ml <;> cases q
    · cases e
      have z : x ≠ zero o := fun e => nz (e ▸ mx')
      obtain rfl : x = m.cm o := h.elim (·.1) fun h => by
        simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, z, false_or] at h
        exact absurd h.2 (by rw [ho.asy h.1]; nofun)
      cases f.symm.trans f'
      exact forall_mem_map.1 fun y q => k y (.tail _ (.tail _ q))
    · omega
    · omega
  · obtain ⟨l, ml, _, k⟩ := r _ (mem_ask.2 (.inr (.inl ⟨j, x, y, rfl⟩)))
      ⟨_, mem_store.2 ⟨_, _, rfl, .inr (.inr ⟨j, by omega, rfl, rfl⟩)⟩, _, _, _, rfl, .inr (by simp [inGap])⟩
    obtain ⟨_, _, q, ⟨_, _, _, _, u, _⟩ | ⟨_, _, u⟩ | ⟨j', _, u, rfl⟩⟩ := mem_store.1 ml <;> cases q
    · omega
    · omega
    · obtain rfl : j = j' := by omega
      exact forall_mem_cons.1 fun y q => k y (.tail _ (.tail _ q))
  · obtain ⟨l, ml, h, k⟩ := r _ (mem_ask.2 (.inr (.inr ⟨j, mj, rfl⟩))) ⟨l, mem_store.2 ⟨_, _, rfl, .inr (.inl ⟨j, ml, rfl⟩)⟩, h⟩
    obtain ⟨_, _, q, ⟨_, _, _, _, u, _⟩ | ⟨j', s, u⟩ | ⟨_, _, u, _⟩⟩ := mem_store.1 ml <;> cases q
    · omega
    · obtain rfl : j = j' := by omega
      exact ⟨l, s, h, k⟩
    · omega
theorem len_le_sum {α} (l : List α) (f : α → Nat) (h : ∀ a, 1 ≤ f a) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih => have := h a; simp; omega

variable (k : Knows o E G) (pl : PubLaw o P Hs) (hP : P.Ok) (law : Sound o P Hs) (ek : EnvOk o E)
section
variable (g : ∀ b ∈ n.chain, DQ G (dl dPack b))
include k pl hP law ek g
theorem served_ok (q : List (Nat × W)) (τ) : (served E v n q τ).length ≤ q.length ∧
    (∀ x ∈ served E v n q τ, ∃ y ∈ q, ∃ l, x = (.d y.1 l, .d) ∧ Item' n y.1 l ∧ AllQ G l) ∧
    ∀ y ∈ q, (∃ l, Item' n y.1 l ∧ Hit o l y.2) → ∃ l, Item' n y.1 l ∧ Hit o l y.2 ∧ (.d y.1 l, .d) ∈ served E v n q τ := by
  have A := archOk hP law n.chain
  obtain ⟨db, e, mem⟩ := runSteps_free (E := E) (w := v) (st := (ar n).store o P Hs) [] fun y m =>
    let ⟨_, _, e, _⟩ := mem_store.1 m; ⟨_, _, e, rfl⟩
  have s : served E v n q τ = q.filterMap fun y => db.find? (hits o y) := by
    have l : q.length ≤ ((core o P Hs low).docAsk q).size := by
      show _ ≤ (Doc.list _).size
      rw [size_list]; exact Nat.le_trans (by simp) (len_le_sum _ _ fun _ => Nat.le_max_left ..)
    unfold served
    dsimp only
    rw [runSteps_known (st := (core o P Hs low).store n.chain) (Subset.refl _) e fun y m => ?_, ek.lt]
    · exact congrArg (filterMap _) (take_of_length_le l)
    · obtain ⟨_, _, rfl, _⟩ := mem_store.1 m
      refine ⟨_, _, rfl, rfl, can_gen fun K hK => ?_⟩
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => k.dq (K := K) (g b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨b, m, q⟩))
      obtain ⟨i, l, e, h⟩ := A.storeQ (k.cl K) pl a.1 a.2 _ m
      cases e
      exact dq_tup.2 (forall_mem_cons.2 ⟨dq_n, forall_mem_singleton.2 (dq_ws.2 h)⟩)
  have f : ∀ (y : Nat × W) x, db.find? (hits o y) = some x →
      ∃ l, x = (.d y.1 l, .d) ∧ Item' n y.1 l ∧ Hit o l y.2 ∧ AllQ G l := fun y ⟨x1, x2⟩ e => by
    have m := ((mem _).1 (mem_of_find?_eq_some e)).resolve_right nofun
    obtain ⟨i, l, q, h⟩ := A.storeQ k.good pl (archQ g).1 (archQ g).2 _ m
    cases q
    obtain ⟨rfl, u⟩ := hit_iff.1 (find?_some e)
    exact ⟨l, rfl, m, u, h⟩
  rw [s]
  refine ⟨length_filterMap_le .., fun x m => ?_, fun y m ⟨l, ml, h⟩ => ?_⟩
  · obtain ⟨y, my, e⟩ := mem_filterMap.1 m
    obtain ⟨l, a, b, _, d⟩ := f y x e
    exact ⟨y, my, l, a, b, d⟩
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := hits o y)).2 ⟨(.d y.1 l, .d), (mem _).2 (.inl ml), hit_iff.2 ⟨rfl, h⟩⟩)
    obtain ⟨l, rfl, b, c, _⟩ := f y x e
    exact ⟨l, b, c, mem_filterMap.2 ⟨y, m, e⟩⟩
/-- a session is short, asked from the note and the keys, and answers what it asks -/
theorem session_ok (sl : SyncLaw o P Hs) (hd : P.dI ≤ 3 * P.dH + 10) (i : Inv E v Gh) (hn : v.nodes[t]? = some n)
    (ln : (ar n).views.length = n.chain.length) {a} {m : Note W} (cr : credited v n a m = true) {d} (dd : d ≤ disksOf v a.1) (gm : DQ G (dNote m))
    {lo hi} (lh : lo < hi) (le : hi ≤ P.x n.chain.length) (b : (ar n).born P (m.cm o) < hi) (mode birth) (md : mode = 2 := by rfl) :
    ∃ v' tb, session E v a m mode lo hi birth t d = some (v', disksOf v a.1 + 2) ∧ Inv E v' Gh ∧
      Sess v v' a.1 ((), tb ++ (diskOf v a.1 d).2) ∧ (∀ x ∈ tb, DQ G (dFact x.1)) ∧
      ∀ Q, (∀ x ∈ tb, DQ Q (dFact x.1)) → Read Q n (askOf E n a m mode lo hi birth) := by
  have A := archOk hP law n.chain
  obtain ⟨s1, s2, s3⟩ := served_ok (v := v) k pl hP law ek g (askOf E n a m mode lo hi birth) (v.t + 1)
  have sm := (A.small hP (Nat.le_of_eq ln.symm)).2
  have ix : ∀ y ∈ askOf E n a m mode lo hi birth, y.1 < 3 * hi := fun y my => by
    rcases mem_ask.1 my with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨j, mj, rfl⟩
    · omega
    · omega
    · have := (sl.asks _ _).2 j mj; omega
  have ql : (askOf E n a m mode lo hi birth).length ≤ 2 * (1 + hi - lo) := by
    have := (sl.asks (if birth then lo else lo + 2 - Hs.kept) hi).1; have := sl.kept
    cases birth <;> simp [askOf, wants] at * <;> omega
  refine (session_of (mode := mode) (lo := lo) (hi := hi) (birth := birth) (q := askOf E n a m mode lo hi birth)
    (dk := ()) i hn cr dd rfl (can_gen fun K hK => dq_cons.2 ⟨dq_dl.2 fun _ _ => dq_n, dq_ws.2 (forall_mem_map.2 fun y my => ?_)⟩) (by omega) (by simp [md]) ?_ ?_).elim
    fun v' ⟨e1, e2, e3⟩ => ⟨v', _, e1, e2, e3, fun x m => let ⟨_, _, _, e, _, h⟩ := s2 x m
      e ▸ dq_tup.2 (forall_mem_cons.2 ⟨dq_n, forall_mem_singleton.2 (dq_ws.2 h)⟩), fun Q h y my x => let ⟨l, a, b, c⟩ := s3 y my x
      ⟨l, a, b, dq_ws.1 (dq_tup.1 (h _ c) _ (.tail _ (.head _)))⟩⟩
  · have c := k.cl K
    have nt := k.dq (K := K) gm fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    have ks := fun x (q : x ∈ ((core o P Hs low).docPK (kOfA o E a)).words) =>
      k.mem K x (hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    obtain ⟨k1, k2, k3, _⟩ := k.keys a.1 a.2
    rcases mem_ask.1 my with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨j, mj, rfl⟩
    · exact c.cm nt
    · exact c.zero
    · exact pl.nf c _ (c.mkOf (ks _ (.tail _ (.tail _ (.head _))) k3) (c.h2 (ks _ (.head _) k1) (ks _ (.tail _ (.head _)) k2))
        (dq_note.1 nt).2.2 (dq_note.1 nt).2.1)
  · show (Doc.list _).size ≤ 4 * P.dH + 16 + 8 * (hi - lo)
    rw [size_list, map_map]
    refine Nat.le_trans (sum_le _ _ 1 fun j mj => ?_) (by simp; omega)
    obtain ⟨y, my, rfl⟩ := mem_map.1 ((mergeSort_perm _ _).mem_iff.1 mj)
    have := ix y my
    show max 1 (Doc.n _ : Doc W).size ≤ 1
    rw [size_nat (by omega)]; omega
  · refine Nat.le_trans (sum_le _ _ (4 * P.dH + 16) fun x m => ?_) ?_
    · obtain ⟨y, my, l, rfl, h, _⟩ := s2 x m
      have := ix y my
      have : l.length ≤ 4 * P.dH + 14 := by
        obtain ⟨_, _, q, ⟨_, _, _, f, _, rfl⟩ | ⟨_, u, _⟩ | ⟨j, _, _, rfl⟩⟩ := mem_store.1 h <;> cases q
        · obtain ⟨_, _, _, _, rfl⟩ := A.find_eq f; simp; omega
        · exact (sl.len A.spec.run).1 _ u
        · have := (sl.len (vs := (ar n).views) A.spec.run).2 j; simp; omega
      show max 1 (Doc.n _ : Doc W).size + (max 1 (Doc.n _ : Doc W).size + (max 1 (Doc.ws l).size + 0)) ≤ _
      rw [size_nat (by omega), size_nat (by omega), size_ws]; omega
    · have := P.x_lo n.chain.length; have := Nat.mul_pos (show 0 < P.x n.chain.length by omega) P.E_pos
      have S := Nat.le_trans (show 2 ^ 1 ≤ _ by omega)
        (len_le_sum n.chain (fun b => 1 + ((core o P Hs low).docBlk b).size) fun _ => Nat.le_add_right ..)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_trans s1 (Nat.le_trans ql (Nat.mul_le_mul_right _
        (Nat.add_le_add_left ((Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) S))).2 S) 1))))
end
omit k pl law ek in
include hP in
theorem ArchOk.birth {a : Arch W (Hs.S W)} (h : ArchOk o P Hs a) {x p} (e : a.find o P a.views.length x = some p) :
    (birth o P p).toNat = a.born P x := by
  obtain ⟨i, l, _, f, rfl⟩ := h.find_eq e
  have := h.spec.room; have := h.spec.n
  refine (birth_eq hP (p := { idle o P x x with path := _ }) (by simp)).trans ?_
  rw [drop_left' (by simp), ← ofBits_eq, bits_pathOf _ _ _ _ _ (by omega), Arch.born, f]
variable (o P Hs) in
/-- the path of leaf x and the rows of key mk can be written from ws and the recent blocks -/
def Feeds (n : Node (core o P Hs low)) (ws : List W) (x mk : W) : Prop := ∀ {Q}, Closed o Q → AllQ Q ws → Q mk →
  AllQ Q (dSt Hs.doc (ar n).st).words → (∀ l ∈ (ar n).leaves.drop (P.x (ar n).views.length * P.E), AllQ Q l) →
  ∀ p, (ar n).find o P (ar n).views.length x = some p → PathQ Q p ∧
    ∀ ps rows, (∀ y ∈ ps, y.1 = true → y.2 = (mk, birth o P p)) → Hs.build o (ar n).views ps = some rows → RowsQ Q rows
omit k pl hP law ek
theorem node_leaf (c : Cx o P D) (i : Inv E w Gh) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) :
    zero o ∉ (ar n).leaves.flatten ∧ (∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o) ∧ ∀ {kk} {m : Note W}, openC o kk m ⊆ D →
      (∃ l ∈ (ar n).leaves, m.cm o ∈ l) → ∃ x ∈ n.exec, sv (c := core o P Hs low) m ∈ x.made ∧ x.epoch = (ar n).born P (m.cm o) := by
  obtain ⟨_, h⟩ := i.node t n hn
  obtain ⟨Z, pl, H, e, ch⟩ := wch_ok (N := N) c h (fun _ m => k1 (mem_append_left _ (mem_flatMap.2 ⟨n, h.mem, m⟩)))
    fun _ m => k1 (mem_append_right _ m)
  obtain ⟨_, a2, a3⟩ := ch.arch
  simp only [Arch.born]
  rw [a2, a3]
  refine ⟨fun m => ?_, fun d m => let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz c ma e, fun {_ m} oc f => ?_⟩
  · obtain ⟨l, ml, m⟩ := mem_flatten.1 m
    obtain ⟨j, ej⟩ := getElem?_of_mem ml
    obtain ⟨z, mz, _, m⟩ := (H.leaf j l ej _).1 m
    have b := (H.body z mz).1
    rcases mem_append.1 m with m | m
    · obtain ⟨g, mg, e⟩ := mem_map.1 m
      obtain ⟨a, ma, rfl⟩ := b.pair c mg
      exact b.word_nz c ma (.inl rfl) e
    · exact c.nc.ne (b.chg c).2.1 ((b.chg c).1.symm.trans (mem_singleton.1 m).symm)
  · have l := (findIdx_lt_length (p := (·.contains (m.cm o)))).2 (f.imp fun _ u => ⟨u.1, contains_iff_mem.2 u.2⟩)
    obtain ⟨z, mz, zt, q⟩ := (H.leaf _ _ (getElem?_eq_getElem l) (m.cm o)).1 (contains_iff_mem.1 (findIdx_getElem (w := l)))
    have b := (H.body z mz).1
    obtain ⟨y, my, u⟩ := b.leaf c q ⟨_, oc (.head _), rfl⟩
    refine ⟨_, e ▸ mem_map_of_mem mz, ?_, congrArg (· / P.E) zt⟩
    rw [(ex_reads c b).2]
    exact mem_map.2 ⟨y, my, Prod.ext u (congrArg UInt64.toNat (c.cm (b.made c my).1 (oc (.head _)) u).2.2)⟩
theorem feeds_young (pl : SyncLaw o P Hs) (hP : P.Ok) (R : ArchOk o P Hs (ar n)) (nz : ∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o)
    {x mk} (b : P.x (ar n).views.length ≤ (ar n).born P x) : Feeds o P Hs n [] x mk := fun c _ q st rc _ f =>
  ⟨R.findP c hP st rc f b, fun _ _ h e => pl.rows (n := 0) c R.spec.run nz e h q fun l => by rw [R.birth hP f] at l; omega⟩
theorem feeds_old (sl : SyncLaw o P Hs) (hP : P.Ok) (ho : Gap.Ord o.lt) {n' : Node (core o P Hs low)}
    (R : ArchOk o P Hs (ar n)) (R' : ArchOk o P Hs (ar n'))
    (e1 : (ar n').leaves = (ar n).leaves.take (ar n').views.length) (e2 : (ar n').views = (ar n).views.take (ar n').views.length)
    (z : zero o ∉ (ar n).leaves.flatten) (nz : ∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o) {a} {m : Note W}
    (fl : ∃ l ∈ (ar n').leaves, m.cm o ∈ l) (b : (ar n').born P (m.cm o) < P.x (ar n').views.length) {mode ws}
    (r : ∀ Q, AllQ Q ws → Read Q n' (askOf E n' a m mode ((ar n').born P (m.cm o)) (P.x (ar n').views.length) true) ∧
      (P.x (ar n').views.length ≠ P.x (ar n).views.length →
        Read Q n (askOf E n a m mode (P.x (ar n').views.length) (P.x (ar n).views.length) false))) :
    Feeds o P Hs n ws (m.cm o) ((kOfA o E a).mkk o P m) := fun {Q} c w q _ rc p f => by
  obtain ⟨r1, r2⟩ := r Q w
  obtain ⟨u1, u2, u3⟩ := r1.parts ho (fun m => z (let ⟨l, a, b⟩ := mem_flatten.1 m; mem_flatten.2 ⟨l, mem_of_mem_take (e1 ▸ a), b⟩)) (Nat.le_refl _)
  have v := fun h => ((r2 h).parts ho z (Nat.le_refl _)).2
  have ln : (ar n').views.length = (ar n').leaves.length := by simpa using congrArg length R'.root
  obtain ⟨an, ea, _⟩ := R'.spec.tip
  obtain ⟨p', f'⟩ := Option.isSome_iff_exists.1 ((R'.find hP (R'.spec.n ▸ ea) (m.cm o)).2 (by rwa [ln, take_length]))
  have bb : (birth o P p).toNat = (ar n').born P (m.cm o) := by rw [R.birth hP f, Arch.born, born_pre e1 fl]; rfl
  refine ⟨R.follow c hP R' e1 f' (u1 rfl (mem_flatten.2 fl) p' f') b (fun j x y => ?_) rc f, fun ps rows h e =>
    sl.rows (n := (ar n').views.length) c R.spec.run nz e h q fun _ => ⟨by rw [e2]; simp [Nat.min_le_right], by rw [bb, ← e2]; exact u3,
      fun h => (v h).2, fun j x y => ?_⟩⟩
  · by_cases s : j < P.x (ar n').views.length
    · rw [← epRoot_take s, ← e2]; exact (u2 j (by omega) s).1
    · exact ((v (by omega)).1 j (by omega) y).1
  · split
    · next s => rw [← e2]; exact (u2 j (by omega) s).2
    · exact ((v (by omega)).1 j (by omega) y).2
theorem Chain.take {ch ch' s s'} (c : Chain o P Hs ch s) (c' : Chain o P Hs ch' s') (h : ch' <:+ ch) :
    (ChainCircuits.arch o P Hs ch').leaves = (ChainCircuits.arch o P Hs ch).leaves.take (ChainCircuits.arch o P Hs ch').views.length ∧
    (ChainCircuits.arch o P Hs ch').views = (ChainCircuits.arch o P Hs ch).views.take (ChainCircuits.arch o P Hs ch').views.length := by
  obtain ⟨l, rfl⟩ := h
  simp [c.arch.2.1, c.arch.2.2, c'.arch.2.1, c'.arch.2.2, views, leaves]
variable (E w) in
/-- the calls of the sweeps after no, one and two sessions -/
def syncC (S : SC o P Hs) : List (Safe.Call W) := baseC S w ++ w.nodes.flatMap fun n => w.credits.flatMap fun y =>
  [w.t, w.t + 2, w.t + 2 + 2].flatMap fun τ => sweepC E { w with t := τ } S n y.1 y.2.1
def callsS (P : Par) (two : Bool) (R : Nat) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W)
    (ms : List (Move (design P two R W o))) : List (Safe.Call W) := match run E (World.start (design P two R W o)) ms with
  | none => []
  | some w => syncC E w (hGapsc o P two R)
end LedgerRules.ChainCircuits
