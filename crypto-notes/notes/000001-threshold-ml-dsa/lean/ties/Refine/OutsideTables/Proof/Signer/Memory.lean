import Refine.OutsideTables.Proof.Signer.Acts
/-! # What an entry does to the memory, and the shape that it keeps -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)

variable {p : Profile} {s : Lasting} {m m' : Memory}
/-- What List finds and leaves. -/
structure Started (s : Lasting) (m : Memory) (A : Option Approval) (o : Opened) (m' : Memory) : Prop where
  lists : m'.lists = m.lists ++ [o] ∧ m'.salt = m.salt ∧ m'.live = m.live ∧ m.lists.length < 64
  good : Good s.record.profile o ∧ o.seeds = none ∧ ∀ x ∈ o.places, Fresh x
  items : (o.coin :: o.items).Nodup ∧ ∀ x ∈ o.coin :: o.items, FreeIn m.stock x ∧ ¬ FreeIn m'.stock x
  stock : Moved s.record.profile m.stock m'.stock fun _ => False
theorem start_approved {A b y} (h : (m.start s A b).run = some (.ok y)) :
    ∃ o, y.2.2.lists = m.lists ++ [o] ∧ ∃ a ∈ A, a.record = s.record.«name» ∧ o.S = a.signers.val ∧ o.mu = bytes a.mu.val := by
  simp only [Memory.start, run_need, run_must] at h
  obtain ⟨a, ea, h⟩ := elim_ok (ite_ok h).2
  obtain ⟨c, h⟩ := ite_ok h
  obtain ⟨all, -, h⟩ := bind_ok h
  simp only [run_must, run_drawn, run_pure] at h
  obtain ⟨coin, -, h⟩ := elim_ok h
  obtain ⟨sealed, -, h⟩ := elim_ok h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, rfl, a, ea, c.1, rfl, rfl⟩
theorem start_ok {A b y} (f : FitMemory s.record.profile m) (h : (m.start s A b).run = some (.ok y)) :
    12 ≤ y.1 ∧ y.1 ≤ b.length ∧ ∃ o, Started s m A o y.2.2 := by
  simp only [Memory.start, run_need, run_must] at h
  obtain ⟨c0, h⟩ := ite_ok h
  obtain ⟨a, ea, h⟩ := elim_ok h
  obtain ⟨c, h⟩ := ite_ok h
  obtain ⟨all, eall, h⟩ := bind_ok h
  simp only [run_must, run_drawn, run_pure] at h
  obtain ⟨coin, ec, h⟩ := elim_ok h
  obtain ⟨sealed, es, h⟩ := elim_ok h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  obtain ⟨l1, l2, l3, l4⟩ := upto_ok (Option.some.inj ((named_eq ..).symm.trans eall))
  obtain ⟨rest, rfl⟩ : ∃ rest, all = coin :: rest := by cases all <;> cases ec; exact ⟨_, rfl⟩
  obtain ⟨p1, p2, p3⟩ := places_ok f.stock.2 _ rest (by simpa using l1) (fun x hx => l3 x (by simp [hx])) fun j x hx =>
    (l4 (j + 1) x hx).trans (by simp only [kindAt, Nat.add_one_ne_zero, if_false]; omega)
  have kc : coin.1.kind = 2 := l4 0 coin rfl
  obtain ⟨c1, c2, c3, -⟩ := l3 coin (by simp)
  have fc := f.stock.2 _ c1
  have lc := free_lt fc (by omega) c3
  obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 es
  obtain ⟨s1, s2⟩ := spend_all (p := s.record.profile) ((coin :: rest).map (·.1)) m.stock
  rw [List.foldl_map] at s1 s2
  refine ⟨by simp, c0.2.2.2, _, ⟨rfl, rfl, rfl, c.2⟩, ⟨⟨⟨⟨(kc ▸ lc).trans_le fc.order.2.2.1, fc.order.2.2.2.2.2.1, ?_⟩, ?_, ?_, fun x hx => (p3 x hx).2.1⟩,
    kc, fun x hx => (p3 x hx).2.2⟩, rfl, fun x hx => (p3 x hx).1⟩, ?_, s1⟩
  · rw [bytes_length]; exact fc.items.2 v (List.mem_of_getElem? (Option.join_eq_some_iff.1 ev))
  · exact p1 ▸ c0.2.1
  · exact p1.trans_le c0.2.2.1
  · show (coin.1 :: (Memory.places rest).flatMap _).Nodup ∧ ∀ x ∈ coin.1 :: (Memory.places rest).flatMap _, _
    rw [p2]
    refine ⟨l2, fun x hx => ⟨?_, s2 x hx⟩⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ (coin :: rest).map (·.1) from hx)
    exact ⟨y.2, (l3 y hy).1, (l3 y hy).2.1, (l3 y hy).2.2.1⟩

theorem lent_not_free {m : Store} (n : (m.map ridOf).Nodup) {x} (h : Lent m x) : ¬ FreeIn m x := fun ⟨_, hy, e, c⟩ =>
  let ⟨_, hz, e', _, d⟩ := h; d (List.inj_on_of_nodup_map n hy hz (e.trans e'.symm) ▸ c)
theorem lent_of {m m' : Store} (fit : ∀ h ∈ m, FitHeld p h) (a : Moved p m m' fun _ => False) {x} (k : x.kind < 3) (h : FreeIn m x)
    (n : ¬ FreeIn m' x) : Lent m' x := by
  obtain ⟨f, hf, rfl⟩ := a
  obtain ⟨y, hy, e, c⟩ := h
  have e' : ridOf (f y) = x.rid := by rw [ridOf, hf.rid]; exact e
  exact ⟨f y, List.mem_map_of_mem hy, e', hf.order y ▸ free_lt (fit y hy) k c, fun d => n ⟨f y, List.mem_map_of_mem hy, e', d⟩⟩
theorem item_kind {o} (g : Good p o) {x} (h : x ∈ o.items) : x.kind < 2 := by
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
  have := g.2.2 y hy
  rcases List.mem_pair.1 h with rfl | rfl <;> omega
theorem Started.fit {A o} (f : FitMemory s.record.profile m) (h : Started s m A o m') : FitMemory s.record.profile m' := by
  obtain ⟨e1, e2, e3, lt⟩ := h.lists
  have old {o'} (ho : o' ∈ m.lists) {x} (hx : x ∈ o'.items) : Lent m.stock x := f.items.2 o' ho x hx
  refine ⟨⟨by rw [h.stock.length, e3]; exact f.caps.1, by simp [e1]; omega, e3 ▸ f.caps.2.2⟩, ⟨h.stock.rids ▸ f.stock.1, h.stock.fit f.stock.2⟩, ?_, ?_, ?_⟩
  · rw [e1]; exact List.forall_mem_append.2 ⟨f.lists, List.forall_mem_singleton.2 h.good.1⟩
  · rw [e1, List.flatMap_append, List.flatMap_singleton]
    refine List.nodup_append.2 ⟨f.items.1, (List.nodup_cons.1 h.items.1).2, fun x hx y hy e => ?_⟩
    obtain ⟨o', ho, hx⟩ := List.mem_flatMap.1 hx
    exact lent_not_free f.stock.1 (old ho hx) (e ▸ (h.items.2 y (List.mem_cons_of_mem _ hy)).1)
  · rw [e1]
    refine List.forall_mem_append.2 ⟨fun o' ho x hx => h.stock.lent (old ho hx) id, List.forall_mem_singleton.2 fun x hx => ?_⟩
    obtain ⟨a, b⟩ := h.items.2 x (List.mem_cons_of_mem _ hx)
    exact lent_of f.stock.2 h.stock (by have := item_kind h.good.1 hx; omega) a b

/-! ## Fewer lists and fewer free items -/
/-- m' holds some of the lists, batches and free items of m. -/
structure Fewer (m m' : Memory) : Prop where
  same : m'.salt = m.salt ∧ m'.live = m.live
  lists : m'.lists.Sublist m.lists
  rids : ∀ h ∈ m'.stock, ridOf h ∈ m.stock.map ridOf
  free : ∀ x, FreeIn m'.stock x → FreeIn m.stock x
theorem Fewer.refl (m) : Fewer m m := ⟨⟨rfl, rfl⟩, .refl _, fun _ => List.mem_map_of_mem, fun _ => id⟩
theorem fewer_of {l k} (a : l.Sublist m.lists) (b : k.Sublist m.stock) : Fewer m { m with lists := l, stock := k } :=
  ⟨⟨rfl, rfl⟩, a, fun _ h => List.mem_map_of_mem (b.subset h), fun _ ⟨h, c, d⟩ => ⟨h, b.subset c, d⟩⟩
theorem fit_of (f : FitMemory p m) {l k} (a : l.Sublist m.lists) (b : k.Sublist m.stock) (c : ∀ o ∈ l, ∀ x ∈ o.items, ∀ h ∈ m.stock, ridOf h = x.rid → h ∈ k) :
    FitMemory p { m with lists := l, stock := k } :=
  ⟨⟨le_trans (Nat.add_le_add_right b.length_le _) f.caps.1, a.length_le.trans f.caps.2.1, f.caps.2.2⟩,
    ⟨f.stock.1.sublist (b.map _), fun h e => f.stock.2 h (b.subset e)⟩, fun o e => f.lists o (a.subset e), f.items.1.sublist (a.flatMap _),
    fun o e x hx => let ⟨h, u, v, w⟩ := f.items.2 o (a.subset e) x hx; ⟨h, c o e x hx h u v, v, w⟩⟩
theorem fit_lists (f : FitMemory p m) {l} (a : l.Sublist m.lists) : FitMemory p { m with lists := l } := fit_of f a (.refl _) fun _ _ _ _ _ h _ => h
theorem fit_sweep (f : FitMemory p m) : FitMemory p m.sweep :=
  fit_of f (.refl _) List.filter_sublist fun o ho x hx _ u v => List.mem_filter.2 ⟨u, by simp only [decide_eq_true_eq]; exact .inr ⟨o, ho, x, hx, v.symm⟩⟩
theorem fewer_sweep (m : Memory) : Fewer m m.sweep := fewer_of (.refl _) List.filter_sublist
theorem close_all (f : FitMemory p m) (l : ℕ) : m.close l 16 = { m with lists := m.lists.eraseIdx l } := by
  unfold Memory.close
  rw [List.drop_of_length_le]; · rfl
  cases e : m.lists[l]? with
  | none => simp
  | some o => exact (f.lists o (List.mem_of_getElem? e)).1.places.2.1
theorem moved_close (f : FitMemory p m) {l o} (e : m.lists[l]? = some o) (i : ℕ) :
    Moved p m.stock (m.close l i).stock fun y => ∃ x ∈ o.places.drop i, Frees x y := by
  have g := f.lists o (List.mem_of_getElem? e)
  simp only [Memory.close, e, Option.elim_some]
  exact moved_releases _ (fun x hx => ⟨(g.1.places.2.2 x (List.mem_of_mem_drop hx)).took, g.2.2 x (List.mem_of_mem_drop hx)⟩) _
theorem apart {α β : Type} {L : List α} {g : α → List β} (n : (L.flatMap g).Nodup) {l o o' x} (e : L[l]? = some o) (h : o' ∈ L.eraseIdx l)
    (a : x ∈ g o') (b : x ∈ g o) : False := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [← List.take_append_drop l L, List.drop_eq_getElem_cons hl, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at n
  rw [List.eraseIdx_eq_take_drop_succ] at h
  rcases List.mem_append.1 h with h | h
  · exact n.2.2 x (List.mem_flatMap.2 ⟨o', h, a⟩) x (List.mem_append_left _ b) rfl
  · exact n.2.1.2.2 x b x (List.mem_flatMap.2 ⟨o', h, a⟩) rfl
theorem fit_close (f : FitMemory p m) {l o} (e : m.lists[l]? = some o) (i : ℕ) : FitMemory p (m.close l i) := by
  have a := moved_close f e i
  have g := fit_lists f (List.eraseIdx_sublist m.lists l)
  exact ⟨⟨a.length ▸ f.caps.1, g.caps.2⟩, ⟨a.rids ▸ f.stock.1, a.fit f.stock.2⟩, g.lists, g.items.1, fun o' ho x hx =>
    a.lent (g.items.2 o' ho x hx) fun ⟨_, hy, c⟩ => apart f.items.1 e ho hx (frees_mem (List.mem_of_mem_drop hy) c)⟩
theorem modify_at {m : Store} (n : (m.map ridOf).Nodup) {i h} (e : m[i]? = some h) (x : Item) (r : ridOf h = x.rid) (g : Held → Held) :
    m.modify i g = m.at x g := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_modify, Store.at, List.getElem?_map]
  cases ej : m[j]? with
  | none => rfl
  | some y =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ej
    refine congrArg some (if_congr ⟨fun q => by subst q; exact r, fun q => ?_⟩ rfl rfl)
    exact (List.Nodup.getElem_inj_iff n (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using r.trans q.symm)
theorem rid_length (h : Held) : (ridOf h).length = 64 := by simp [ridOf]
theorem spend_ok (f : FitMemory p m) (short kind) : FitMemory p (m.spend short kind) ∧ Fewer m (m.spend short kind) := by
  have l : (m.lists.filter (¬ ·.Names short kind)).Sublist m.lists := List.filter_sublist
  unfold Memory.spend
  cases e : m.stock.find short with
  | none => exact ⟨fit_lists f l, fewer_of l (.refl _)⟩
  | some i =>
    obtain ⟨hi, c, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    rw [Option.elim_some]
    split
    · refine ⟨fit_of f l (List.eraseIdx_sublist ..) fun o ho x hx h u v => ?_, fewer_of l (List.eraseIdx_sublist ..)⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem u
      refine List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun q => ?_, rfl⟩
      subst q
      refine of_decide_eq_true (List.mem_filter.1 ho).2 (.inr ⟨x, hx, .inl ‹_›, ?_⟩)
      dsimp only
      rw [if_pos ‹_›, Item.short, List.take_append_of_le_length (by simp [← v, rid_length]), List.take_take, ← v]; simpa using c
    · have a : Moved p m.stock (m.stock.modify i (spent kind (number (short.drop 8)))) fun _ => False :=
        modify_at f.stock.1 (List.getElem?_eq_getElem hi) ⟨_, 0, 0⟩ rfl _ ▸ moved_spent ..
      have g := fit_lists f l
      exact ⟨⟨⟨a.length ▸ f.caps.1, g.caps.2⟩, ⟨a.rids ▸ f.stock.1, a.fit f.stock.2⟩, g.lists, g.items.1, fun o ho x hx => a.lent (g.items.2 o ho x hx) id⟩,
        ⟨rfl, rfl⟩, l, fun h u => a.rids ▸ List.mem_map_of_mem u, fun x c => (a.free c).resolve_right id⟩
theorem fit_set (f : FitMemory p m) {l o o'} (e : m.lists[l]? = some o) (a : o'.items = o.items) (g : Good p o') :
    FitMemory p { m with lists := m.lists.set l o' } := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have q : (m.lists.set l o').map (·.items) = m.lists.map (·.items) := by
    rw [List.map_set, a, show m.lists[l].items = (m.lists.map (·.items))[l]'(by simpa using hl) by simp, List.set_getElem_self]
  refine ⟨⟨f.caps.1, by simpa using f.caps.2.1, f.caps.2.2⟩, f.stock, fun y hy => (List.mem_or_eq_of_mem_set hy).elim (f.lists y) fun c => c ▸ g,
    by rw [List.flatMap_def, q, ← List.flatMap_def]; exact f.items.1, fun y hy => (List.mem_or_eq_of_mem_set hy).elim (f.items.2 y) fun c => ?_⟩
  rw [c, a]; exact f.items.2 _ (List.getElem_mem hl)

/-! ## An entry -/
theorem found {L : List Opened} {short o l} (h : L.zipIdx.find? (·.1.coin.short = short) = some (o, l)) :
    L[l]? = some o ∧ L.find? (·.coin.short = short) = some o :=
  ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), by
    rw [← List.zipIdx_map_fst 0 L, List.find?_map]; exact congrArg (Option.map Prod.fst) h⟩
theorem not_found {L : List Opened} {short} (h : L.zipIdx.find? (·.1.coin.short = short) = none) : L.find? (·.coin.short = short) = none := by
  rw [← List.zipIdx_map_fst 0 L, List.find?_map]; exact congrArg (Option.map Prod.fst) h
/-- The memory after a step that passes on list number l. -/
def stepped (m : Memory) (l : ℕ) (o' : Opened) (kind i b : ℕ) : Memory := let m' := { m with lists := m.lists.set l o' }
  if kind = 7 then m'.close l 16 else if kind = 6 ∧ b = 1 then m'.close l (i + 1) else m'
/-- What an entry has done. -/
inductive Did (s : Lasting) (m : Memory) (A : Option Approval) (b : Bytes) : Except Abort (ℕ × Bytes) → Memory → Prop
  | refused e m' : Fewer m m' → Did s m A b (.error e) m'
  | listed y o m' : b.getD 0 0 = 0 → Started s m A o m' → Did s m A b (.ok y) m'
  | idle y m' : b.getD 0 0 ≠ 0 → (b.getD 0 0).val = 8 ∨ m.lists.find? (·.coin.short = piece b 1 10) = none → Fewer m m' → Did s m A b (.ok y) m'
  | step y l o x o' : b.getD 0 0 ≠ 0 → m.lists.find? (·.coin.short = piece b 1 10) = some o → m.lists[l]? = some o →
      o.places[(b.getD 11 0).val]? = some x → Acts o (b.getD 11 0).val x ((piece b 12 (toldBytes s.record.profile (b.getD 0 0).val)).getD 0 0).val
        (b.getD 0 0).val o' → (b.getD 0 0).val < 8 → 12 + toldBytes s.record.profile (b.getD 0 0).val ≤ b.length →
      (∃ t z, (Memory.onList s o (b.getD 0 0).val (b.getD 11 0).val t).run = some (.ok (o', z))) → Did s m A b (.ok y) (stepped m l o' (b.getD 0 0).val (b.getD 11 0).val (b.getD 12 0).val)
theorem entry_did {A b y} (f : FitMemory s.record.profile m) (h : m.entry s A b = some (y, m')) :
    Did s m A b y m' ∧ FitMemory s.record.profile m' ∧ ∀ z, y = .ok z → 12 ≤ z.1 ∧ z.1 ≤ b.length := by
  have same e : Did s m A b (.error e) m ∧ FitMemory s.record.profile m ∧ ∀ z : ℕ × Bytes, .error e = Except.ok z → 12 ≤ z.1 ∧ z.1 ≤ b.length :=
    ⟨.refused _ _ (.refl _), f, nofun⟩
  simp only [Memory.entry] at h
  split at h
  · obtain ⟨r, er, h⟩ := Option.map_eq_some_iff.1 h
    rcases r with e | r <;> cases h
    · exact same e
    · obtain ⟨a, c, o, st⟩ := start_ok f er
      exact ⟨.listed _ o _ (Fin.ext ‹_›) st, st.fit f, fun _ q => by cases q; exact ⟨a, c⟩⟩
  have k0 : b.getD 0 0 ≠ 0 := fun q => ‹¬ _› (congrArg Fin.val q)
  split at h
  · cases h; exact same _
  split at h
  · split at h <;> cases h
    · exact same _
    · exact ⟨.idle _ _ k0 (.inl ‹_›) (spend_ok f ..).2, (spend_ok f ..).1, fun _ q => by cases q; exact ⟨le_rfl, by omega⟩⟩
  split at h
  · rename_i e
    cases h
    split
    · exact ⟨.idle _ _ k0 (.inr (not_found e)) (.refl _), f, fun _ q => by cases q; exact ⟨by omega, by omega⟩⟩
    · exact same _
  · rename_i o l e
    obtain ⟨e1, e2⟩ := found e
    obtain ⟨r, er, h⟩ := Option.map_eq_some_iff.1 h
    rcases r with e | r <;> cases h
    · rw [close_all f]
      exact ⟨.refused _ _ (fewer_of (List.eraseIdx_sublist ..) (.refl _)), fit_lists f (List.eraseIdx_sublist ..), nofun⟩
    · rw [run_need] at er
      obtain ⟨c, er⟩ := ite_ok er
      obtain ⟨x, ex, a⟩ := onList_acts er
      obtain ⟨-, k2, -, -, k5⟩ := a.keeps (p := s.record.profile) ex
      have g := fit_set f e1 k2 (k5 (f.lists o (List.mem_of_getElem? e1)))
      have at' : (m.lists.set l r.1)[l]? = some r.1 := List.getElem?_set_self (List.getElem?_eq_some_iff.1 e1).1
      refine ⟨.step _ l o x r.1 k0 e2 e1 ex (by simpa using a) (by omega) c ⟨_, _, er⟩, ?_, fun _ q => by cases q; exact ⟨by omega, c⟩⟩
      split_ifs
      exacts [fit_close g at' _, fit_close g at' _, g]

end Refine.OutsideTables.Proof.Sign
