import NistP.Small.Aeneas.Api
import NistP.Small.Tables
/-! # Tables, entry by entry -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
open Expect (places)
variable {C : Curve} {K : Kit C} {L : Usize}

abbrev Entry (C : Curve) := (ℕ × ℕ) × C.F × C.F

/-- The entries l are in the words t of comb i, and beyond these t is t0. -/
def Done (K : Kit C) (i : ℕ) (t0 : List U64) (l : List (Entry C)) (t : List U64) : Prop :=
  t.length = t0.length ∧ t.drop (Seam.words K.D i) = t0.drop (Seam.words K.D i) ∧ ∀ d ∈ l, (∀ h < 2, (d.1.1, d.1.2, h) ∈ Seam.places K.D i) ∧
    K.X.rep 0 (Seam.entry K.D K.split i (wl t) (d.1.1, d.1.2, 0)) d.2.1 ∧ K.X.rep 0 (Seam.entry K.D K.split i (wl t) (d.1.1, d.1.2, 1)) d.2.2

theorem lay_step (ly : Lays C K.D K.X K.f K.split) {i} (hi : i < 4) {t0 t l} (h : Done K i t0 l t) (w : Seam.words K.D i ≤ t0.length) {k} (hk : k < (K.D.comb i).at'.length - 1) {e size : Usize} {x n : machine.Run} {m u v}
    (he : e.val < Seam.size K.D i k) (hs : size.val = Seam.size K.D i k) (x1 : x.n.val = 1) (n1 : n.n.val = 1) (ix : Inside K.D x.at.val) (inn : Inside K.D n.at.val)
    (off : (K.D.comb i).at'.getD k 0 ≤ Seam.words K.D i) (same : ∀ q ∈ l, q.1 = (k, e.val) → q.2 = (u, v)) {s : Slice U64} (es : s.val = t.drop ((K.D.comb i).at'.getD k 0))
    (hu : K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element x.at.val)) u) (hv : K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element n.at.val)) v) :
    field.Field.table K.f m x n s e size (i ≠ 0) ⦃ s' => s'.length = s.length ∧ Done K i t0 l (t.take ((K.D.comb i).at'.getD k 0) ++ s'.val) ∧
      ((∀ h < 2, (k, e.val, h) ∈ Seam.places K.D i) → Done K i t0 (l ++ [((k, e.val), u, v)]) (t.take ((K.D.comb i).at'.getD k 0) ++ s'.val)) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine spec_mono (ly.table i hi k hk e size x n m t s u v he hs x1 n1 ix inn (h1 ▸ w) es hu hv) fun s' ⟨a, b, c, d, f⟩ => ⟨a, ?_⟩
  have old : Done K i t0 l (t.take ((K.D.comb i).at'.getD k 0) ++ s'.val) := by
    refine ⟨?_, f.trans h2, fun q hq => ?_⟩
    · have : s'.val.length = s.val.length := a
      rw [List.length_append, List.length_take, this, es, List.length_drop]; omega
    · obtain ⟨q1, q3, q4⟩ := h3 q hq
      by_cases ne : (q.1.1, q.1.2) = (k, e.val)
      · refine ⟨q1, ?_⟩
        rw [same q hq ne, (Prod.mk.inj ne).1, (Prod.mk.inj ne).2]
        exact ⟨b, c⟩
      · exact ⟨q1, d _ (q1 0 (by decide)) ne ▸ q3, d _ (q1 1 (by decide)) ne ▸ q4⟩
  exact ⟨old, fun p => ⟨old.1, old.2.1, List.forall_mem_append.2 ⟨old.2.2, List.forall_mem_singleton.2 ⟨p, b, c⟩⟩⟩⟩

theorem Done.tabled {i t0 t once l Z} {tail : Bool} {P : C.Point} (ht : tail = (once || (K.D.comb i).shape.join != 0)) (wr : Writable (K.D.comb i).shape once) (pos : 0 < (K.D.comb i).shape.count) (w : Seam.words K.D i ≤ t0.length)
    (n : (K.D.comb i).at'.length - 1 = (K.D.comb i).shape.count + if tail then 0 else 1)
    (hl : List.Forall₂ (fun a q => Over Z (entryOf (K.D.comb i).shape P a) q) (places (K.D.comb i).shape once ++ if tail then [((K.D.comb i).shape.count, 0)] else []) l)
    (h : Done K i t0 ((places (K.D.comb i).shape once).zip l) t) :
    ∃ T, Begun Z (K.D.comb i).shape P T ∧ Tabled C K.D K.X K.split i t T ∧ (once → l.getLast? = some (startOf (K.D.comb i).shape T)) := by
  generalize hs : (K.D.comb i).shape = s at *
  generalize ha : (places s once ++ if tail then [(s.count, 0)] else []) = all at hl
  let z m := if m = s.count then 1 else 2 ^ (s.first (m + 1) - s.first m - 1)
  let T := (List.range (s.count + 1)).map fun m => (List.range (z m)).map fun e => l.getD (all.idxOf (m, e)) (0, 0)
  have tm (m) (hm : m ≤ s.count) : T.getD m [] = (List.range (z m)).map fun e => l.getD (all.idxOf (m, e)) (0, 0) := by
    simp only [T, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm), Option.map_some, Option.getD_some]
  have mem (m) (hm : m < s.count + if tail then 0 else 1) (e) (he : e < z m) : (m, e) ∈ places s once := by
    by_cases c : m = s.count
    · obtain rfl : e = 0 := by simpa [z, c] using he
      obtain ⟨rfl, j⟩ : once = false ∧ s.join = 0 := by
        subst ht c; cases once <;> simp at hm ⊢; exact by_contra fun j => by simp [j] at hm
      exact c ▸ List.mem_flatMap.2 ⟨0, List.mem_range.2 pos, by simp [j]⟩
    · exact mem_places wr (by split at hm <;> omega) (by simpa [z, c] using he)
  have key {p : List (ℕ × ℕ)} (pre : p <+: all) (m) (hm : m ≤ s.count) (e) (he : e < (T.getD m []).length) (mem : (m, e) ∈ p) : ((m, e), (T.getD m [])[e]) ∈ p.zip l := by
    obtain ⟨r, rfl⟩ := pre
    have lt := List.idxOf_lt_length_of_mem mem
    have ll : p.idxOf (m, e) < l.length := by rw [← hl.length_eq, List.length_append]; omega
    refine List.mem_iff_getElem.2 ⟨p.idxOf (m, e), by simp [lt, ll], ?_⟩
    simp only [tm m hm, List.getElem_zip, List.getElem_idxOf, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD (l := l), List.idxOf_append_of_mem mem, List.getElem?_eq_getElem ll, Option.getD_some]
  have len (m) (hm : m ≤ s.count) : (T.getD m []).length = z m := by rw [tm m hm]; simp
  have top : (s.count, 0) ∈ all := by
    rw [← ha]; cases tail
    · exact List.mem_append_left _ (mem _ (by simp) 0 (by simp [z]))
    · simp
  have pl : places s once <+: all := ha ▸ List.prefix_append ..
  refine ⟨T, ⟨fun m hm => ⟨by rw [len m hm.le]; exact if_neg hm.ne, fun e he => ?_⟩, by rw [len _ le_rfl]; exact if_pos rfl, fun e he => ?_⟩, ⟨h.1 ▸ w, fun m hm e he => ?_⟩, ?_⟩
  · simpa only [entryOf, if_neg hm.ne] using List.forall₂_zip hl (key List.prefix_rfl m hm.le e he (pl.subset (mem m (by omega) e (len m hm.le ▸ he))))
  · obtain rfl : e = 0 := by rw [len _ le_rfl] at he; simpa [z] using he
    simpa only [entryOf, if_true] using List.forall₂_zip hl (key List.prefix_rfl _ le_rfl 0 he top)
  · rw [n] at hm
    have le : m ≤ s.count := by split at hm <;> omega
    exact (h.2.2 _ (key pl m le e he (mem m hm e (len m le ▸ he)))).2
  · rintro rfl
    obtain rfl : tail = true := ht
    have no : (s.count, 0) ∉ places s true := by simp [places]; omega
    have ll := hl.length_eq
    rw [startOf, tm _ le_rfl, List.getLast?_eq_getElem?, ← ll, ← ha]
    rw [← ha] at ll
    simp [z, List.idxOf_append_of_notMem no, List.getElem?_eq_getElem (show (places s true).length < l.length by simp at ll; omega)]

theorem kept_nodup : ∀ t < 10, (Plan.keptPlaces t).Nodup := by decide +kernel
theorem places_nodup (s : Shape) (h : ∀ m < s.count, s.first (m + 1) - s.first m < 10) : (places s false).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun m hm => ?_, (List.nodup_range (n := s.count)).imp_of_mem fun {a b} ha hb ne => ?_⟩
  · have hm := List.mem_range.1 hm
    refine List.Nodup.append ((kept_nodup _ (h m hm)).map fun _ _ e => (Prod.mk.inj e).2) (by split <;> simp) ?_
    simp only [List.disjoint_left, List.mem_map]
    rintro _ ⟨_, _, rfl⟩; split <;> simp; omega
  · have := List.mem_range.1 ha; have := List.mem_range.1 hb
    simp only [Function.onFun, List.disjoint_left, List.mem_append, List.mem_map]
    rintro ⟨x, y⟩ u v
    rcases u with ⟨_, _, u⟩ | u <;> rcases v with ⟨_, _, v⟩ | v <;> (try split at u) <;> (try split at v) <;> simp_all <;> omega

theorem started {s : Shape} {e} (h : (s.count, e) ∈ places s false) : s.join = 0 := by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
  have := List.mem_range.1 hm
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, _, h⟩ := List.mem_map.1 h; have := (Prod.mk.inj h).1; omega
  · split at h; exacts [‹_ ∧ _›.2, nomatch h]

theorem one_value {pl : List (ℕ × ℕ)} (nd : pl.Nodup) {l : List (C.F × C.F)} (len : pl.length = l.length) {a b : Entry C} (ha : a ∈ pl.zip l) (hb : b ∈ pl.zip l) (e : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map (f := (·.1)) ((List.map_fst_zip len.le).symm ▸ nd) ha hb e

/-! ## The runs and calls of a writer -/

def inside (D : Dump) (e : ℕ) : Bool := (D.form.element e).all fun c => fieldAt ≤ c && c < memoryWords
theorem inside_of {D : Dump} {e} (h : inside D e) : Inside D e := fun c hc => by simpa using List.all_eq_true.1 h c hc

def real (D : Dump) (i : ℕ) : Event → Bool
  | .table [_, _, _, off, first, _, _] => (D.comb i).at'.idxOf off < (D.comb i).shape.count || first == 0
  | _ => true

/-- The calls of table write single entries to the places pl, in turn, and copies of the last one beside the start. -/
def walks (D : Dump) (i : ℕ) : List Event → List (ℕ × ℕ) → Option (ℕ × ℕ) → Bool
  | [], pl, _ => pl.isEmpty
  | .run _ :: l, pl, _ => walks D i l pl none
  | .table [x, n, 1, off, e, size, secret] :: l, pl, last => let k := (D.comb i).at'.idxOf off
      k < (D.comb i).at'.length - 1 && off ≤ Seam.words D i && size == Seam.size D i k && e < size && secret == (decide (i ≠ 0)).toNat && inside D x && inside D n &&
      if k < (D.comb i).shape.count || e == 0 then (k ≤ (D.comb i).shape.count && pl.head? == some (k, e)) && walks D i l pl.tail (some (x, n)) else last == some (x, n) && walks D i l pl last
  | _, _, _ => false

def groups (D : Dump) (l : List Event) : List (List ℕ × List Arg) × List Arg := l.foldr (init := ([], [])) fun
  | .run p, x => ((p, x.2) :: x.1, [])
  | .table (a :: b :: n :: _), x => (x.1, (List.range n).flatMap (fun j => [Arg.elem D.form.entryClass (D.form.element (a + j)), .elem D.form.entryClass (D.form.element (b + j))]) ++ x.2)
  | _, x => x

theorem pieces_eq {D : Dump} {i p l} (hi : i ≠ 2) (e : D.writers.getD i [] = .run p :: l) :
    D.pieces i = (p, .data 0 (number9 (slot 20)) :: (groups D (l.filter (real D i))).2) :: (groups D (l.filter (real D i))).1 := by
  have ev : D.events i = .run p :: l.filter (real D i) := by unfold Dump.events; rw [e]; rfl
  generalize l.filter (real D i) = l at ev
  have : D.pieces i = (((p, (groups D l).2) :: (groups D l).1).zipIdx.map fun x => (x.1.1, (if x.2 = 0 then [.data 0 (number9 (slot 20))] else []) ++ x.1.2 ++
    if i = 2 ∧ x.2 + 1 = ((p, (groups D l).2) :: (groups D l).1).length then [12, 13, 10, 11].map fun e => .elem 1 (D.form.element e) else [])) := by
    unfold Dump.pieces; rw [ev]; rfl
  rw [this]
  simp only [hi, false_and, if_false, List.append_nil, List.zipIdx_cons, List.map_cons, if_true, List.singleton_append, List.cons.injEq, true_and]
  conv_rhs => rw [← List.zipIdx_map_fst (0 + 1) (groups D l).1]
  exact List.map_congr_left fun x hx => by have := (List.mem_zipIdx hx).1; rw [if_neg (by omega)]; rfl

/-- What holds of the memory before the events evs, which write the entries todo. -/
def Ahead (K : Kit C) (i : ℕ) (evs : List Event) (m : machine.Memory) (todo : List (Entry C)) (last : Option (ℕ × ℕ)) : Prop :=
  walks K.D i evs (todo.map (·.1)) last ∧
    (∀ x ∈ last, ∃ u v, K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element x.1)) u ∧ K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element x.2)) v) ∧
    let r := listed (todo.map (·.2)); let a := groups K.D (evs.filter (real K.D i))
    Shows K.X (wl m.val) a.2 (r.take a.2.length) ∧ Chain C K.D K.X (system.Field.run K.f) K.free a.1 m (r.drop a.2.length)

/-- The event writes place (k, e) from elements that hold (u, v), an entry of all unless it is a copy beside the start. -/
def Lands (K : Kit C) (i : ℕ) (all : List (Entry C)) (m : machine.Memory) (ev : Event) : Prop := ∃ x n e k u v,
  ev = .table [x, n, 1, (K.D.comb i).at'.getD k 0, e, Seam.size K.D i k, (decide (i ≠ 0)).toNat] ∧ (K.D.comb i).at'.idxOf ((K.D.comb i).at'.getD k 0) = k ∧
  k < (K.D.comb i).at'.length - 1 ∧ (K.D.comb i).at'.getD k 0 ≤ Seam.words K.D i ∧ e < Seam.size K.D i k ∧ inside K.D x ∧ inside K.D n ∧
  K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element x)) u ∧ K.X.rep K.D.form.entryClass (words (wl m.val) (K.D.form.element n)) v ∧
  (k < (K.D.comb i).shape.count ∨ e = 0 → k ≤ (K.D.comb i).shape.count ∧ ((k, e), u, v) ∈ all)

theorem Lands.more {i m ev} {s t : List (Entry C)} (st : s ⊆ t) : Lands K i s m ev → Lands K i t m ev := fun ⟨x, n, e, k, u, v, a, b, c, d, f, g, h, j, o, p⟩ =>
  ⟨x, n, e, k, u, v, a, b, c, d, f, g, h, j, o, fun r => ⟨(p r).1, st (p r).2⟩⟩

def Puts (D : Dump) (i : ℕ) (a : ℕ × ℕ) (ev : Event) : Prop := (a.1 < (D.comb i).shape.count ∨ a.2 = 0) ∧ ∃ x n off z c, ev = .table [x, n, 1, off, a.2, z, c] ∧ (D.comb i).at'.idxOf off = a.1

theorem shows_elem {X : Format C.p} {y c l a r} {v : C.F} (h : Shows X y (.elem c l :: a) ([v.val] :: r)) : X.rep c (words y l) v ∧ Shows X y a r := by
  obtain ⟨_, _ | ⟨h, t⟩, e⟩ := h
  simp only [List.map_cons, List.cons.injEq] at e
  obtain ⟨h1, h2⟩ := h
  have := ZMod.val_injective _ (List.singleton_injective (h2.symm.trans e.1))
  exact ⟨this ▸ h1, _, t, e.2⟩

/-- The calls of table up to the next run do not change the memory, so what each needs holds before the first. -/
theorem Ahead.block {i m} : ∀ (evs : List Event) {todo last}, Ahead K i evs m todo last → ∃ rest later z, (split rest).1 = [] ∧ (split evs).2 = (split rest).2 ∧ Ahead K i rest m later z ∧
    later ⊆ todo ∧ (∀ ev ∈ (split evs).1, Lands K i todo m ev) ∧ ∀ d ∈ todo, d ∈ later ∨ ∃ ev ∈ (split evs).1, Puts K.D i d.1 ev
  | [], _, _, h => ⟨[], _, _, rfl, rfl, h, fun _ => id, nofun, fun _ => .inl⟩
  | .run p :: l, _, _, h => ⟨_, _, _, rfl, rfl, h, fun _ => id, nofun, fun _ => .inl⟩
  | .table a :: l, todo, last, ⟨wk, la, sh⟩ => by
    unfold walks at wk
    split at wk
    · contradiction
    · rename_i q; cases q
    swap
    · cases wk
    rename_i x n off e size secret l' q
    obtain ⟨rfl, rfl⟩ : a = [x, n, 1, off, e, size, secret] ∧ l = l' := by simpa using q
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at wk
    obtain ⟨⟨⟨⟨⟨⟨⟨hk, o⟩, rfl⟩, lt⟩, rfl⟩, ix⟩, inn⟩, wk⟩ := wk
    have eo : (K.D.comb i).at'.getD ((K.D.comb i).at'.idxOf off) 0 = off := by rw [List.getD_eq_getElem _ _ (by omega), List.getElem_idxOf]
    obtain ⟨k, ek⟩ : ∃ k, (K.D.comb i).at'.idxOf off = k := ⟨_, rfl⟩
    have rr : real K.D i (.table [x, n, 1, off, e, Seam.size K.D i ((K.D.comb i).at'.idxOf off), (decide (i ≠ 0)).toNat]) = (decide (k < (K.D.comb i).shape.count) || e == 0) := ek ▸ rfl
    simp only [List.filter_cons, rr] at sh
    simp only [ek] at wk eo hk lt sh ⊢
    subst eo
    split at wk <;> rename_i re <;> simp only [re, if_true, if_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at sh wk
    · obtain _ | ⟨⟨_, u, v⟩, todo⟩ := todo
      · cases wk.1.2
      obtain ⟨⟨le, rfl | -⟩, wk⟩ := wk
      obtain ⟨ra, sh'⟩ := shows_elem sh.1
      obtain ⟨rb, sh'⟩ := shows_elem sh'
      have re : k < (K.D.comb i).shape.count ∨ e = 0 := by simpa using re
      obtain ⟨rest, later, z, h1, h2, h3, h4, h5, h6⟩ := Ahead.block l (todo := todo) ⟨wk, by rintro _ ⟨⟩; exact ⟨u, v, ra, rb⟩, sh', sh.2⟩
      exact ⟨rest, later, z, h1, h2, h3, List.subset_cons_of_subset _ h4, List.forall_mem_cons.2 ⟨⟨x, n, e, k, u, v, rfl, ek, hk, o, lt, ix, inn, ra, rb, fun _ => ⟨le, List.mem_cons_self⟩⟩,
        fun ev h => (h5 ev h).more (List.subset_cons_self ..)⟩, List.forall_mem_cons.2 ⟨.inr ⟨_, List.mem_cons_self, re, _, _, _, _, _, rfl, ek⟩,
        fun d h => (h6 d h).imp_right fun ⟨ev, a, b⟩ => ⟨ev, List.mem_cons_of_mem _ a, b⟩⟩⟩
    · obtain ⟨u, v, ra, rb⟩ := la _ wk.1
      have re : ¬ (k < (K.D.comb i).shape.count ∨ e = 0) := by simpa using re
      obtain ⟨rest, later, z, h1, h2, h3, h4, h5, h6⟩ := Ahead.block l (todo := todo) ⟨wk.2, la, sh⟩
      exact ⟨rest, later, z, h1, h2, h3, h4, List.forall_mem_cons.2 ⟨⟨x, n, e, k, u, v, rfl, ek, hk, o, lt, ix, inn, ra, rb, fun z => absurd z re⟩, h5⟩,
        fun d h => (h6 d h).imp_right fun ⟨ev, a, b⟩ => ⟨ev, List.mem_cons_of_mem _ a, b⟩⟩

theorem mem_turn {b ev} : ev ∈ turn b ↔ ev ∈ b := by
  unfold turn
  split; swap; rfl
  split; rfl
  generalize (_ :: _ : List Event) = b
  simp only [List.mem_map, List.mem_range, List.mem_iff_getElem (l := b)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : fromEnds k b.length < b.length := by unfold fromEnds; split <;> omega
    exact ⟨_, this, (List.getD_eq_getElem _ _ this).symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hk, e⟩ : ∃ k < b.length, fromEnds k b.length = j := by
      by_cases c : 2 * j < b.length
      · exact ⟨2 * j, c, by unfold fromEnds; split <;> omega⟩
      · exact ⟨2 * (b.length - 1 - j) + 1, by omega, by unfold fromEnds; split <;> omega⟩
    exact ⟨k, hk, by rw [e, List.getD_eq_getElem _ _ hj]⟩

/-- What holds before the events evs of the crate: calls of table in any order, then what follows the next run. -/
def Within (K : Kit C) (i : ℕ) (t0 : List U64) (all : List (Entry C)) (evs : List Event) (m : machine.Memory) (t : List U64) : Prop :=
  Constant K.D m K.free ∧ ∃ done g rest todo last, evs = g ++ (split rest).2 ∧ (split rest).1 = [] ∧ Ahead K i rest m todo last ∧ Done K i t0 done t ∧ done ⊆ all ∧ todo ⊆ all ∧
    (∀ ev ∈ g, Lands K i all m ev) ∧ ∀ d ∈ all, d ∈ done ∨ d ∈ todo ∨ ∃ ev ∈ g, Puts K.D i d.1 ev

theorem Ahead.within {i t0 all evs m t done todo last} (c : Constant K.D m K.free) (h : Ahead K i evs m todo last) (d : Done K i t0 done t) (s1 : done ⊆ all) (s2 : todo ⊆ all)
    (a : ∀ q ∈ all, q ∈ done ∨ q ∈ todo) : Within K i t0 all (turned evs) m t := by
  obtain ⟨rest, later, z, h1, h2, h3, h4, h5, h6⟩ := h.block
  exact ⟨c, done, _, rest, later, z, by rw [turned, h2], h1, h3, d, s1, fun _ h => s2 (h4 h), fun ev h => (h5 ev (mem_turn.1 h)).more s2, fun q hq => (a q hq).imp_right fun h => (h6 q h).imp_right fun ⟨ev, a, b⟩ => ⟨ev, mem_turn.2 a, b⟩⟩

theorem kept_spec (g : K.Good) {i} (hi : i ∈ [0, 1, 3]) {pl : List (ℕ × ℕ)} {l : List (C.F × C.F)} (nd : pl.Nodup) (len : pl.length = l.length)
    (st : ∀ e, ((K.D.comb i).shape.count, e) ∈ pl → (K.D.comb i).shape.join = 0) (p : comb.Program) (s) (t : Slice U64) (w : Seam.words K.D i ≤ t.length)
    (h1 : p.field = K.f) (h2 : p.live = true) (h3 : p.length.val = 0) (h4 : p.top.val = 0) (hs : Shaped K.D i (if i = 0 then 2 else 1) s)
    (h : Constant K.D p.m K.free ∧ Ahead K i (K.D.writers.getD i []).tail p.m (pl.zip l) none) :
    comb.Program.new_comb p s t (i == 3) ⦃ y => Constant K.D y.2.1.m K.free ∧ Done K i t.val (pl.zip l) y.2.2.val ⦄ := by
  have i2 : i ≠ 2 ∧ i < 4 := by simp at hi; omega
  refine spec_mono (g.combs i hi (Within K i t.val (pl.zip l)) ?_ ?_ p s t h1 h2 h3 h4 hs
    (h.2.within (done := []) h.1 ⟨rfl, rfl, by simp⟩ (by simp) (fun _ => id) fun _ => .inr)) ?_
  · rintro q evs m u ⟨-, done, _ | ⟨ev, more⟩, rest, todo, _, e, r, ah, d, s1, s2, la, all⟩ prog tb a b out hq ho
    swap
    · obtain ⟨_, _, _, _, _, _, z, -⟩ := la ev List.mem_cons_self
      cases z ▸ (List.cons.inj e).1
    obtain _ | ⟨_ | _, rest⟩ := rest
    · cases e
    swap
    · cases r
    obtain ⟨rfl, rfl⟩ : q = _ ∧ evs = turned rest := by simpa [split, turned] using e
    obtain ⟨wk, -, -, ch⟩ := ah
    exact spec_mono (ch prog tb a b out hq ho) fun y ⟨c, s, ch⟩ => Ahead.within (last := none) c ⟨wk, nofun, s, ch _ (.inl rfl)⟩ d s1 s2 fun q hq => by simpa using all q hq
  · rintro x n e size off secret evs m u ⟨c, done, _ | ⟨ev, more⟩, rest, todo, last, ea, r, ah, d, s1, s2, la, all⟩ x1 n1
    · obtain _ | ⟨_ | _, rest⟩ := rest <;> cases r <;> cases ea
    obtain ⟨rfl, rfl⟩ := List.cons.inj ea
    obtain ⟨⟨_, _, _, k, a, b, z, ek, hk, o, lt, ix, inn, ra, rb, re⟩, lb⟩ := List.forall_mem_cons.1 la
    simp only [Event.table.injEq, List.cons.injEq, true_and, and_true] at z
    obtain ⟨rfl, rfl, rfl, rfl, sz, se⟩ := z
    obtain rfl : secret = decide (i ≠ 0) := by revert se; cases secret <;> cases decide (i ≠ 0) <;> simp
    have first {q : Entry C} (h : Puts K.D i q.1 (.table [x.at.val, n.at.val, 1, (K.D.comb i).at'.getD k 0, e.val, size.val, (decide (i ≠ 0)).toNat])) :
        q.1 = (k, e.val) ∧ (k < (K.D.comb i).shape.count ∨ e.val = 0) := by
      obtain ⟨h, _, _, _, _, _, z, y⟩ := h
      simp only [Event.table.injEq, List.cons.injEq, true_and, and_true] at z
      obtain ⟨-, -, rfl, z, -⟩ := z
      rw [ek] at y
      exact ⟨Prod.ext y.symm z.symm, y ▸ z ▸ h⟩
    refine ⟨o.trans (d.1 ▸ w), fun s es => ?_⟩
    by_cases is : k < (K.D.comb i).shape.count ∨ e.val = 0
    · have re := re is
      refine spec_mono (lay_step g.lays i2.2 d w hk lt sz x1 n1 (inside_of ix) (inside_of inn) o (fun q hq z => congrArg (·.2) (one_value nd len (s1 hq) re.2 z)) es ra rb) fun s' ⟨z, _, d⟩ =>
        ⟨z, c, _, _, rest, todo, last, rfl, r, ah, d fun h hh => ?_, List.append_subset.2 ⟨s1, by simpa using re.2⟩, s2, lb, fun q hq => ?_⟩
      · rcases re.1.lt_or_eq with q | rfl
        · exact Seam.mem_places q lt hh
        · obtain q : e.val = 0 := by simpa using is
          exact q ▸ Seam.mem_start i2.1 (st _ (List.of_mem_zip re.2).1) hh
      · rcases all q hq with h | h | ⟨ev, h, pt⟩
        · exact .inl (List.mem_append_left _ h)
        · exact .inr (.inl h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (List.mem_append_right _ (List.mem_singleton.2 (one_value nd len hq re.2 (first pt).1)))
          · exact .inr (.inr ⟨ev, h, pt⟩)
    · refine spec_mono (lay_step g.lays i2.2 d w hk lt sz x1 n1 (inside_of ix) (inside_of inn) o (fun q hq z => ?_) es ra rb) fun s' ⟨z, d, _⟩ =>
        ⟨z, c, done, _, rest, todo, last, rfl, r, ah, d, s1, s2, lb, fun q hq => (all q hq).imp_right (.imp_right fun ⟨ev, h, pt⟩ => ?_)⟩
      · have := (d.2.2 q hq).1 0 (by decide)
        simp only [z, Seam.places, List.mem_append, List.mem_flatMap, List.mem_range] at this
        simp only [not_or] at is
        rcases this with ⟨_, a, _, _, b⟩ | b <;> simp [i2.1] at b <;> omega
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd (first pt).2 is
        · exact ⟨ev, h, pt⟩
  · rintro y ⟨c, done, _ | _, rest, todo, _, e, r, ⟨wk, -⟩, d, -, -, -, all⟩
    swap
    · cases e
    obtain _ | ⟨_ | _, rest⟩ := rest
    rotate_left
    · cases e
    · cases r
    obtain rfl : todo = [] := by simpa [walks] using wk
    exact ⟨c, d.1, d.2.1, fun q hq => d.2.2 q (by simpa using all q hq)⟩

end NistP.Small.Aeneas
