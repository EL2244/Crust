import Refine.SeedEngine.Proof.Program.Parts
/-! # Programs in which each source opens a region -/
noncomputable section
namespace Refine.Serac.Proof.Sources
open Aeneas Aeneas.Std seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit

/-- A source with its region. -/
structure Entry where
  family : Family
  ring : Ring
  count : Usize
  slot : Usize
  copy : Option Usize := none
  apart : Bool := false
def Entry.region (u : Use) (e : Entry) : Region :=
  ⟨u, e.family, unitOf e.ring, e.slot, 0#u32, (0#usize, 0#usize), e.copy, e.apart, word (room e.ring e.count.val), 0#usize⟩
/-- c holds the sources L alone, and wire number i fills region number i. -/
structure Laid (t : keys.Terms) (p : Parties) (c : Program) (L : List Entry) : Prop where
  fixed : c.refused = false ∧ c.plan.terms = t ∧ c.plan.parties = p
  empty : c.plan.steps.val = [] ∧ c.plan.lines.val = [] ∧ c.plan.ties.val = [] ∧ c.plan.publics.val = [] ∧
    c.plan.numbers.val = [] ∧ c.plan.factors.val = [] ∧ c.plan.seals = none ∧ c.plan.run = false
  regions : c.plan.regions.val = L.map (Entry.region .Source)
  nodes : c.plan.nodes.val.map (fun x => (x.ring, x.count, x.op)) = L.mapIdx fun i e => (e.ring, e.count, .Drawn (word i) 0#usize)
variable {t : keys.Terms} {p : Parties} {c : Program} {L : List Entry}
theorem Laid.length (h : Laid t p c L) : c.plan.nodes.val.length = L.length ∧ c.plan.regions.val.length = L.length :=
  ⟨by simpa using congrArg List.length h.nodes, by simp [h.regions]⟩

theorem Laid.apart (h : Laid t p c L) (hl : L.length < 2 ^ 20) (count slot : Usize) (copy : Option Usize) (hc : 0 < count.val) :
    (apart .Source .K count slot copy c).1 = word L.length ∧ (apart .Source .K count slot copy c).2.slot = c.slot ∧
      Laid t p (apart .Source .K count slot copy c).2 (L ++ [⟨.All, .K, count, slot, copy, true⟩]) := by
  obtain ⟨l1, l2⟩ := h.length
  refine ⟨congrArg word l1, rfl, ⟨by simp [Build.apart, apartAs, addNode, need, h.fixed.1, hc], h.fixed.2⟩, h.empty, ?_, ?_⟩
  · show (vec _).val = _
    rw [vec_val (by simp; omega), h.regions, List.map_append]; rfl
  · show List.map _ (vec _).val = _
    rw [vec_val (by simp; omega), List.map_append, List.mapIdx_concat, h.nodes, l2]; rfl

theorem drawnAs_fresh (c : Program) (u family ring count unit slot) (h : ∀ G ∈ c.plan.regions.val, G.apart = true ∨ G.family ≠ family ∨ G.unit ≠ unit) :
    drawnAs u family ring count unit slot false c =
      addNode ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, .Drawn (word c.plan.regions.val.length) 0#usize⟩
        (need { c with plan.regions := vec (c.plan.regions.val ++
          [⟨u, family, unit, slot, 0#u32, (0#usize, 0#usize), none, false, word (room ring count.val), 0#usize⟩]) }
          (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large))) := by
  unfold drawnAs
  dsimp only
  rw [List.filter_eq_nil_iff.2 fun i hi e => ?_]
  · simp
  · have hi := List.mem_range.1 hi
    rw [getElem!_pos _ i hi, decide_eq_true_eq, Region.mk.injEq] at e
    rcases h _ (List.getElem_mem hi) with a | a | a
    · simp [a] at e
    · exact a e.2.1
    · exact a e.2.2.1

theorem Laid.source (h : Laid t p c L) (hl : L.length < 2 ^ 20) (family : Family) {ring : Ring} (hr : ring = .K ∨ ring = .F ∨ ring = .P)
    (count : Usize) (hc : 0 < count.val) (ha : Admits c family)
    (fresh : ∀ e ∈ L, e.apart = true ∨ e.family ≠ family ∨ unitOf e.ring ≠ unitOf ring) :
    (source family ring count c).1 = word L.length ∧ (source family ring count c).2.slot = c.slot ∧
      Laid t p (source family ring count c).2 (L ++ [⟨family, ring, count, slotOf c ring, none, false⟩]) := by
  obtain ⟨l1, l2⟩ := h.length
  have inner : ¬ Build.Inner ring ∧ ¬ Binary ring ∧ unitOf ring ≠ .Large := by
    rcases hr with rfl | rfl | rfl <;> simp [Build.Inner, Binary, unitOf]
  have ad : Admits (need c (¬ Build.Inner ring)) family := by cases family <;> exact ha
  rw [Build.source, drawn, drawnAs_fresh _ _ _ _ _ _ _ fun G hG => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (h.regions ▸ hG); exact fresh e he]
  refine ⟨congrArg word l1, rfl, ⟨?_, h.fixed.2⟩, h.empty, ?_, ?_⟩
  · simp only [addNode, need, h.fixed.1, hc, inner.1, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨⟨by simp, ad, .inr inner.2⟩, trivial⟩
  · show (vec (c.plan.regions.val ++ _)).val = _
    rw [vec_val (by simp; omega), h.regions, List.map_append]; rfl
  · show List.map _ (vec (c.plan.nodes.val ++ _)).val = _
    rw [vec_val (by simp; omega), List.map_append, List.mapIdx_concat, h.nodes, ← l2]; rfl

/-- The first blinds, the keys of a keeper, and all sources of a release. -/
def tops (n : Usize) (κ : ℕ) : List Entry := (List.range κ).map fun s => ⟨.All, .K, n, word s, if 0 < s then some (word 0) else none, true⟩
def keyed (v : Usize) : List Entry :=
  [⟨.Known v 0#u32, .K, 2#usize, 0#usize, none, false⟩, ⟨.Known v 0#u32, .F, 1#usize, 0#usize, none, false⟩,
    ⟨.Known v 0#u32, .P, 6#usize, 0#usize, none, false⟩]
theorem Laid.inAll (h : Laid t p c []) (ht : t.slots.val ≤ 32) (count : Usize) (hc : 0 < count.val) :
    (sourceInAll count c).1.val = (List.range t.slots.val).map word ∧ (sourceInAll count c).2.slot = c.slot ∧
      Laid t p (sourceInAll count c).2 (tops count t.slots.val) := by
  have key (k) (hk : k ≤ 32) : ∀ a, a = (List.range k).mapM (m := Makes)
      (fun s => Build.apart .Source .K count (word s) (if 0 < s then some (word 0) else none)) c →
      a.1 = (List.range k).map word ∧ a.2.slot = c.slot ∧ Laid t p a.2 (tops count k) := by
    induction k with
    | zero => rintro _ rfl; exact ⟨rfl, rfl, h⟩
    | succ k ih =>
      rintro _ rfl
      obtain ⟨h1, h2, h3⟩ := ih (by omega) _ rfl
      obtain ⟨g1, g2, g3⟩ := h3.apart (by simp [tops]; omega) count (word k) (if 0 < k then some (word 0) else none) hc
      rw [List.range_succ, List.mapM_append, tops, List.range_succ, List.map_append, List.map_append]
      exact ⟨congrArg₂ (· ++ [·]) h1 (g1.trans (by simp [tops])), g2.trans h2, g3⟩
  obtain ⟨h1, h2, h3⟩ := key _ ht _ rfl
  simp only [sourceInAll, h.fixed.2.1, h.length.2, List.length_nil]
  exact ⟨by rw [h1, vec_val (by simp; omega)], h2, h3⟩

/-- The blocks of the regions that are no copies. -/
def ends (L : List Entry) : ℕ := ((L.filter (·.copy = none)).map fun e => blocksOf (unitOf e.ring) (word (room e.ring e.count.val)).val).sum
theorem ends_append (A B : List Entry) : ends (A ++ B) = ends A + ends B := by simp [ends]
theorem ends_tops (n : Usize) (hn : n.val ≤ 32) {κ : ℕ} (h : 0 < κ) : ends (tops n κ) = 2 * n.val := by
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [ends, tops, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, blocksOf, unitOf, room, unitBytes, word_val (show 4 * n.val < _ by omega)]
  simp; omega
theorem ends_keyed (l : List Usize) : ends (l.flatMap keyed) = 10 * l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons, ends_append, ih]
    simp [ends, keyed, blocksOf, unitOf, room, unitBytes, word_val]; omega
theorem placed_concat (l : List Region) (G : Region) : placed (l ++ [G]) = placed l ++ [{ G with start := (G.copy.elim
    (word ((((placed l).filter fun H => H.copy = none ∧ H.stream = G.stream).map fun H => blocksOf H.unit H.len.val).sum))
      fun i => (placed l)[i.val]!.start) }] := by
  unfold placed; rw [List.foldl_append]; rfl
/-- The start of each region: after all earlier ones, or at 0 for a copy of the first. -/
def startOf (A : List Entry) (e : Entry) : Usize := if e.copy = none then word (ends A) else 0#usize
theorem ends_eq (g : ℕ → Entry → Usize) (L : List Entry) : (((L.mapIdx fun i e => ({ e.region .Release with start := g i e } : Region)).filter
    fun H => H.copy = none ∧ H.stream = .Release).map fun H => blocksOf H.unit H.len.val).sum = ends L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [List.mapIdx_concat, List.filter_append, List.map_append, List.sum_append, ih, ends_append]
    by_cases c : e.copy = none <;> simp [ends, Entry.region, c]
theorem placed_entries (L : List Entry) (h : ∀ i (hi : i < L.length), ∀ j ∈ L[i].copy, j.val = 0 ∧ 0 < i) :
    placed (L.map (Entry.region .Release)) = L.mapIdx fun i e => { e.region .Release with start := startOf (L.take i) e } := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    have ih := ih fun i hi j hj => h i (by simp; omega) j (by rwa [List.getElem_append_left hi])
    have e0 := h L.length (by simp)
    simp only [List.getElem_concat_length] at e0
    rw [List.map_append, List.map_singleton, placed_concat, ih, List.mapIdx_concat, List.take_left' rfl]
    congr 1
    · refine List.ext_getElem (by simp) fun i h1 _ => ?_
      simp only [List.getElem_mapIdx]
      rw [List.take_append_of_le_length (by simp at h1; omega)]
    · refine congrArg (fun s => [{ e.region .Release with start := s }]) ?_
      cases hc : e.copy with
      | none => rw [show (e.region .Release).copy = none from hc, startOf, if_pos hc, ← ends_eq]; rfl
      | some j =>
        obtain ⟨j0, pos⟩ := e0 j hc
        rw [show (e.region .Release).copy = some j from hc, startOf, if_neg (by simp [hc]), Option.elim_some, j0,
          getElem!_pos _ 0 (by simpa using pos), List.getElem_mapIdx]
        show startOf _ _ = _
        unfold startOf
        split
        · exact UScalar.eq_of_val_eq (word_val (by simp [ends]))
        · rfl

/-- The plan of such a program: wire i reads region i, which starts after the earlier ones. -/
theorem Laid.outside (h : Laid t p c L) (hl : L.length < 2 ^ 20) (hc : ∀ i (hi : i < L.length), ∀ j ∈ L[i].copy, j.val = 0 ∧ 0 < i) :
    ∃ P ∈ outside c, P.terms = t ∧ P.publics.val = [] ∧ P.steps.val = [] ∧ (∀ k, GuardedAs P k) ∧ P.nodes.val.length = L.length ∧ ∀ A e B, L = A ++ e :: B →
      (node P A.length).ring = e.ring ∧ (node P A.length).count = e.count ∧ (node P A.length).op = .Drawn (word A.length) 0#usize ∧
      region P A.length = { e.region .Release with start := startOf A e } := by
  have nodes (i) (hi : i < L.length) : ((node c.plan i).ring, (node c.plan i).count, (node c.plan i).op) =
      (L[i].ring, L[i].count, .Drawn (word i) 0#usize) := by
    have := congrArg (·[i]?) h.nodes
    simpa [node, h.length.1, hi] using this
  refine ⟨_, if_pos ⟨h.fixed.1, h.empty.1, h.empty.2.1, h.empty.2.2.1, ⟨h.empty.2.2.2.2.1, h.empty.2.2.2.2.2.1, h.empty.2.2.2.1⟩, fun x hx => ?_⟩,
    h.fixed.2.1, h.empty.2.2.2.1, h.empty.1, fun k => by
      simp only [GuardedAs, h.empty.2.2.2.2.2.2.1]; exact .inr ⟨h.empty.1, h.empty.2.1, h.empty.2.2.2.2.2.2.2⟩, h.length.1, ?_⟩
  rotate_left
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := nodes i (h.length.1 ▸ hi)
    simp only [node, getElem!_pos c.plan.nodes.val i hi, Prod.mk.injEq] at this
    exact ⟨_, _, .inl this.2.2⟩
  · rintro A e B rfl
    have := nodes A.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, Prod.mk.injEq] at this
    refine ⟨this.1, this.2.1, this.2.2, ?_⟩
    have e' : (c.plan.regions.val.map fun G => { G with stream := Use.Release }) = (A ++ e :: B).map (Entry.region .Release) := by
      rw [h.regions, List.map_map]; rfl
    show (vec _).val[A.length]! = _
    rw [e', placed_entries _ hc, vec_val (by simp at hl ⊢; omega), getElem!_pos _ _ (by simp), List.getElem_mapIdx]
    simp

end Refine.Serac.Proof.Sources
