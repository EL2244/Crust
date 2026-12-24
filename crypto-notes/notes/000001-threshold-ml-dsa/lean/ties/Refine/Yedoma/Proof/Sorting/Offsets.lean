import Refine.Yedoma.Proof.Sorting.Down
/-! # Steps 2 and 3 together: the total and the offsets of blocks -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter (Row conv prefixes node ones blocks)
open _root_.ExactSeeds.Proof.Sorter
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k r L : ℕ} {φ : ℕ → Row}

theorem filterMap_all {α β : Type} {f : α → Option β} {P : ℕ → β → Prop} : ∀ {l : List α},
    (∀ i (h : i < l.length), ∃ c, f l[i] = some c ∧ P i c) →
    (l.filterMap f).length = l.length ∧ ∀ i (h : i < (l.filterMap f).length), P i (l.filterMap f)[i]
  | [], _ => by simp
  | x :: l, h => by
    obtain ⟨c, e, hc⟩ := h 0 (by simp)
    have ih := filterMap_all (P := fun i => P (i + 1)) (l := l) fun i hi => h (i + 1) (by simpa using hi)
    simp only [List.getElem_cons_zero] at e
    simp only [List.filterMap_cons, e, List.length_cons, ih.1, true_and]
    rintro (_ | i) hi
    exacts [hc, ih.2 i (by omega)]

/-- Entry e of the offsets of the next nodes, from level i up. -/
def nextFrom (s : Shape) (l : List (Counts W)) (zeros : W) (e i : ℕ) : List (Run W) :=
  ((List.range' i (s.levels - i)).filterMap fun i => l[s.levels - i]?.map fun c => c.entry e (c.outer / s.fans[i]!) zeros) ++
    (l.take 1).map (·.entry e 0 zeros)

theorem nextFrom_holds {kind : profile.Kind} {l : List (Counts W)} {stop : Counts W} {zeros : W} {e : ℕ} (he : e < (shape kind).slots)
    (h0 : l[0]? = some stop) (hs : Offsets V u kind n (r + 1) φ 64 (shape kind).levels stop)
    (hl : ∀ i < (shape kind).levels, ∃ c, l[(shape kind).levels - i]? = some c ∧ Offsets V u kind n r φ (shape kind).slots i c)
    (hz : V.Is u zeros (32 * n) 0 ∨ V.Is u zeros ((shape kind).blocks * n) 0) : ∀ t i, i + t = (shape kind).levels →
    let x := nextFrom (shape kind) l zeros e i
    total x = width (shape kind) i * n ∧ x.length = t + 1 ∧ (∀ y ∈ x, ∃ N, V.Has u y.1 N ∧ y.2.1 + y.2.2 ≤ N) ∧
    (V.Agrees u → ∀ a < n, Fine (layoutOf kind) (φ a) → ∀ v < width (shape kind) i,
      joined V.val x (pos (fansFrom (shape kind) i) v * n + a) =
        just (ones (φ a) (8 * blocks (lowerLevels (shape kind) i) * (r * width (shape kind) i + v + 1))) e) := by
  obtain ⟨Z, hz, hZ⟩ : ∃ Z, V.Is u zeros Z 0 ∧ 32 * n ≤ Z := hz.elim (⟨_, ·, le_rfl⟩) fun h =>
    ⟨_, h, Nat.mul_le_mul_right _ (by cases kind <;> decide)⟩
  intro t
  induction t with
  | zero =>
    rintro _ rfl
    have e1 : nextFrom (shape kind) l zeros e ((shape kind).levels + 0) = [stop.entry e 0 zeros] := by
      cases l with
      | nil => simp at h0
      | cons x l => simp at h0; simp [nextFrom, h0]
    obtain ⟨s1, s2, s3⟩ := hs
    simp only [Nat.add_zero, width_top, Nat.one_mul, fansFrom_top] at *
    obtain ⟨a1, a2, a3⟩ := s1.entry (i := 0) hz (by omega) (by omega) e
    have := (shape_numbers kind).2.2.2.2.2.1
    rw [e1]
    refine ⟨by simp [total, a1, s2], rfl, by simpa using a2, fun ag a ha fine v hv => ?_⟩
    obtain rfl : v = 0 := by omega
    have := s3 ag a ha fine 0 (by omega) e (by omega)
    simp only [pos, Nat.zero_mul, Nat.zero_add] at this ⊢
    rw [joined_one _ _ (by omega), a3 ag a (by omega), Nat.zero_add, this]
    simp
  | succ t ih =>
    intro i hi
    have hil : i < (shape kind).levels := by omega
    obtain ⟨c, hc, c1, c2, c3⟩ := hl i hil
    obtain ⟨i1, i2, i3, i4⟩ := ih (i + 1) (by omega)
    have hw := width_cons kind hil
    obtain ⟨f1, -⟩ := level_facts kind i hil
    have w2 := Nat.mul_le_mul_right n (width_facts kind i hil.le).2.1
    generalize hO : width (shape kind) (i + 1) * n = O at *
    have co : c.outer = (shape kind).fans[i]! * O := by rw [c2, hw, ← hO, Nat.mul_assoc]
    have le : O ≤ c.outer := by rw [co]; exact Nat.le_mul_of_pos_left _ (by omega)
    have e1 : nextFrom (shape kind) l zeros e i = [c.entry e O zeros] ++ nextFrom (shape kind) l zeros e (i + 1) := by
      simp only [nextFrom, show (shape kind).levels - i = (shape kind).levels - (i + 1) + 1 by omega, List.range'_succ]
      rw [List.filterMap_cons, hc, Option.map_some, co, Nat.mul_div_cancel_left _ (by omega)]
      rfl
    obtain ⟨a1, a2, a3⟩ := c1.entry (i := O) hz (by omega) le e
    simp only [e1]
    refine ⟨?_, by simp [i2], ?_, fun ag a ha fine v hv => ?_⟩
    · simp only [total, List.map_append, List.sum_append] at i1 ⊢
      simp [a1, i1]; omega
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      exacts [by rw [List.mem_singleton.1 hy]; exact a2, i3 y hy]
    · generalize hm : (shape kind).fans[i]! = m at *
      have hv' : v / m < width (shape kind) (i + 1) := Nat.div_lt_of_lt_mul (hw ▸ hv)
      have hk : v % m < m := Nat.mod_lt _ (by omega)
      have lane (k) (hk : k < m) := pos_child (n := n) (v := v / m) (a := a) hil (hm ▸ hk)
      have ho := pos_lane (v := v / m) (show i + 1 ≤ _ from hil) ha
      rw [hm, hO] at lane
      rw [hO] at ho
      have hd := Nat.div_add_mod v m
      rw [← hd, lane _ hk, hd, joined_append]
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, co, Nat.add_zero]
      by_cases last : v % m + 1 < m
      · have := lane_lt (show v % m < m - 1 by omega) ho
        rw [Nat.sub_mul, Nat.one_mul] at this
        rw [if_pos this, joined_one _ _ (by rw [a1, co]; exact this), a3 ag _ (by rw [co]; exact this),
          ← Nat.add_assoc O, show O + v % m * O = (v % m + 1) * O by ring, ← lane _ last, ← Nat.add_assoc, hd,
          c3 ag a ha fine (v + 1) (by rw [hw, ← hd, Nat.add_assoc, Nat.mul_comm m, Nat.mul_comm m]; exact lane_lt hv' last) e he, Nat.add_assoc]
      · obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
        have e' : v % (m + 1) = m := by omega
        rw [e', Nat.succ_mul, Nat.add_sub_cancel, if_neg (by omega), Nat.add_sub_cancel_left, i4 ag a ha fine _ hv', lowerLevels, hm,
          blocks_cons, hw]
        congr 2
        rw [e'] at hd
        conv_rhs => rw [← hd]
        ring

theorem offsets_holds (hC : Units G V L) {kind : profile.Kind} {w : W} (h1 : 1 ≤ n) (hn : n ≤ 64) (hL : 4 * ((shape kind).blocks * n) ≤ L)
    (hw : V.Has u w (((shape kind).caps[0]! + 1) * ((shape kind).blocks * n)))
    (hv : V.Agrees u → ∀ a < n, ∀ b < (shape kind).blocks, rowAt V (.whole w ((shape kind).blocks * n) ((shape kind).caps[0]! + 1))
      ((shape kind).position b * n + a) = (layoutOf kind).leaf (φ a) b) :
    V.Gives 9800 u (G.offsets (shape kind) (.whole w ((shape kind).blocks * n) ((shape kind).caps[0]! + 1))) fun x u' =>
      V.Has u' x.1.wire (((shape kind).slots + 1) * n) ∧ V.Has u' x.2.1 ((shape kind).slots * ((shape kind).blocks * n)) ∧ V.Has u' x.2.2 ((shape kind).slots * ((shape kind).blocks * n)) ∧
      (V.Agrees u' → ∀ a < n, (∀ e ≤ (shape kind).slots, V.val x.1.wire (e * n + a) = (layoutOf kind).total (φ a) e) ∧
        (Fine (layoutOf kind) (φ a) → ∀ b < (shape kind).blocks, ∀ e < (shape kind).slots,
          V.val x.2.1 (e * ((shape kind).blocks * n) + ((shape kind).position b * n + a)) = (layoutOf kind).before (φ a) b e ∧
          V.val x.2.2 (e * ((shape kind).blocks * n) + ((shape kind).position b * n + a)) =
            (layoutOf kind).before (φ a) b e + (layoutOf kind).before (φ a) (b + 1) e)) := by
  obtain ⟨s1, -, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := shape_numbers kind
  obtain ⟨l1, -, l3, l4, l5, l6⟩ := layout_facts kind
  obtain ⟨w1, w2, -⟩ := width_facts kind 0 (by omega)
  have top := (width_facts kind _ le_rfl).2.2.1
  rw [width_top, Nat.mul_one] at top
  have hB : (shape kind).blocks * n = (shape kind).wide * (width (shape kind) 0 * n) := by rw [s1, Nat.mul_assoc]
  have := Nat.mul_le_mul s10 hn
  have := Nat.mul_le_mul w2 hn
  have := Nat.mul_pos s9 h1
  have place (r v a) (hr : r < (shape kind).wide) (hv : v < width (shape kind) 0) :
      (shape kind).position (r * width (shape kind) 0 + v) * n + a = r * (width (shape kind) 0 * n) + (pos (fansFrom (shape kind) 0) v * n + a) := by
    rw [position_eq kind _ (s1 ▸ lane_lt hr hv), lane_div hv, lane_mod hv]; ring
  obtain ⟨d, e1, e2, hd⟩ : ∃ d, d ≤ 72 ∧ (shape kind).wide * (d * width (shape kind) 0) = 4608 ∧ 1152 * n ≤ d * unit L := by
    obtain ⟨b1, -, b3, -⟩ := blocks_facts kind
    have := Nat.mul_le_mul_left (4608 / (shape kind).blocks) (show (shape kind).blocks * n ≤ 4 * unit L by unfold unit; omega)
    rw [← Nat.mul_assoc, b3, Nat.mul_left_comm] at this
    exact ⟨_, Nat.div_le_div_left b1 (by omega), by rw [Nat.mul_left_comm, ← s1, b3], by omega⟩
  unfold Gates.offsets
  refine hC.bind (hC.zeros u _ (by simp only [Counts.whole, lanes]; omega)) (by omega) fun zeros u₁ a₁ hz => ?_
  refine hC.bind ((hC.mapM (k := d * width (shape kind) 0 + 6) (fun r (x : List (List (Counts W)) × Counts W) u' => x.1.length = (shape kind).levels ∧
      (∀ j (h : j < x.1.length), Level V u' (shape kind) n r (fun a => (layoutOf kind).leaf (φ a)) j x.1[j]) ∧
        Nodes V u' (shape kind) n r (fun a => (layoutOf kind).leaf (φ a)) (shape kind).levels x.2)
      (fun _ _ _ _ _ l h => ⟨h.1, fun j hj => (h.2.1 j hj).later l, h.2.2.later l⟩) fun r hr u' l => ?_).more (k' := 4644)
      (by rw [List.length_range, Nat.mul_add]; omega)) (by omega) ?_
  · simp only [List.length_range, List.getElem_range] at hr ⊢
    obtain ⟨c1, c2, c3⟩ := (ok_whole (l.has (a₁.has hw)) (by omega) (by omega)).child (m := (shape kind).wide) (i := r) hB hr (by simp [Counts.whole]; omega)
    refine upward_holds hC ⟨c1, c2, rfl, by simpa [Counts.child, Counts.whole], fun ag a ha v hv' => ?_⟩ hd
    rw [c3, ← place r v a hr hv', hv (a₁.agrees (l.agrees ag)) a ha _ (s1 ▸ lane_lt hr hv')]
    rfl
  rintro up u₂ a₂ ⟨ulen, ups⟩
  simp only [List.length_range] at ulen
  refine hC.bind ((prefixes_holds hC (c := (shape kind).caps[(shape kind).levels]!) (O := n) (R := fun a => node ((layoutOf kind).leaf (φ a)) (layoutOf kind).inner)
    (by simp [ulen]; omega) ?_ ?_ s11.ge (fun i h0 hi => root_facts kind i (by simpa [ulen] using hi) h0) hd).more (k' := 5 * 73)
    (Nat.mul_le_mul (by simp [ulen]; omega) (by omega))) (by omega) ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨-, -, b1, b2, b3, -⟩ := ups i hi
    exact ⟨b1, by rw [b2, width_top, Nat.one_mul], b3⟩
  · intro ag a ha i hi
    have := (ups i (by simpa using hi)).2.2.2.2.2.2 ag a ha 0 (by rw [width_top]; omega)
    rw [fansFrom_top, width_top] at this
    simpa [pos, l1] using this
  rintro first v₃ a₃ ⟨flen, firsts⟩
  simp only [List.length_map, ulen] at flen
  have roots (i) (hi : i < first.length) (ag : V.Agrees v₃) (a) (ha : a < n) : rowAt V first[i] a = (layoutOf kind).root (φ a) (i + 1) := by
    rw [(firsts i hi).2.2.2.2 ag a ha]
    exact prefixes_congr _ fun j hj => ⟨(l6 j (by omega)).symm, rfl⟩
  have offs (i) (hi : i < first.length) : Offsets V v₃ kind n (i + 1) φ 64 (shape kind).levels first[i] := by
    refine ⟨(firsts i hi).1, by rw [(firsts i hi).2.1, width_top, Nat.one_mul], fun ag a ha fine v hv e _ => ?_⟩
    rw [width_top] at hv ⊢
    obtain rfl : v = 0 := by omega
    rw [fansFrom_top, pos, Nat.zero_mul, Nat.zero_add, roots i hi ag a ha, root_good fine (by omega), l1]
    simp
  refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
  rintro _ u₃ _ ⟨rfl, rfl⟩
  rw [(ups 0 (by omega)).2.2.2.1, width_top, Nat.one_mul]
  refine hC.bind (wire_holds hC (a := .One) (by simp only [lanes]; omega) (by simp)) (by omega) fun one u₄ a₄ h₄ => ?_
  have hz₄ := a₄.is (a₃.is (a₂.is hz))
  refine hC.bind ((hC.mapM (k := d * width (shape kind) 0 + 10) (fun r (out : List (Counts W)) u' => (∃ stop, out[0]? = some stop ∧ Offsets V u' kind n (r + 1) φ 64 (shape kind).levels stop) ∧
      ∀ i < (shape kind).levels, ∃ c, out[(shape kind).levels - i]? = some c ∧ Offsets V u' kind n r φ (shape kind).slots i c)
      (fun _ _ _ _ _ l h => ⟨h.1.imp fun _ h => ⟨h.1, h.2.later l⟩, fun i hi => (h.2 i hi).imp fun _ h => ⟨h.1, h.2.later l⟩⟩)
      fun r hr u' l => ?_).more (k' := 4668) (by rw [List.length_range, Nat.mul_add]; omega)) (by omega) ?_
  · simp only [List.length_range, List.getElem_range] at hr ⊢
    refine hC.bind (k₁ := 0) (hC.entry (by simp; omega)) (by omega) ?_
    rintro start _ _ ⟨hs, rfl⟩
    refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine (downward_holds hC hn hr ?_ ⟨(ups r _).1, fun j hj => ((((ups r _).2.1 j hj).later a₃).later a₄).later l⟩ (l.is hz₄) hd).imp
      fun out u'' l' h => ⟨⟨_, h.2.1, (((offs r _).later a₄).later l).later l'⟩, h.2.2⟩
    subst hs
    cases r with
    | succ r => exact ((offs r _).later a₄).later l
    | zero =>
      refine ⟨ok_whole (by simpa using l.has h₄.1) (by omega) (by omega), by rw [width_top, Nat.one_mul]; rfl, fun ag a ha _ v hv e _ => ?_⟩
      rw [width_top] at hv ⊢
      obtain rfl : v = 0 := by omega
      simp only [List.getElem_cons_zero, rowAt_whole, fansFrom_top, pos, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, ones_zero, «only»]
      split_ifs <;> first | omega | rfl | (obtain rfl : e = 0 := by omega); simpa using h₄.2 (l.agrees ag) a ha
  rintro ends u₅ a₅ ⟨elen, endss⟩
  simp only [List.length_range] at elen
  have hz₅ := a₅.is hz₄
  obtain ⟨lo1, lo2⟩ := filterMap_all (l := ends) (f := (·[(shape kind).levels]?)) (P := fun r c => Offsets V u₅ kind n r φ (shape kind).slots 0 c)
    fun r hr => (endss r hr).2 0 (by cases kind <;> decide)
  refine hC.bind (entries_holds hC (O := width (shape kind) 0 * n) (len := (shape kind).slots) (fun x hx => ?_) hz₅ ?_ (by omega)
    (by omega) (by rw [lo1, elen, ← hB]; omega)) (by omega) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨(lo2 i hi).1, (lo2 i hi).2.1⟩
  · exact hB ▸ Nat.le_mul_of_pos_left _ (by omega)
  rintro before u₆ a₆ ⟨b1, b2⟩
  have nx (e) (he : e < (shape kind).slots) (r) (hr : r < ends.length) := (endss r hr).1.elim fun stop h =>
    nextFrom_holds he h.1 (h.2.later a₆) (fun i hi => ((endss r hr).2 i hi).imp fun _ h => ⟨h.1, h.2.later a₆⟩) (.inr (a₆.is hz₅)) _ 0
      (Nat.zero_add _)
  have eq : Counts.next (shape kind) ends zeros = (List.range (shape kind).slots).flatMap fun e => ends.flatMap fun l => nextFrom (shape kind) l zeros e 0 := by
    simp [Counts.next, nextFrom, List.range_eq_range']
  have inner (e) (he : e < (shape kind).slots) (l) (hl : l ∈ ends) : total (nextFrom (shape kind) l zeros e 0) = width (shape kind) 0 * n := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact (nx e he i hi).1
  have outer (e) (he : e ∈ List.range (shape kind).slots) : total (ends.flatMap fun l => nextFrom (shape kind) l zeros e 0) = (shape kind).blocks * n := by
    rw [total_flatMap (inner e (List.mem_range.1 he)), elen, hB]
  have tot : total (Counts.next (shape kind) ends zeros) = (shape kind).slots * ((shape kind).blocks * n) := by rw [eq, total_flatMap outer, List.length_range]
  have := Nat.mul_le_mul s6 (show (shape kind).blocks * n ≤ 192 * 64 by omega)
  refine hC.bind (hC.concat u₆ _ ?_ (by rw [← total, tot, lanes]; omega) ?_) (by omega) ?_
  · have : ∀ e ∈ List.range (shape kind).slots, (ends.flatMap fun l => nextFrom (shape kind) l zeros e 0).length ≤ 30 := fun e he => by
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 5 fun x hx => ?_).trans (by simp; omega)
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      rw [(nx e (List.mem_range.1 he) i hi).2.1]; omega
    rw [eq, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 30 fun x hx => ?_).trans_lt (by simp [lanes]; omega)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact this e he
  · intro x hx
    simp only [eq, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨e, he, l, hl, hx⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact (nx e he i hi).2.2.1 x hx
  rintro after u₇ a₇ ⟨c1, c2⟩
  rw [← total, tot] at c1 c2
  rw [lo1, elen, ← hB] at b1
  refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
  rintro last _ _ ⟨hlast, rfl⟩
  refine hC.bind (hC.xor _ _ _ _ (a₇.has b1) c1) (by omega) fun steps u₈ a₈ h₈ => hC.pure ?_
  obtain ⟨d1, d2, d3, d4, -⟩ := firsts ((shape kind).wide - 1) (by omega)
  rw [← hlast] at d1 d2 d3 d4
  rw [if_neg (by omega), s12] at d4
  have d3 := d3 (by omega)
  have d5 : last.start = 0 := by have := d1.start; omega
  have back (ag : V.Agrees u₈) : V.Agrees u₃ := a₄.agrees (a₅.agrees (a₆.agrees (a₇.agrees (a₈.agrees ag))))
  refine ⟨?_, a₈.has (a₇.has b1), h₈.1, fun ag a ha => ⟨fun e he => ?_, fun fine b hb e he => ?_⟩⟩
  · simpa [d2, d3, d4] using a₈.has (a₇.has (a₆.has (a₅.has (a₄.has d1.has))))
  · have := congrFun (roots ((shape kind).wide - 1) (by omega) (back ag) a ha) e
    rw [← hlast, rowAt, if_pos (by omega), d2, d3, d5] at this
    simpa [ExactSeeds.Sorter.Layout.total, l4, show (shape kind).wide - 1 + 1 = (shape kind).wide by omega] using this
  · have hr : b / width (shape kind) 0 < (shape kind).wide := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← s1]; exact hb)
    have hv : b % width (shape kind) 0 < width (shape kind) 0 := Nat.mod_lt _ w1
    have hd : b / width (shape kind) 0 * width (shape kind) 0 + b % width (shape kind) 0 = b := Nat.div_add_mod' _ _
    have ho := pos_lane (kind := kind) (v := b % width (shape kind) 0) (Nat.zero_le _) ha
    have hp := place _ _ a hr hv
    rw [hd] at hp
    have e1 : V.val before (e * ((shape kind).blocks * n) + ((shape kind).position b * n + a)) = (layoutOf kind).before (φ a) b e := by
      have := b2 (a₇.agrees (a₈.agrees ag)) e he (b / width (shape kind) 0) (by omega) _ ho
      rw [(lo2 _ _).2.2 (a₆.agrees (a₇.agrees (a₈.agrees ag))) a ha fine _ hv e he, hd, lo1, elen, ← hB, ← hp] at this
      rw [this, before_good fine (b := b) (by omega) (show e < _ by omega)]
      simp [lowerLevels, blocks_nil]
    refine ⟨e1, ?_⟩
    have lt : (shape kind).position b * n + a < (shape kind).blocks * n := lane_lt (position_below kind hb) ha
    rw [h₈.2 ag _ (lane_lt he lt), Pi.add_apply, e1, c2 (a₈.agrees ag) _ (lane_lt he lt), eq,
      joined_flatMap _ outer (by simpa using he) lt, List.getElem_range, hp, joined_flatMap _ (inner e he) (by omega) ho,
      (nx e he _ _).2.2.2 (a₇.agrees (a₈.agrees ag)) a ha fine _ hv, hd, before_good fine (b := b + 1) (by omega) (show e < _ by omega)]
    simp [lowerLevels, blocks_nil]
end Refine.Yedoma.Proof.Sorting
