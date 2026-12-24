import Refine.RimeEarned.Proof.Lists
import Refine.RimeCappedAny.Statement.World
import Rust.RimeEarnedHeld.Funs.Picks
/-! # The calls of picks.rs list the sublists of one size in order -/
noncomputable section
namespace Refine.RimeEarned.Picks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false

theorem mem_subsets : ∀ (l : List ℕ) (k : ℕ) (x : List ℕ), x ∈ subsets k l ↔ x.Sublist l ∧ x.length = k
  | l, 0, x => by
    rw [subsets, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist l, h⟩, fun h => h.2⟩
  | [], k + 1, x => by
    rw [subsets, List.sublist_nil]
    exact ⟨fun h => absurd h List.not_mem_nil, fun h => by rw [h.1] at h; simp at h⟩
  | a :: l, k + 1, x => by
    rw [subsets, List.mem_append, List.mem_map, mem_subsets l (k + 1) x, List.sublist_cons_iff]
    constructor
    · rintro (⟨y, hy, rfl⟩ | h)
      · rw [mem_subsets l k y] at hy
        exact ⟨.inr ⟨y, rfl, hy.1⟩, by simp [hy.2]⟩
      · exact ⟨.inl h.1, h.2⟩
    · rintro ⟨h | ⟨y, rfl, hy⟩, e⟩
      · exact .inr ⟨h, e⟩
      · exact .inl ⟨y, (mem_subsets l k y).2 ⟨hy, by simpa using e⟩, rfl⟩
theorem subsets_length : ∀ (l : List ℕ) (k : ℕ), (subsets k l).length = l.length.choose k
  | l, 0 => by simp [subsets]
  | [], k + 1 => by simp [subsets]
  | a :: l, k + 1 => by
    rw [subsets, List.length_append, List.length_map, subsets_length l k, subsets_length l (k + 1), List.length_cons,
      Nat.choose_succ_succ]
theorem subsets_nodup : ∀ (l : List ℕ) (k : ℕ), l.Nodup → (subsets k l).Nodup
  | l, 0, _ => by simp [subsets]
  | [], k + 1, _ => by simp [subsets]
  | a :: l, k + 1, h => by
    rw [List.nodup_cons] at h
    rw [subsets, List.nodup_append]
    refine ⟨(subsets_nodup l k h.2).map fun _ _ e => (List.cons.inj e).2, subsets_nodup l (k + 1) h.2, fun x hx y hy e => ?_⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact h.1 (((mem_subsets l _ y).1 hy).1.subset (e ▸ List.mem_cons_self))
theorem subsets_map (f : ℕ → ℕ) : ∀ (l : List ℕ) (k : ℕ), subsets k (l.map f) = (subsets k l).map (List.map f)
  | l, 0 => by simp [subsets]
  | [], k + 1 => by simp [subsets]
  | a :: l, k + 1 => by
    rw [List.map_cons, subsets, subsets, subsets_map f l k, subsets_map f l (k + 1), List.map_append, List.map_map,
      List.map_map]
    rfl

/-! ## From one choice to the next -/
/-- The rising list that follows x among the lists of its length with entries below n, if there is one. -/
def after (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | a :: t => match after n t with
    | some t' => some (a :: t')
    | none => if a = n - (t.length + 1) then none else some (List.range' (a + 1) (t.length + 1))
/-- Each entry of the list is followed by the next one, and the last by e. -/
def Linked (n : ℕ) : List (List ℕ) → Option (List ℕ) → Prop
  | [], _ => True
  | x :: l, e => after n x = l.head?.or e ∧ Linked n l e
theorem linked_append (n : ℕ) (e : Option (List ℕ)) (B : List (List ℕ)) (hB : Linked n B e) :
    ∀ A, Linked n A (B.head?.or e) → Linked n (A ++ B) e
  | [], _ => hB
  | x :: A, h => ⟨h.1.trans (by rw [← Option.or_assoc, ← List.head?_append]; rfl), linked_append n e B hB A h.2⟩
theorem linked_cons (n a k : ℕ) : ∀ A : List (List ℕ), (∀ x ∈ A, x.length = k) → Linked n A none →
    Linked n (A.map (a :: ·)) (if a = n - (k + 1) then none else some (List.range' (a + 1) (k + 1)))
  | [], _, _ => trivial
  | x :: A, hl, h => by
    refine ⟨?_, linked_cons n a k A (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h.2⟩
    have e := h.1
    rw [Option.or_none] at e
    rw [after, e, hl x List.mem_cons_self]
    cases A <;> rfl
theorem linked (n : ℕ) : ∀ m lo k, lo + m = n → k ≤ m →
    Linked n (subsets k (List.range' lo m)) none ∧ (subsets k (List.range' lo m)).head? = some (List.range' lo k)
  | m, lo, 0, _, _ => by rw [subsets]; exact ⟨⟨rfl, trivial⟩, rfl⟩
  | 0, _, k + 1, _, h => by omega
  | m + 1, lo, k + 1, e, h => by
    obtain ⟨h1, h2⟩ := linked n m (lo + 1) k (by omega) (by omega)
    have c := linked_cons n lo k _ (fun x hx => ((mem_subsets _ _ x).1 hx).2) h1
    rw [List.range'_succ, subsets]
    refine ⟨?_, by rw [List.head?_append, List.head?_map, h2, List.range'_succ]; rfl⟩
    by_cases d : k + 1 ≤ m
    · obtain ⟨h3, h4⟩ := linked n m (lo + 1) (k + 1) (by omega) d
      refine linked_append n none _ h3 _ ?_
      rwa [if_neg (by omega), ← Option.or_none (o := some _), ← h4] at c
    · have z : subsets (k + 1) (List.range' (lo + 1) m) = [] := by
        rw [← List.length_eq_zero_iff, subsets_length, List.length_range', Nat.choose_eq_zero_of_lt (by omega)]
      rwa [z, List.append_nil, ← if_pos (c := lo = n - (k + 1)) (by omega) (t := none) (e := some (List.range' (lo + 1) (k + 1)))]
theorem linked_get (n : ℕ) : ∀ (L : List (List ℕ)) (i : ℕ) (x : List ℕ), Linked n L none → L[i]? = some x →
    after n x = L[i + 1]?
  | [], _, _, _, h => by simp at h
  | y :: L, 0, x, h, e => by
    obtain rfl : y = x := by simpa using e
    rw [h.1, Option.or_none, List.head?_eq_getElem?]; rfl
  | y :: L, i + 1, x, h, e => linked_get n L i x h.2 (by simpa using e)
/-- The places from a on stand as high as they can, and the place before them does not. -/
theorem after_eq (n : ℕ) : ∀ (x : List ℕ) (a : ℕ), x.length ≤ n → a ≤ x.length →
    (∀ j, a ≤ j → j < x.length → x[j]! = n - x.length + j) → (a ≠ 0 → x[a - 1]! ≠ n - x.length + a - 1) →
    after n x = if a = 0 then none else some (x.take (a - 1) ++ List.range' (x[a - 1]! + 1) (x.length - a + 1))
  | [], a, _, h, _, _ => by obtain rfl : a = 0 := by simpa using h
                            rfl
  | b :: t, a, hn, ha, h1, h2 => by
    rw [List.length_cons] at hn ha h1 h2
    have ih := after_eq n t (a - 1) (by omega) (by omega) (fun j hj hj' => by
      have := h1 (j + 1) (by omega) (by omega)
      rw [List.getElem!_cons_succ] at this; omega) (fun c => by
      have := h2 (by omega)
      rw [show a - 1 = a - 1 - 1 + 1 by omega, List.getElem!_cons_succ] at this; omega)
    rw [after, ih]
    rcases a with _ | _ | a
    · have := h1 0 le_rfl (by omega)
      rw [List.getElem!_cons_zero] at this
      simp [this]
    · have := h2 (by omega)
      rw [show 0 + 1 - 1 = 0 from rfl, List.getElem!_cons_zero] at this
      simp only [Nat.zero_add, Nat.sub_self, if_true, List.length_cons, List.take_zero, List.nil_append, List.getElem!_cons_zero]
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, List.length_cons, List.take_succ_cons, List.cons_append,
        List.getElem!_cons_succ, Nat.add_sub_add_right]

variable [rime_earned.Ext]
theorem size_get (l : List Usize) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
theorem rising_spec (pick : Slice Usize) (n : Usize) (hn : pick.val.length ≤ n.val) : picks.rising pick n ⦃ a =>
    a.val ≤ pick.val.length ∧ (∀ j, a.val ≤ j → j < pick.val.length → (nats pick.val)[j]! = n.val - pick.val.length + j) ∧
      (a.val ≠ 0 → (nats pick.val)[a.val - 1]! ≠ n.val - pick.val.length + a.val - 1) ⦄ := by
  unfold picks.rising picks.rising_loop
  refine loop.spec_decr_nat (fun a : Usize => a.val) (fun a => a.val ≤ pick.val.length ∧
    ∀ j, a.val ≤ j → j < pick.val.length → (nats pick.val)[j]! = n.val - pick.val.length + j) _ _ _ ?_
    ⟨by simp, fun j h h' => by simp at h; omega⟩
  rintro a ⟨h1, h2⟩
  unfold picks.rising_loop.body
  split_ifs with c
  · have c : 0 < a.val := c
    step as ⟨i, hi⟩
    refine spec_bind (slice_index pick i (by omega)) fun u hu => ?_
    have eu : u.val = (nats pick.val)[a.val - 1]! := by rw [hu, size_get, hi]
    have el : (Slice.len pick).val = pick.val.length := by simp
    have := n.hBounds
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    split_ifs with d
    · have d : u.val = i5.val := congrArg UScalar.val d
      step as ⟨a1, ha1⟩
      refine ⟨by omega, fun j hj hj' => ?_, by omega⟩
      by_cases q : j = a.val - 1
      · rw [q, ← eu]; omega
      · exact h2 j (by omega) hj'
    · have d : u.val ≠ i5.val := fun q => d (UScalar.eq_of_val_eq q)
      exact (spec_ok _).2 ⟨h1, h2, fun _ => by rw [← eu]; omega⟩
  · have c : ¬ 0 < a.val := c
    exact (spec_ok _).2 ⟨h1, h2, fun q => by omega⟩

theorem raise_spec (pick : Slice Usize) (a : Usize) (h1 : 1 ≤ a.val) (ha : a.val ≤ pick.val.length)
    (hl : pick.val.length ≤ 64) (hb : (nats pick.val)[a.val - 1]! < 64) : picks.raise pick a ⦃ r => nats r.val =
      (nats pick.val).take (a.val - 1) ++ List.range' ((nats pick.val)[a.val - 1]! + 1) (pick.val.length - a.val + 1) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold picks.raise picks.raise_loop
  step as ⟨i, hi⟩
  refine spec_bind (slice_index pick i (by omega)) fun u hu => ?_
  have eu : u.val = (nats pick.val)[a.val - 1]! := by rw [hu, size_get, hi]
  rw [← eu] at hb ⊢
  step as ⟨w, hw⟩
  step as ⟨p, hp⟩
  have lp : p.val.length = pick.val.length := by simp [hp]
  refine index_loop _ (fun k (r : Slice Usize) => a.val ≤ k ∧ r.val.length = pick.val.length ∧
    ∀ j < k, (r.val[j]!).val = if j < a.val - 1 then (pick.val[j]!).val else u.val + 1 + (j - (a.val - 1))) _ _ _ _
    (by simp [lp, ha]) ⟨le_rfl, lp, fun j hj => ?_⟩ ?_ ?_
  · rw [hp, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split_ifs <;> first | rfl | omega
  · rintro b it it' r hb' e ⟨g0, g1, g2⟩
    have hb' : b.val < pick.val.length := by simpa [lp] using hb'
    unfold picks.raise_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨c, hc⟩
    refine spec_bind (slice_index r c (by omega)) fun v hv => ?_
    have ev := g2 c.val (by omega)
    rw [← hv, if_neg (by omega)] at ev
    step as ⟨z, hz⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, by simp [hr', g1], fun j hj => ?_⟩
    rw [hr', Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases q : j = b.val
    · rw [if_pos q, if_neg (by omega)]; omega
    · rw [if_neg q]; exact g2 j (by omega)
  · rintro it it' r e ⟨-, g1, g2⟩
    unfold picks.raise_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_get (by simp [g1]; omega) fun j hj => ?_⟩
    rw [nats_length, g1] at hj
    rw [size_get, g2 j (by simpa [lp] using hj), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append,
      List.length_take, nats_length, min_eq_left (by omega)]
    split_ifs with c
    · rw [List.getElem?_take, if_pos c, ← List.getElem!_eq_getElem?_getD, size_get]
    · rw [List.getElem?_range' (by omega)]; simp

theorem start_spec (count : Usize) (pick : alloc.vec.Vec Usize) (h : pick.val.length = count.val) :
    picks.first_loop ⟨0#usize, count⟩ pick ⦃ r => nats r.val = List.range' 0 count.val ⦄ := by
  unfold picks.first_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length = count.val ∧ ∀ j < k, (r.val[j]!).val = j) _ _ _ _
    (by simp) ⟨h, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    unfold picks.first_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, g1], fun j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases q : j = i.val
    · rw [if_pos q, q]
    · rw [if_neg q]; exact g2 j (by omega)
  · rintro it it' r e ⟨g1, g2⟩
    unfold picks.first_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_get (by simp [g1]) fun j hj => ?_⟩
    rw [nats_length, g1] at hj
    rw [size_get, g2 j hj, List.getElem!_eq_getElem?_getD, List.getElem?_range' hj]; simp


/-- The rising lists of k places below n, in order. -/
abbrev lists (n k : ℕ) : List (List ℕ) := subsets k (List.range' 0 n)
omit [rime_earned.Ext] in
theorem lists_length (n k : ℕ) : (lists n k).length = n.choose k := by rw [subsets_length, List.length_range']
omit [rime_earned.Ext] in
theorem mem_lists {n k : ℕ} {x : List ℕ} (hx : x ∈ lists n k) : x.length = k ∧ x.Pairwise (· < ·) ∧ ∀ j ∈ x, j < n := by
  obtain ⟨s, e⟩ := (mem_subsets _ _ x).1 hx
  exact ⟨e, (List.pairwise_lt_range' ..).sublist s, fun j hj => by have := List.mem_range'_1.1 (s.subset hj); omega⟩
omit [rime_earned.Ext] in
theorem lists_zero {n k : ℕ} (hk : k ≤ n) : (lists n k)[0]? = some (List.range' 0 k) := by
  rw [← List.head?_eq_getElem?]; exact (linked n n 0 k (by omega) hk).2
theorem first_spec (k : Usize) : picks.first k ⦃ r => nats r.val = List.range' 0 k.val ⦄ := by
  unfold picks.first
  exact spec_bind (alloc.vec.from_elem_spec _ _ k rfl) fun p hp => start_spec k p hp.2
/-- From list number i, next gives list number i + 1, or says that there is none. -/
theorem next_spec (n : Usize) (hn : n.val ≤ 64) {k i : ℕ} (pick : Slice Usize) (h : (lists n.val k)[i]? = some (nats pick.val)) :
    picks.next pick n ⦃ more r => (lists n.val k)[i + 1]? = if more then some (nats r.val) else none ⦄ := by
  obtain ⟨m1, -, m3⟩ := mem_lists (List.mem_of_getElem? h)
  have hk : k ≤ n.val := by
    by_contra c
    have := lists_length n.val k
    rw [Nat.choose_eq_zero_of_lt (by omega), List.length_eq_zero_iff] at this
    rw [this] at h; cases h
  rw [nats_length] at m1
  unfold picks.next
  refine spec_bind (rising_spec _ n (by omega)) fun a ⟨a1, a2, a3⟩ => ?_
  have nx := (linked_get n.val _ _ _ (linked n.val n.val 0 k (by omega) hk).1 h).symm.trans
    (after_eq n.val (nats pick.val) a.val (by rw [nats_length]; omega) (by rwa [nats_length]) (by rwa [nats_length])
      (by rwa [nats_length]))
  by_cases d : a.val = 0
  · have e : (a != 0#usize) = false := by simpa [UScalar.eq_equiv] using d
    rw [if_pos d] at nx
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok]
    exact (spec_ok _).2 nx
  · have e : (a != 0#usize) = true := by simpa [UScalar.eq_equiv] using d
    have lt64 : (nats pick.val)[a.val - 1]! < 64 := by
      have q : a.val - 1 < (nats pick.val).length := by rw [nats_length]; omega
      rw [getElem!_pos (nats pick.val) _ q]; exact (m3 _ (List.getElem_mem q)).trans_le hn
    simp only [e, if_true]
    refine spec_bind (raise_spec pick a (by omega) a1 (by omega) lt64) fun r hr => (spec_ok _).2 ?_
    rw [if_neg d, nats_length] at nx
    exact nx.trans (congrArg some hr.symm)
end Refine.RimeEarned.Picks
