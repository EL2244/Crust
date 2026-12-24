import Gyre.Party.Proof.NamingWalk
/-! # Naming: what the sorting notes on one party -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {O : Oracles} {i : ℕ}
/-- The notes on party `i`: named, away, behind, the two counts, lacking, and its answers. -/
structure Notes where (lied away behind : Bool) (seen sent : ℕ) (lacks : Prop) (said : List Bytes)
def notes (s : Answers × Lead) (i : ℕ) : Notes :=
  ⟨s.2.book.lied.getD (i - 1) false, s.2.away.getD (s.2.place i) false, s.2.behind.getD (s.2.place i) false, s.2.seen.getD (s.2.place i) 0,
    s.2.sent.getD (s.2.place i) 0, i ∈ s.2.lacking, (s.1.filter (·.1 = i)).map (·.2)⟩
theorem getD_set_ne {α : Type} (l : List α) {i j : ℕ} (h : i ≠ j) (a b : α) : (l.set i a).getD j b = l.getD j b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]
theorem getD_set_self {α : Type} (l : List α) {i : ℕ} (h : i < l.length) (a b : α) : (l.set i a).getD i b = a := by
  simp [List.getD_eq_getElem?_getD, h]
theorem notes_other (c : Lead) (x : ℕ × Option Bytes) (h0 : x.1 ≠ i) (h1 : x.1 - 1 ≠ i - 1) (h2 : c.place x.1 ≠ c.place i) :
    notes (sortStep O (a, c) x) i = notes (a, c) i := by
  have nm (c : Lead) : notes (a, c.name [x.1]) i = notes (a, c) i := by
    simp only [notes, Lead.name, Lead.place, List.foldl_cons, List.foldl_nil, getD_set_ne _ h1]
  have bk (c : Lead) (b) (h2 : c.place x.1 ≠ c.place i) : notes (a, c.back x.1 b) i = notes (a, c) i ∧ (c.back x.1 b).batch = c.batch := by
    unfold Lead.back
    split_ifs
    · exact ⟨nm c, rfl⟩
    · unfold Lead.place at h2; exact ⟨by simp only [notes, Lead.place, getD_set_ne _ h2], rfl⟩
    · exact ⟨rfl, rfl⟩
  unfold sortStep
  dsimp only
  generalize hc' : (if c.away.getD (c.place x.1) false = true then c else { c with sent := c.sent.set (c.place x.1) (c.log.length - 1 + 1) }) = c'
  have n : notes (a, c') i = notes (a, c) i ∧ c'.batch = c.batch := by
    subst hc'; split
    · exact ⟨rfl, rfl⟩
    · unfold Lead.place at h2; exact ⟨by simp only [notes, Lead.place, getD_set_ne _ h2], rfl⟩
  obtain ⟨b1, b2⟩ := bk c' (x.2.getD []) (by unfold Lead.place at *; rwa [n.2])
  have h3 : c.place x.1 ≠ c'.batch.listed.idxOf i := by rwa [n.2]
  have h4 : c.place x.1 ≠ (c'.back x.1 (x.2.getD [])).batch.listed.idxOf i := by rwa [b2]
  rw [← n.1]
  unfold Lead.place at h3 h4
  split_ifs
  · simp only [notes, Lead.hush, Lead.place, getD_set_ne _ h3]
  · simp only [notes, Lead.leave, Lead.place, getD_set_ne _ h3]
  · exact b1
  · rw [← b1]; simp [notes, Lead.place, h0.symm]
  · rw [← b1]; simp only [notes, Lead.place, getD_set_ne _ h4]
  · rw [nm, b1]
  all_goals simp only [notes, Lead.place, getD_set_ne _ h3]; simp [h0]
theorem sorted_not_ended (c : Lead) (r) : ∀ y ∈ (c.sort O r).1, ¬ c.Ended y.2 := by
  refine (List.foldlRecOn (motive := fun s : Answers × Lead => Noted c s.2 ∧ ∀ y ∈ s.1, ¬ c.Ended y.2) r (sortStep O)
    (b := ([], { c with lacking := [] })) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩ fun ⟨a, y⟩ ⟨n, h⟩ x _ => ⟨n.trans (sortStep_facts a y x).1, ?_⟩).2
  have e : y.task = c.task := by rw [show y = _ from n.rest]
  unfold sortStep
  dsimp only
  generalize hc' : (if y.away.getD (y.place x.1) false = true then y else { y with sent := y.sent.set (y.place x.1) (y.log.length - 1 + 1) }) = c'
  have e' : c'.task = c.task := by subst hc'; split <;> exact e
  split_ifs with _ q
  all_goals first | exact h | exact fun z hz => (List.mem_append.1 hz).elim (h z) fun m => List.mem_singleton.1 m ▸ fun p => q ⟨p.1, e' ▸ p.2⟩
/-- The notes on a party come from its own reply. -/
theorem notes_sort (h : Firm O c) {r : List (ℕ × Option Bytes)} (hr : Among (r.map (·.1)) c.batch.listed) (hi : 1 ≤ i) :
    (i ∉ r.map (·.1) → notes (c.sort O r) i = notes ([], { c with lacking := [] }) i) ∧ ∀ o, (i, o) ∈ r → ∃ r₁ : List _, r₁.Sublist r ∧
      notes (c.sort O r₁) i = notes ([], { c with lacking := [] }) i ∧ notes (c.sort O r) i = notes (sortStep O (c.sort O r₁) (i, o)) i := by
  have rest : ∀ (r : List (ℕ × Option Bytes)) (s : Answers × Lead), Noted c s.2 → (∀ j ∈ r.map (·.1), j ∈ c.batch.listed ∧ j ≠ i) →
      Noted c (r.foldl (sortStep O) s).2 ∧ notes (r.foldl (sortStep O) s) i = notes s i := by
    intro r
    induction r with
    | nil => exact fun _ n _ => ⟨n, rfl⟩
    | cons x r ih =>
      rintro ⟨a, y⟩ n hr
      obtain ⟨m, ne⟩ := hr _ (List.mem_cons_self ..)
      have eb : y.batch = c.batch := by rw [show y = _ from n.rest]
      obtain ⟨i1, i2⟩ := ih _ (n.trans (sortStep_facts a y x).1) fun j hj => hr j (List.mem_cons_of_mem _ hj)
      exact ⟨i1, i2.trans (notes_other y x ne (by have := h.entry m; dsimp only at *; omega) (by
        unfold Lead.place; rw [eb]; exact fun e => ne ((List.idxOf_inj m).1 e)))⟩
  have n0 : Noted c { c with lacking := [] } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [sort_eq]
  refine ⟨fun ni => (rest r _ n0 fun j hj => ⟨hr.2 j hj, fun e => ni (e ▸ hj)⟩).2, fun o ho => ?_⟩
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem ho
  have nd := hr.nodup
  rw [List.map_append, List.map_cons, List.nodup_append] at nd
  obtain ⟨a1, a2⟩ := rest r1 ([], _) n0 fun j hj => ⟨hr.2 j (by simp_all), nd.2.2 j hj _ (List.mem_cons_self ..)⟩
  refine ⟨r1, List.sublist_append_left .., a2, ?_⟩
  rw [List.foldl_append, List.foldl_cons, sort_eq]
  generalize List.foldl (sortStep O) _ r1 = s at a1
  exact (rest r2 _ (a1.trans (sortStep_facts s.1 s.2 _).1) fun j hj => ⟨hr.2 j (by simp_all), fun e => (List.nodup_cons.1 nd.2.1).1 (e ▸ hj)⟩).2
section Step
variable (h : Firm O c) (hi : i ∈ c.batch.listed) {o : Option Bytes} {N : Notes} (hN : notes (a, c) i = N)
include h hi hN
theorem notes_silent (hb : o.getD [] = []) : notes (sortStep O (a, c) (i, o)) i =
    { N with away := true, sent := if N.away then N.sent else c.log.length } := by
  have := h.place hi; have := h.some_log
  subst hN
  unfold sortStep
  have a1 := getD_set_self c.away (i := c.place i) (by rwa [h.away]) true false
  have a2 := getD_set_self c.sent (i := c.place i) (by rwa [h.sent]) c.log.length 0
  by_cases aw : c.away.getD (c.place i) false = true <;> simp only [hb, if_true, notes, aw, if_false, Nat.sub_add_cancel this, Bool.false_eq_true] <;>
    simp only [Lead.hush, Lead.place] at * <;> simp only [a1, a2]
theorem notes_ended (hb : c.Ended (o.getD [])) : notes (sortStep O (a, c) (i, o)) i =
    { N with behind := true, sent := if N.away then N.sent else c.log.length } := by
  have := h.place hi; have := h.some_log
  subst hN
  unfold sortStep
  have a1 := getD_set_self c.behind (i := c.place i) (by rwa [h.behind]) true false
  have a2 := getD_set_self c.sent (i := c.place i) (by rwa [h.sent]) c.log.length 0
  have ne : o.getD [] ≠ [] := by rw [hb.1]; nofun
  unfold Lead.Ended at hb ⊢
  by_cases aw : c.away.getD (c.place i) false = true <;> simp only [ne, if_true, notes, aw, if_false, Nat.sub_add_cancel this, Bool.false_eq_true] <;>
    rw [if_pos hb] <;> simp only [Lead.leave, Lead.place] at * <;> simp only [a1, a2, aw]
theorem notes_count {n : ℕ} (hb : o.getD [] = 9 :: word n) (aw : N.away = true) (h1 : N.seen ≤ n) (h2 : n ≤ N.sent) (h3 : n < 2 ^ 32) :
    notes (sortStep O (a, c) (i, o)) i = { N with away := false, seen := n } := by
  have := h.place hi
  subst hN
  unfold sortStep Lead.back
  simp only [notes] at aw h1 h2
  simp only [hb, aw, if_true, reduceCtorEq, if_false, List.tail_cons, number_word h3, Lead.Ended, List.cons.injEq, show ¬ (9 : Fin 256) = 7 by decide,
    false_and]
  rw [if_pos (by simp [length_word]), if_neg (by omega)]
  simp only [notes, Lead.place] at *
  rw [getD_set_self _ (by rwa [h.away]), getD_set_self _ (by rwa [h.seen])]
theorem notes_lack {n : ℕ} (hb : o.getD [] = 13 :: word n) (aw : N.away = false) (h1 : N.seen ≤ n) (h2 : n < c.log.length) (h3 : n < 2 ^ 32)
    (h4 : (msg c n i).head? ∈ [some 5, some 6, some 9, some 7, some 10]) : notes (sortStep O (a, c) (i, o)) i =
      if n = c.log.length - 1 then { N with seen := n, sent := c.log.length, lacks := True }
      else { N with seen := n, sent := c.log.length, behind := true } := by
  have := h.place hi
  subst hN
  simp only [notes] at aw h1
  have s1 : (c.sent.set (c.place i) (c.log.length - 1 + 1)).getD (c.place i) 0 = c.log.length := by
    rw [getD_set_self _ (by rwa [h.sent])]; omega
  have s2 : (c.seen.set (c.place i) n).getD (c.place i) 0 = n := getD_set_self _ (by rwa [h.seen]) ..
  have fm : (13 :: word n : Bytes).length = 5 := by simp [length_word]
  have bk : Lead.back { c with sent := c.sent.set (c.place i) (c.log.length - 1 + 1) } i (13 :: word n) = { c with
      sent := c.sent.set (c.place i) (c.log.length - 1 + 1), seen := c.seen.set (c.place i) n, away := c.away.set (c.place i) false } := by
    unfold Lead.back
    rw [if_pos ⟨fm, .inr rfl⟩, List.tail_cons, number_word h3]
    exact if_neg (show ¬ (n < c.seen.getD (c.place i) 0 ∨ (c.sent.set _ _).getD (c.place i) 0 < n) by rw [s1]; omega)
  unfold sortStep
  simp only [hb, aw, reduceCtorEq, if_false, fm, List.head?_cons, and_self, if_true, Bool.false_eq_true, bk, s2, Lead.Ended, List.cons.injEq,
    show ¬ (13 : Fin 256) = 7 by decide, false_and]
  simp only [Lead.place] at *
  rw [if_neg (not_not.2 ⟨_, List.getElem?_eq_getElem h2, by
    have := (h.log _ (List.getElem_mem h2)).1
    simp only [msg, List.getElem?_eq_getElem h2, Option.elim_some] at h4
    rwa [List.head?_append_of_ne_nil _ this] at h4⟩)]
  split <;> simp only [notes, Lead.place, s1, s2, getD_set_self _ (show _ < c.away.length by rwa [h.away]), aw]
  · simp
  · rw [getD_set_self _ (by rwa [h.behind])]
theorem notes_answer (hb : o.getD [] ≠ []) (h13 : (o.getD []).head? ≠ some 13) (h7 : ¬ c.Ended (o.getD [])) (aw : N.away = false) :
    notes (sortStep O (a, c) (i, o)) i =
    { N with seen := c.log.length, sent := c.log.length, said := N.said ++ [o.getD []] } := by
  have := h.place hi; have := h.some_log
  subst hN
  unfold sortStep
  simp only [notes] at aw
  unfold Lead.Ended at h7 ⊢
  simp only [hb, aw, if_false, h13, h7, and_false, Bool.false_eq_true]
  simp only [notes, Lead.place] at *
  rw [getD_set_self _ (by rwa [h.seen]), getD_set_self _ (by rwa [h.sent]), Nat.sub_add_cancel this]
  simp
end Step
end Gyre.Party.Naming
