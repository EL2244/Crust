import Refine.Yedoma.Proof.Picked.Kept
/-! # The lines of digits -/
namespace Refine.Yedoma.Picked
open Classical
variable {y : Replies} {lots : List Lot} {P : ℕ → Prop} {list : List (ℕ × ℕ)} {out : List (List (List ℕ))}

/-- The line of digit s of lane c.2 of lot c.1. -/
def digitAt (out : List (List (List ℕ))) (c : ℕ × ℕ) (s : ℕ) : ℕ := ((out[c.1]!)[s]!)[c.2]!
theorem digit_step (h : Pairs P lots out) {x c : ℕ × ℕ} {s} (hc : c.1 < lots.length ∧ c.2 < lots[c.1]!.lanes) (hs : s < 2) :
    digitAt (digitStep list out x) c s = if list[x.2 / 2]! = c ∧ x.2 % 2 = s then x.1 else digitAt out c s := by
  obtain ⟨g, lane⟩ := c
  have hg : g < out.length := h.1 ▸ hc.1
  have r := h.2 g _ (List.getElem?_eq_getElem hg)
  have l2 : out[g].length = 2 := by simpa using congrArg List.length r.1
  have l3 : out[g][s].length = lots[g]!.lanes := by
    have := r.length (List.getElem?_eq_getElem (l2 ▸ hs : s < out[g].length))
    interval_cases s <;> simpa using this.symm
  simp only [digitAt, digitStep]
  rcases list[x.2 / 2]! with ⟨g', lane'⟩
  by_cases e1 : g' = g
  · subst e1
    rw [modify_at _ hg, getElem!_pos out _ hg]
    by_cases e2 : x.2 % 2 = s
    · rw [e2, modify_at _ (l2 ▸ hs), getElem!_pos out[g'] s (l2 ▸ hs)]
      by_cases e3 : lane' = lane
      · subst e3
        rw [if_pos ⟨rfl, rfl⟩, get_pos (by rw [List.length_set, l3]; exact hc.2), List.getElem_set_self]
      · simp [e3]
    · simp [e2]
  · simp [e1]
theorem digits_cell {M : List (ℕ × ℕ)} (h : Pairs (fun _ => True) lots out) {c : ℕ × ℕ} {s} (hc : c.1 < lots.length ∧ c.2 < lots[c.1]!.lanes)
    (hs : s < 2) (v : ℕ) (hv : ∀ x ∈ M, list[x.2 / 2]! = c → x.2 % 2 = s → x.1 = v) :
    digitAt (M.foldl (digitStep list) out) c s = if ∃ x ∈ M, list[x.2 / 2]! = c ∧ x.2 % 2 = s then v else digitAt out c s := by
  induction M generalizing out with
  | nil => simp
  | cons x M ih =>
    rw [List.foldl_cons, ih (digitStep_pairs h trivial) fun z m => hv z (by simp [m]), digit_step h hc hs]
    by_cases a : ∃ x ∈ M, list[x.2 / 2]! = c ∧ x.2 % 2 = s
    · rw [if_pos a, if_pos (a.imp fun z m => ⟨by simp [m.1], m.2⟩)]
    · by_cases b : list[x.2 / 2]! = c ∧ x.2 % 2 = s
      · rw [if_neg a, if_pos b, if_pos ⟨x, by simp, b⟩, hv x (by simp) b.1 b.2]
      · rw [if_neg a, if_neg b, if_neg]
        rintro ⟨z, m, d⟩
        rcases List.mem_cons.1 m with rfl | m
        exacts [b d, a ⟨z, m, d⟩]
/-- How often v stands among all lines. -/
def tally (v : ℕ) (out : List (List (List ℕ))) : ℕ := (out.map fun rows => (rows.map (·.count v)).sum).sum
theorem digits_count (v : ℕ) {M : List (ℕ × ℕ)} : tally v (M.foldl (digitStep list) out) ≤ tally v out + (M.map (·.1)).count v := by
  induction M generalizing out with
  | nil => simp
  | cons x M ih =>
    refine ih.trans ?_
    have : tally v (digitStep list out x) ≤ tally v out + if x.1 = v then 1 else 0 :=
      count_modify _ fun rows => count_modify _ fun row => by
        by_cases c : list[x.2 / 2]!.2 < row.length
        · rw [List.count_set c]; simp
        · rw [List.set_eq_of_length_le (not_lt.1 c)]; omega
    rw [List.map_cons, List.count_cons]
    simp only [beq_iff_eq]; omega

variable {p : Profile} {o : Order} {s : Slot}
theorem step_pairs (hP : ∀ k, Shown y s.digitTop k → P k) {r a b} (ha : Pairs P s.lots a) (e : pickedStep s p o y a r = some b) :
    Pairs P s.lots b := by
  obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases e2
  exact digits_pairs ha fun x m => hP _ ((kept_eq e1).2 _ (List.fst_mem_of_mem_zipIdx m))
theorem picked_fresh (h : s.Formed p) (ha : s.digits.Apart) (e : s.picked p o y = some out) : y.Fresh s.digitTop out.flatten.flatten := by
  rw [picked_eq] at e
  have lt : ∀ r ∈ List.range p.slots, r < s.digits.pools.length := fun r m => h.digits.2 ▸ List.mem_range.1 m
  refine fresh_of (fun k hk => ?_) fun k m => ?_
  · have := fold_count (tally k) (Owns s.digits k) e fun r m a b e => by
      obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      refine (digits_count k).trans (Nat.add_le_add_left ?_ _)
      rw [List.zipIdx_map_fst]
      exact kept_count h.digits.1 ha (lt r m) e1 hk
    have h2 := owners_le h.digits.1 ha (L := List.range p.slots) id (by simpa using List.nodup_range) lt k
    have h0 : tally k (s.lots.map fun x => .replicate 2 (.replicate x.lanes noLane)) = 0 := by
      simp [tally, List.count_replicate, hk.symm, Function.comp_def]
    have h3 : out.flatten.flatten.count k = tally k out := by
      rw [List.count_flatten, List.map_flatten, List.sum_flatten, List.map_map]; rfl
    exact h3 ▸ this.trans (by rw [h0, Nat.zero_add]; exact h2)
  · obtain ⟨row, m1, m2⟩ := List.mem_flatten.1 m
    obtain ⟨rows, m3, m4⟩ := List.mem_flatten.1 m1
    obtain ⟨g, eg⟩ := List.mem_iff_getElem?.1 m3
    exact ((opt_foldlM_keeps (Pairs (Shown y s.digitTop) _) e (pairs_replicate fun c => (c rfl).elim)
      fun _ _ _ _ ha e => step_pairs (fun _ => id) ha e).2 g rows eg).2 row m4 k m2
theorem picked_at (h : s.Formed p) (e : s.picked p o y = some out) {r} (hr : r < p.slots) {i c} (hi : (needs p o s.lots r)[i]? = some c)
    {d} (hd : d < 2) : digitAt out c d = (y.good s.digits s.digitTop r).getD (2 * i + d) noLane := by
  rw [picked_eq] at e
  have pos : ∀ x ∈ s.lots, 0 < x.count := fun x m => (h.lots.2 x m).1
  obtain ⟨c1, c2, c3⟩ := (mem_needs (g := c.1) (lane := c.2) pos).1 (List.mem_of_getElem? hi)
  obtain ⟨a, b, e1, e2, e3⟩ := fold_split e (i := r) (by simpa using hr)
  have ra := opt_foldlM_keeps (Pairs (fun _ => True) s.lots) e1 (pairs_replicate trivial) fun _ _ _ _ ha e => step_pairs (fun _ _ => trivial) ha e
  have rb := step_pairs (fun _ _ => trivial) ra e2
  have len : ∀ {j n list}, j < p.slots → y.kept s.digits s.digitTop j n = some list → list.length = n := fun hj e =>
    (kept_shape h.digits.1 (h.digits.2 ▸ hj) e).1
  have last : digitAt out c d = digitAt b c d :=
    (opt_foldlM_keeps (fun z => Pairs (fun _ => True) s.lots z ∧ digitAt z c d = digitAt b c d) e3 ⟨rb, rfl⟩
      fun j m u v hu e => ⟨step_pairs (fun _ _ => trivial) hu.1 e, by
        have hj : r < j ∧ j < p.slots := by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
          simp at hk ⊢; omega
        obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
        cases e2
        have no : ∀ x ∈ list.zipIdx, (needs p o s.lots j)[x.2 / 2]! ≠ c := fun x m e => by
          have := List.snd_lt_of_mem_zipIdx m
          have lt : x.2 / 2 < (needs p o s.lots j).length := by have := len hj.2 e1; omega
          have := ((mem_needs (g := c.1) (lane := c.2) pos).1 (by rw [Prod.mk.eta, ← e, get_pos lt]; exact List.getElem_mem lt)).2.2
          omega
        rw [digits_cell hu.1 ⟨c1, c2⟩ hd 0 fun x m e => (no x m e).elim, if_neg fun ⟨x, m, e, _⟩ => no x m e]
        exact hu.2⟩).2
  obtain ⟨list, e4, e5⟩ := Option.bind_eq_some_iff.1 e2
  cases e5
  simp only [List.getElem_range] at e4 last
  obtain ⟨hi', ec⟩ := List.getElem?_eq_some_iff.1 hi
  have ll := len hr e4
  rw [last, digits_cell ra ⟨c1, c2⟩ hd list[2 * i + d]! fun x m e1 e2 => ?_, if_pos, kept_at e4 (by omega)]
  · refine ⟨(list[2 * i + d]'(by omega), 2 * i + d), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _), ?_, by omega⟩
    rw [show (2 * i + d) / 2 = i by omega, get_pos hi', ec]
  · have := List.snd_lt_of_mem_zipIdx m
    have lt : x.2 / 2 < (needs p o s.lots r).length := by omega
    rw [get_pos lt, ← ec] at e1
    have := (needs_nodup pos).getElem_inj_iff.1 e1
    have e3 := List.mem_zipIdx_iff_getElem?.1 m
    rw [show x.2 = 2 * i + d by omega] at e3
    simp [e3]

end Refine.Yedoma.Picked
