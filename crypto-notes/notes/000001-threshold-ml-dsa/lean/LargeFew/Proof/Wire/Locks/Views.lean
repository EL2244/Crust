import LargeFew.Proof.Wire.Locks.Tools

/-! # Views and their prefixes -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Finset Function Classical
variable {p : Profile} {R : Rings p} {v u : View p} {t n i : ℕ}

theorem upTo_all (h : v.steps.length ≤ t) : upTo v t = v := by simp only [upTo, List.take_of_length_le h]
theorem before_eq (v : View p) : before v = upTo v (v.steps.length - 1) := by simp only [before, upTo, List.dropLast_eq_take]
theorem upTo_upTo (v : View p) (t t' : ℕ) : upTo (upTo v t) t' = upTo v (min t' t) := by simp only [upTo, List.take_take]
theorem len_upTo (h : t ≤ v.steps.length) : (upTo v t).steps.length = t := by simp [upTo, h]
theorem before_upTo (h : t ≤ v.steps.length) : before (upTo v t) = upTo v (t - 1) := by
  rw [before_eq, len_upTo h, upTo_upTo, min_eq_left (Nat.sub_le ..)]
theorem answered_eq (v : View p) : v.answered = (before v).told.length := rfl
theorem flat_prefix {α β : Type} (f : α → List β) {l l' : List α} (h : l <+: l') : l.flatMap f <+: l'.flatMap f := by
  obtain ⟨r, rfl⟩ := h; rw [List.flatMap_append]; exact List.prefix_append ..
theorem told_prefix (v : View p) {t t' : ℕ} (h : t ≤ t') : (upTo v t).told <+: (upTo v t').told := flat_prefix _ (List.take_prefix_take_left h)
theorem picks_prefix (v : View p) {t t' : ℕ} (h : t ≤ t') : (upTo v t).picks <+: (upTo v t').picks := flat_prefix _ (List.take_prefix_take_left h)
theorem told_prefix' (v : View p) (t : ℕ) : (upTo v t).told <+: v.told := flat_prefix _ (List.take_prefix ..)
theorem picks_prefix' (v : View p) (t : ℕ) : (upTo v t).picks <+: v.picks := flat_prefix _ (List.take_prefix ..)
theorem answered_le (v : View p) : v.answered ≤ v.told.length := by rw [answered_eq, before_eq]; exact (told_prefix' v _).length_le
theorem answered_mono (v : View p) {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ v.steps.length) : (upTo v t).answered ≤ (upTo v t').answered := by
  rw [answered_eq, answered_eq, before_upTo h', before_upTo (h.trans h')]; exact (told_prefix v (by omega)).length_le
theorem prefix_get {α : Type} {l l' : List α} (h : l <+: l') {n : ℕ} (hn : n < l.length) : l[n]? = l'[n]? := by
  obtain ⟨r, rfl⟩ := h; rw [List.getElem?_append_left hn]
theorem upTo_succ {y} (h : v.steps[t]? = some y) : (upTo v (t + 1)).told = (upTo v t).told ++ y.numbers ∧ (upTo v (t + 1)).picks = (upTo v t).picks ++ y.picks := by
  simp only [upTo, View.told, View.picks, List.take_add_one, h, List.flatMap_append]; simp
/-- The view that sent a body is a prefix that answers it. -/
theorem home_spec (h : n < v.answered) : ∃ t, 1 ≤ t ∧ t ≤ v.steps.length ∧ home v n = upTo v t ∧ Answers (upTo v t) n := by
  have ex : ∃ t, t ≤ v.steps.length ∧ n < (upTo v t).answered := ⟨_, le_rfl, by rwa [upTo_all le_rfl]⟩
  obtain ⟨a, b⟩ := Nat.find_spec ex
  have low (t) (ht : t < Nat.find ex) : (upTo v t).answered ≤ n := not_lt.1 fun c => Nat.find_min ex ht ⟨ht.le.trans a, c⟩
  have pos : 1 ≤ Nat.find ex := Nat.pos_of_ne_zero fun z => by rw [z] at b; exact Nat.not_lt_zero _ b
  have e : {t ∈ range (v.steps.length + 1) | (upTo v t).answered ≤ n} = range (Nat.find ex) := by
    ext t
    simp only [mem_filter, mem_range]
    exact ⟨fun c => not_le.1 fun d => (b.trans_le (answered_mono v d (by omega))).not_ge c.2, fun c => ⟨by omega, low t c⟩⟩
  refine ⟨_, pos, a, by rw [home, e, card_range], ?_, b⟩
  rw [before_upTo a]; exact low _ (by omega)
theorem home_self (h : Answers v n) : home v n = v := by
  obtain ⟨t, a, b, e, c⟩ := home_spec h.2
  rw [e]
  refine upTo_all (not_lt.1 fun d => ?_)
  have := answered_mono v (show t ≤ v.steps.length - 1 by omega) (Nat.sub_le ..)
  rw [← before_eq] at this
  exact (c.2.trans_le this).not_ge h.1

end LargeFew.Wire.Locks
namespace LargeFew.Wire.Sound
open Common Finset Function Classical Locks
variable {p : Profile} {R : Rings p} {v u : View p} {t n i : ℕ}
variable (s : Sound R v)
include s
theorem told_succ (h : t < v.steps.length) : (upTo v (t + 1)).told.length = (upTo v t).picks.length := by
  have e := List.getElem?_eq_getElem h
  rw [(upTo_succ e).1, List.length_append]; exact (s.told t _ e).2.2
theorem told_le (t : ℕ) : (upTo v t).told.length ≤ (upTo v t).picks.length := by
  wlog h : t ≤ v.steps.length generalizing t
  · rw [upTo_all (le_of_not_ge h), ← upTo_all (v := v) le_rfl]; exact this _ le_rfl
  rcases t with _ | t
  · exact Nat.zero_le _
  · rw [s.told_succ h]; exact (picks_prefix v t.le_succ).length_le
theorem told_le' : v.told.length ≤ v.picks.length := by have := s.told_le v.steps.length; rwa [upTo_all le_rfl] at this
theorem small : v.picks.length ≤ 16 := s.short.1.trans (s.short.2.trans (by unfold Profile.longest; split_ifs <;> omega))
theorem lt16 (h : Answers v i) : i < 16 := h.2.trans_le ((answered_le v).trans (s.told_le'.trans s.small))
/-- What a view answers was masked two requests before. -/
theorem masks_of (h : Answers v i) : 3 ≤ v.steps.length ∧ Masks (upTo v (v.steps.length - 2)) i ∧ Opens (before v) i := by
  have a : (before v).answered = (upTo v (v.steps.length - 2)).told.length := by rw [answered_eq, before_eq v, before_upTo (Nat.sub_le ..)]; rfl
  have two : 2 ≤ v.steps.length := by
    by_contra c
    have := h.2
    rw [answered_eq, before_eq, show v.steps.length - 1 = 0 by omega] at this
    exact Nat.not_lt_zero _ this
  have b : v.answered = (upTo v (v.steps.length - 2)).picks.length := by
    rw [answered_eq, before_eq, ← s.told_succ (by omega)]; congr 3; omega
  refine ⟨?_, ⟨a ▸ h.1, b ▸ h.2⟩, h.1, h.2⟩
  by_contra c
  have := h.2
  rw [b, show v.steps.length - 2 = 0 by omega] at this
  exact Nat.not_lt_zero _ this
/-- The told number of an answered position is the number of the told W*. -/
theorem told_eq {i : Fin 16} (h : Answers v i) : v.told[i.val]? = some (R.wide.number ((said R (before v)).1 i)) := by
  obtain ⟨three, m, -⟩ := s.masks_of h
  have lt : v.steps.length - 2 < v.steps.length := by omega
  have e := List.getElem?_eq_getElem lt
  have last : (before v).steps.getLast? = some v.steps[v.steps.length - 2] := by
    rw [List.getLast?_eq_getElem?, before, List.length_dropLast, List.getElem?_dropLast, if_pos (by omega), ← e]; rfl
  have b : before v = upTo v (v.steps.length - 2 + 1) := by rw [before_eq]; congr 1; omega
  rw [← prefix_get (told_prefix' v (v.steps.length - 2 + 1)) (by rw [← b]; exact h.2), (upTo_succ e).1, List.getElem?_append_right m.1, (s.told _ _ e).1, numbers,
    List.getElem?_map, List.getElem?_range' (by have := m.1; have := m.2; omega), said, last]
  simp only [Option.map_some, Option.getD_some, one_mul, Nat.add_sub_cancel' m.1, Fin.ofNat_val_eq_self]
theorem chal_upTo (h : n < (upTo v t).answered) : chal (upTo v t) n = chal v n ∧ (upTo v t).told[n]? = v.told[n]? := by
  have := h.trans_le (answered_le _)
  exact ⟨by rw [chal, chal, prefix_get (picks_prefix' v t) (this.trans_le (s.told_le t))], prefix_get (told_prefix' v t) this⟩
theorem at_mem (h : i < v.picks.length) : v.list.at i ∈ v.list.positions := by
  have := h.trans_le s.short.1
  rw [Listing.at, List.getD_eq_getElem _ _ this]; exact List.getElem_mem this
/-- Positions of one list hold distinct kits and attempts. -/
theorem at_inj {i i' : ℕ} (h : i < v.picks.length) (h' : i' < v.picks.length)
    (e : (v.list.at i).kit = (v.list.at i').kit ∨ (v.list.at i).attempt = (v.list.at i').attempt) : i = i' := by
  have a := h.trans_le s.short.1; have b := h'.trans_le s.short.1
  have nd := s.items.1
  rw [Listing.items, List.nodup_flatMap] at nd
  rw [Listing.at, Listing.at, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at e
  have dis {i i' : ℕ} (a : i < _) (b : i' < _) (lt : i < i') := List.pairwise_iff_getElem.1 nd.2 i i' a b lt
  rcases lt_trichotomy i i' with c | c | c
  · have := dis a b c
    rcases e with e | e <;> simp [Function.onFun, e] at this
  · exact c
  · have := dis b a c
    rcases e with e | e <;> simp [Function.onFun, e] at this
end LargeFew.Wire.Sound
