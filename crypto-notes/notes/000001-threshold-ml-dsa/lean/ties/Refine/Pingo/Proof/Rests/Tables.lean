import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! # Tables on sets of at most m parties, and sums over subsets -/
namespace Refine.Pingo.Rs
open Finset
variable {α : Type} [DecidableEq α] {V : Type} [CommRing V]

/-- The sets of at most m among the listed parties: first those without the first party, then those with it. -/
def tab : List α → ℕ → List (Finset α)
  | [], _ => [∅]
  | _ :: _, 0 => [∅]
  | p :: l, m + 1 => tab l (m + 1) ++ (tab l m).map (insert p)
def lines (r m : ℕ) : ℕ := ∑ j ∈ range (m + 1), r.choose j
theorem tab_zero (l : List α) : tab l 0 = [∅] := by cases l <;> rfl
theorem lines_succ (r m : ℕ) : lines (r + 1) (m + 1) = lines r (m + 1) + lines r m := by
  simp only [lines]
  rw [sum_range_succ' _ (m + 1), sum_range_succ' (r.choose ·) (m + 1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]; omega
theorem lines_le (r m : ℕ) : lines r m ≤ 2 ^ r := by
  induction r generalizing m with
  | zero => simp [lines, sum_range_succ']
  | succ r ih => cases m with
    | zero => simp [lines, Nat.one_le_two_pow]
    | succ m => rw [lines_succ, pow_succ]; have := ih m; have := ih (m + 1); omega
theorem tab_length (l : List α) (m : ℕ) : (tab l m).length = lines l.length m := by
  induction l generalizing m with
  | nil => simp [tab, lines, sum_range_succ']
  | cons p l ih => cases m with
    | zero => simp [tab, lines]
    | succ m => simp [tab, ih, lines_succ]
theorem mem_tab {l : List α} (hl : l.Nodup) {m : ℕ} {S : Finset α} : S ∈ tab l m ↔ S ⊆ l.toFinset ∧ #S ≤ m := by
  induction l generalizing m S with
  | nil => simp only [tab, List.mem_singleton, List.toFinset_nil, subset_empty]; exact ⟨fun h => by simp [h], fun h => h.1⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    cases m with
    | zero => simp only [tab, List.mem_singleton, Nat.le_zero, card_eq_zero]; exact ⟨fun h => by simp [h], fun h => h.2⟩
    | succ m =>
      simp only [tab, List.mem_append, List.mem_map, ih hl, List.toFinset_cons]
      constructor
      · rintro (⟨a, b⟩ | ⟨T, ⟨a, b⟩, rfl⟩)
        · exact ⟨a.trans (subset_insert _ _), b⟩
        · exact ⟨insert_subset_insert _ a, (card_insert_le _ _).trans (by omega)⟩
      · rintro ⟨a, b⟩
        by_cases h : p ∈ S
        · exact .inr ⟨S.erase p, ⟨subset_insert_iff.1 a, by rw [card_erase_of_mem h]; omega⟩, insert_erase h⟩
        · exact .inl ⟨(subset_insert_iff_of_notMem h).1 a, b⟩
theorem not_mem_of_tab {p : α} {l : List α} (hl : (p :: l).Nodup) {m S} (h : S ∈ tab l m) : p ∉ S := fun x =>
  (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 (((mem_tab (List.nodup_cons.1 hl).2).1 h).1 x))
theorem tab_nodup {l : List α} (hl : l.Nodup) (m : ℕ) : (tab l m).Nodup := by
  induction l generalizing m with
  | nil => simp [tab]
  | cons p l ih => cases m with
    | zero => simp [tab]
    | succ m =>
      have h2 := (List.nodup_cons.1 hl).2
      refine List.Nodup.append (ih h2 _) ((ih h2 _).map_on fun a ha b hb e => ?_) fun S h1 h3 => ?_
      · rw [← erase_insert (not_mem_of_tab hl ha), e, erase_insert (not_mem_of_tab hl hb)]
      · obtain ⟨T, -, rfl⟩ := List.mem_map.1 h3
        exact not_mem_of_tab hl h1 (mem_insert_self _ _)
theorem tab_big (l : List α) (m : ℕ) (h : l.length ≤ m) : tab l (m + 1) = tab l m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih => cases m with
    | zero => simp at h
    | succ m => simp only [tab]; rw [ih (m + 1) (by simp at h; omega), ih m (by simpa using h)]
theorem tab_head (l : List α) (m : ℕ) : ∃ t, tab l m = ∅ :: t := by
  induction l generalizing m with
  | nil => exact ⟨_, rfl⟩
  | cons p l ih => cases m with
    | zero => exact ⟨_, rfl⟩
    | succ m => obtain ⟨t, e⟩ := ih (m + 1); exact ⟨_, by rw [tab, e]; rfl⟩

/-- The line of a set. -/
def pos : List α → ℕ → Finset α → ℕ
  | [], _, _ => 0
  | p :: l, m, S => if p ∈ S then lines l.length m + pos l (m - 1) S else pos l m S
theorem tab_pos {l : List α} (hl : l.Nodup) (m : ℕ) (S : Finset α) (h : #(S ∩ l.toFinset) ≤ m) :
    (tab l m)[pos l m S]? = some (S ∩ l.toFinset) := by
  induction l generalizing m with
  | nil => simp [tab, pos]
  | cons p l ih =>
    obtain ⟨hp, h2⟩ := List.nodup_cons.1 hl
    have hp' : p ∉ S ∩ l.toFinset := by simp [hp]
    rw [List.toFinset_cons] at h ⊢
    by_cases c : p ∈ S
    · rw [inter_insert_of_mem c] at h ⊢
      rw [card_insert_of_notMem hp'] at h
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pos, if_pos c, tab, List.getElem?_append_right (by rw [tab_length]; omega), tab_length, Nat.add_sub_cancel_left,
        List.getElem?_map, Nat.add_sub_cancel, ih h2 m (by omega)]; rfl
    · rw [inter_insert_of_notMem c] at h ⊢
      rw [pos, if_neg c]
      cases m with
      | zero => have := ih h2 0 h; rwa [tab_zero] at this
      | succ m =>
        have := ih h2 _ h
        rw [tab, List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this]
theorem set_map {β : Type} {L : List (Finset α)} (hL : L.Nodup) {k T} (h : L[k]? = some T) (f : Finset α → β) (v : β) :
    (L.map f).set k v = L.map (Function.update f T v) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map] at h2
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  split_ifs with e
  · subst e; simp
  · rw [Function.update_of_ne fun x => e ((List.Nodup.getElem_inj_iff hL).1 x).symm]

/-- The sum over the sets of at most m in P that hold T. -/
def up (P : Finset α) (m : ℕ) (f : Finset α → V) (T : Finset α) : V := ∑ U ∈ P.powerset, if #U ≤ m ∧ T ⊆ U then f U else 0
/-- What spread gives: each set gathers the terms of its subsets. -/
def spread (t : ℕ → V) (P : Finset α) (m : ℕ) (f X : Finset α → V) (S : Finset α) : V :=
  ∑ T ∈ S.powerset, (t #T * up P m f T + X T)
theorem up_without {p : α} {P : Finset α} (hp : p ∉ P) (m : ℕ) (f : Finset α → V) {T} (hT : p ∉ T) :
    up (insert p P) (m + 1) f T = up P (m + 1) (fun S => f S + if #S < m + 1 then f (insert p S) else 0) T := by
  simp only [up, sum_powerset_insert hp, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  have h : p ∉ U := fun x => hp (mem_powerset.1 hU x)
  simp only [card_insert_of_notMem h, subset_insert_iff_of_notMem hT]
  by_cases a : T ⊆ U <;> by_cases b : #U < m + 1 <;> by_cases c : #U ≤ m + 1 <;> simp [a, b, c] <;> omega
theorem up_with {p : α} {P : Finset α} (hp : p ∉ P) (m : ℕ) (f : Finset α → V) {T} (hT : p ∉ T) :
    up (insert p P) (m + 1) f (insert p T) = up P m (fun S => f (insert p S)) T := by
  simp only [up, sum_powerset_insert hp, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  have h : p ∉ U := fun x => hp (mem_powerset.1 hU x)
  have e : ¬ insert p T ⊆ U := fun x => h (x (mem_insert_self _ _))
  simp [card_insert_of_notMem h, e, insert_subset_insert_iff hT]
theorem spread_without {p : α} {P : Finset α} (hp : p ∉ P) (t : ℕ → V) (m : ℕ) (f X : Finset α → V) {S} (hS : p ∉ S) :
    spread t (insert p P) (m + 1) f X S = spread t P (m + 1) (fun S => f S + if #S < m + 1 then f (insert p S) else 0) X S :=
  sum_congr rfl fun T hT => by rw [up_without hp m f fun x => hS (mem_powerset.1 hT x)]
theorem spread_with {p : α} {P : Finset α} (hp : p ∉ P) (t : ℕ → V) (m : ℕ) (f X : Finset α → V) {S} (hS : p ∉ S) :
    spread t (insert p P) (m + 1) f X (insert p S) = spread (fun a => t (a + 1)) P m (fun S => f (insert p S)) (fun S => X (insert p S)) S +
      spread t P (m + 1) (fun S => f S + if #S < m + 1 then f (insert p S) else 0) X S := by
  rw [← spread_without hp t m f X hS, add_comm (spread _ P _ _ _ _), spread, sum_powerset_insert hS]
  refine congrArg₂ _ rfl (sum_congr rfl fun T hT => ?_)
  have h : p ∉ T := fun x => hS (mem_powerset.1 hT x)
  rw [up_with hp m f h, card_insert_of_notMem h]
theorem spread_empty (t : ℕ → V) (P : Finset α) (m : ℕ) (h : P = ∅ ∨ m = 0) (f X : Finset α → V) :
    spread t P m f X ∅ = f ∅ * t 0 + X ∅ := by
  simp only [spread, powerset_empty, sum_singleton, card_empty, up]
  rw [sum_eq_single ∅ (fun U hU hn => if_neg fun c => hn ?_) (by simp), mul_comm]
  · simp
  · rcases h with rfl | rfl
    · simpa using hU
    · simpa using c.1

/-- The terms of w: the sum of C(j, a) t_a over a. -/
def Terms (t w : ℕ → V) (n : ℕ) : Prop := ∀ j < n, ∑ a ∈ range (j + 1), (j.choose a : V) * t a = w j
omit [DecidableEq α] in
theorem sum_terms {t w : ℕ → V} {n : ℕ} (h : Terms t w n) (J : Finset α) (hJ : #J < n) : ∑ T ∈ J.powerset, t #T = w #J := by
  rw [← h _ hJ, sum_powerset_apply_card]; simp
theorem filter_powerset (I U : Finset α) : I.powerset.filter (· ⊆ U) = (I ∩ U).powerset := by
  ext T; simp [subset_inter_iff]
/-- The value at an idle set, from pieces at sets U and noises at groups G. -/
theorem spread_sum {ι κ : Type} (s : Finset ι) (s' : Finset κ) (U : ι → Finset α) (G : κ → Finset α) (x : ι → V) (y : κ → V)
    {t w c w' : ℕ → V} {m e : ℕ} (ht : Terms t w (m + 1)) (hc : Terms c w' (e + 1)) (P I : Finset α) (hI : #I ≤ m)
    (hU : ∀ a ∈ s, U a ⊆ P ∧ #(U a) ≤ m) (hG : ∀ b ∈ s', #(G b) ≤ e) :
    spread t P m (fun S => ∑ a ∈ s, if U a = S then x a else 0) (fun T => ∑ b ∈ s', if T ⊆ G b then c #T * y b else 0) I =
      ∑ a ∈ s, w #(I ∩ U a) * x a + ∑ b ∈ s', w' #(I ∩ G b) * y b := by
  simp only [spread, sum_add_distrib]
  congr 1
  · have u (T : Finset α) : up P m (fun S => ∑ a ∈ s, if U a = S then x a else 0) T = ∑ a ∈ s, if T ⊆ U a then x a else 0 := by
      have : ∀ S, (if #S ≤ m ∧ T ⊆ S then ∑ a ∈ s, if U a = S then x a else 0 else 0) =
          ∑ a ∈ s, if U a = S then (if #S ≤ m ∧ T ⊆ S then x a else 0) else 0 := fun S => by split_ifs <;> simp
      simp only [up, this]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      simp [(hU a ha).1, (hU a ha).2]
    simp only [u, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_terms ht _ (by have := card_le_card (inter_subset_left (s₁ := I) (s₂ := U a)); omega), ← filter_powerset, sum_filter, sum_mul]
    exact sum_congr rfl fun T _ => by split_ifs <;> simp
  · rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_terms hc _ (by have := card_le_card (inter_subset_right (s₁ := I) (s₂ := G b)); have := hG b hb; omega), ← filter_powerset,
      sum_filter, sum_mul]
    exact sum_congr rfl fun T _ => by split_ifs <;> simp

/-- The next smaller part of a mask. -/
theorem next_part (g part sub : ℕ) (h : part &&& g = part) (hs : sub &&& g = sub) (hl : sub < part) : sub ≤ (part - 1) &&& g := by
  induction part using Nat.strong_induction_on generalizing g sub with
  | _ part ih =>
    have d (a b : ℕ) : (a &&& b) / 2 = a / 2 &&& b / 2 := Nat.and_div_two
    have r (a b : ℕ) : (a &&& b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by simp
    have h1 := d part g; have h2 := d sub g; have h3 := d (part - 1) g
    have r1 := r sub g; have r2 := r (part - 1) g
    rw [h] at h1; rw [hs] at h2 r1
    by_cases o : part % 2 = 1
    · rw [show (part - 1) / 2 = part / 2 by omega, ← h1] at h3; omega
    · have := ih (part / 2) (by omega) (g / 2) (sub / 2) h1.symm h2.symm (by omega)
      rw [show (part - 1) / 2 = part / 2 - 1 by omega] at h3
      omega
end Refine.Pingo.Rs
