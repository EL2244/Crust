import Refine.RimeWider.Proof.Base
/-! # The list of all sets of one size -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (Icc)
namespace Sets
end Sets
open Sets

theorem Sets.all_mem_sublists : ∀ (l : List ℕ) (k : ℕ) (x : List ℕ), x ∈ sublists k l ↔ x.Sublist l ∧ x.length = k
  | l, 0, x => by
    rw [sublists, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist l, h⟩, fun h => h.2⟩
  | [], k + 1, x => by
    rw [sublists, List.sublist_nil]
    exact ⟨fun h => absurd h List.not_mem_nil, fun h => by rw [h.1] at h; simp at h⟩
  | a :: l, k + 1, x => by
    rw [sublists, List.mem_append, List.mem_map, all_mem_sublists l (k + 1) x, List.sublist_cons_iff]
    constructor
    · rintro (⟨y, hy, rfl⟩ | h)
      · rw [all_mem_sublists l k y] at hy
        exact ⟨.inr ⟨y, rfl, hy.1⟩, by simp [hy.2]⟩
      · exact ⟨.inl h.1, h.2⟩
    · rintro ⟨h | ⟨y, rfl, hy⟩, e⟩
      · exact .inr ⟨h, e⟩
      · exact .inl ⟨y, (all_mem_sublists l k y).2 ⟨hy, by simpa using e⟩, rfl⟩
theorem Sets.all_sublists_length : ∀ (l : List ℕ) (k : ℕ), (sublists k l).length = l.length.choose k
  | l, 0 => by simp [sublists]
  | [], k + 1 => by simp [sublists]
  | a :: l, k + 1 => by
    rw [sublists, List.length_append, List.length_map, all_sublists_length l k, all_sublists_length l (k + 1), List.length_cons,
      Nat.choose_succ_succ]
theorem Sets.all_sublists_nodup : ∀ (l : List ℕ) (k : ℕ), l.Nodup → (sublists k l).Nodup
  | l, 0, _ => by simp [sublists]
  | [], k + 1, _ => by simp [sublists]
  | a :: l, k + 1, h => by
    rw [List.nodup_cons] at h
    rw [sublists, List.nodup_append]
    refine ⟨(all_sublists_nodup l k h.2).map fun _ _ e => (List.cons.inj e).2, all_sublists_nodup l (k + 1) h.2, fun x hx y hy e => ?_⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact h.1 (((all_mem_sublists l _ y).1 hy).1.subset (e ▸ List.mem_cons_self))
theorem Sets.all_sublists_map (f : ℕ → ℕ) : ∀ (l : List ℕ) (k : ℕ), sublists k (l.map f) = (sublists k l).map (List.map f)
  | l, 0 => by simp [sublists]
  | [], k + 1 => by simp [sublists]
  | a :: l, k + 1 => by
    rw [List.map_cons, sublists, sublists, all_sublists_map f l k, all_sublists_map f l (k + 1), List.map_append, List.map_map,
      List.map_map]
    rfl

theorem mem_allSets {N k : ℕ} {S : Parties} : S ∈ allSets N k ↔ S.card = k ∧ S ⊆ Icc 1 N := by
  have nd : (List.range' 1 N).Nodup := List.nodup_range' ..
  rw [allSets, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h, e⟩ := (all_mem_sublists _ _ _).1 hx
    refine ⟨by rw [List.toFinset_card_of_nodup (nd.sublist h), e], fun i hi => ?_⟩
    have := List.mem_range'_1.1 (h.subset (List.mem_toFinset.1 hi))
    rw [Finset.mem_Icc]; omega
  · rintro ⟨e, h⟩
    have k : ((List.range' 1 N).filter (· ∈ S)).toFinset = S := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
      exact ⟨fun x => x.2, fun x => ⟨by have := Finset.mem_Icc.1 (h x); omega, x⟩⟩
    refine ⟨_, (all_mem_sublists _ _ _).2 ⟨List.filter_sublist, ?_⟩, k⟩
    rw [← List.toFinset_card_of_nodup (nd.filter _), k, e]
theorem allSets_nodup (N k : ℕ) : (allSets N k).Nodup := by
  have up : (List.range' 1 N).Pairwise (· < ·) := List.pairwise_lt_range' ..
  refine (all_sublists_nodup _ k (List.nodup_range' ..)).map_on fun x hx y hy e => ?_
  refine (up.sublist ((all_mem_sublists _ _ _).1 hx).1).eq_of_mem_iff (up.sublist ((all_mem_sublists _ _ _).1 hy).1) fun i => ?_
  rw [← List.mem_toFinset, e, List.mem_toFinset]
theorem allSets_length (N k : ℕ) : (allSets N k).length = N.choose k := by
  rw [allSets, List.length_map, all_sublists_length, List.length_range']

/-! ## From one choice to the next -/
/-- The rising list that follows x among the lists of its length with entries below n, if there is one. -/
def Sets.all_next (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | a :: t => match all_next n t with
    | some t' => some (a :: t')
    | none => if a = n - (t.length + 1) then none else some (List.range' (a + 1) (t.length + 1))
/-- Each entry of the list is followed by the next one, and the last by e. -/
def Sets.all_Linked (n : ℕ) : List (List ℕ) → Option (List ℕ) → Prop
  | [], _ => True
  | x :: l, e => all_next n x = l.head?.or e ∧ all_Linked n l e
theorem Sets.all_linked_append (n : ℕ) (e : Option (List ℕ)) (B : List (List ℕ)) (hB : all_Linked n B e) :
    ∀ A, all_Linked n A (B.head?.or e) → all_Linked n (A ++ B) e
  | [], _ => hB
  | x :: A, h => ⟨h.1.trans (by rw [← Option.or_assoc, ← List.head?_append]; rfl), all_linked_append n e B hB A h.2⟩
theorem Sets.all_linked_cons (n a k : ℕ) : ∀ A : List (List ℕ), (∀ x ∈ A, x.length = k) → all_Linked n A none →
    all_Linked n (A.map (a :: ·)) (if a = n - (k + 1) then none else some (List.range' (a + 1) (k + 1)))
  | [], _, _ => trivial
  | x :: A, hl, h => by
    refine ⟨?_, all_linked_cons n a k A (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h.2⟩
    have e := h.1
    rw [Option.or_none] at e
    rw [all_next, e, hl x List.mem_cons_self]
    cases A <;> rfl
theorem Sets.all_linked (n : ℕ) : ∀ m lo k, lo + m = n → k ≤ m →
    all_Linked n (sublists k (List.range' lo m)) none ∧ (sublists k (List.range' lo m)).head? = some (List.range' lo k)
  | m, lo, 0, _, _ => by rw [sublists]; exact ⟨⟨rfl, trivial⟩, rfl⟩
  | 0, _, k + 1, _, h => by omega
  | m + 1, lo, k + 1, e, h => by
    obtain ⟨h1, h2⟩ := all_linked n m (lo + 1) k (by omega) (by omega)
    have c := all_linked_cons n lo k _ (fun x hx => ((all_mem_sublists _ _ x).1 hx).2) h1
    rw [List.range'_succ, sublists]
    refine ⟨?_, by rw [List.head?_append, List.head?_map, h2, List.range'_succ]; rfl⟩
    by_cases d : k + 1 ≤ m
    · obtain ⟨h3, h4⟩ := all_linked n m (lo + 1) (k + 1) (by omega) d
      refine all_linked_append n none _ h3 _ ?_
      rwa [if_neg (by omega), ← Option.or_none (o := some _), ← h4] at c
    · have z : sublists (k + 1) (List.range' (lo + 1) m) = [] := by
        rw [← List.length_eq_zero_iff, all_sublists_length, List.length_range', Nat.choose_eq_zero_of_lt (by omega)]
      rwa [z, List.append_nil, ← if_pos (c := lo = n - (k + 1)) (by omega) (t := none) (e := some (List.range' (lo + 1) (k + 1)))]
theorem Sets.all_linked_get (n : ℕ) : ∀ (L : List (List ℕ)) (i : ℕ) (x : List ℕ), all_Linked n L none → L[i]? = some x →
    all_next n x = L[i + 1]?
  | [], _, _, _, h => by simp at h
  | y :: L, 0, x, h, e => by
    obtain rfl : y = x := by simpa using e
    rw [h.1, Option.or_none, List.head?_eq_getElem?]; rfl
  | y :: L, i + 1, x, h, e => all_linked_get n L i x h.2 (by simpa using e)
/-- The places from a on stand as high as they can, and the place before them does not. -/
theorem Sets.all_next_eq (n : ℕ) : ∀ (x : List ℕ) (a : ℕ), x.length ≤ n → a ≤ x.length →
    (∀ j, a ≤ j → j < x.length → x[j]! = n - x.length + j) → (a ≠ 0 → x[a - 1]! ≠ n - x.length + a - 1) →
    all_next n x = if a = 0 then none else some (x.take (a - 1) ++ List.range' (x[a - 1]! + 1) (x.length - a + 1))
  | [], a, _, h, _, _ => by obtain rfl : a = 0 := by simpa using h
                            rfl
  | b :: t, a, hn, ha, h1, h2 => by
    rw [List.length_cons] at hn ha h1 h2
    have ih := all_next_eq n t (a - 1) (by omega) (by omega) (fun j hj hj' => by
      have := h1 (j + 1) (by omega) (by omega)
      rw [List.getElem!_cons_succ] at this; omega) (fun c => by
      have := h2 (by omega)
      rw [show a - 1 = a - 1 - 1 + 1 by omega, List.getElem!_cons_succ] at this; omega)
    rw [all_next, ih]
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
end Refine.RimeWider
