import MoulinHelped.Adaptive.Counted.Witness.Spec
/-! # Tidy moves write each reply with short parts -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Moulin.Engine (nth)
open Front
variable {G : Setup} {α β : Type}

theorem first_getD {n i : ℕ} (f : ℕ → β) (x : β) : (first n f).getD i x = if i < n then f i else x := by
  rw [first, List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl
theorem first_length (n : ℕ) (f : ℕ → β) : (first n f).length = n := by simp [first]
theorem vector_first {n : ℕ} {v : Vals} (h : Past n 0 v) : vector (first n v) = v := funext fun i => by
  rw [vector, first_getD]; split_ifs with c
  exacts [rfl, (h i (not_lt.1 c)).symm]
theorem lookup_pairs [BEq α] [LawfulBEq α] (f : α → β) (a : α) : ∀ l : List α, (l.map fun j => (j, f j)).lookup a = if a ∈ l then some (f a) else none
  | [] => by simp
  | b :: l => by
    by_cases c : a = b
    · subst c; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne c, lookup_pairs f a l]; simp [c]
/-- The values of f at the parties of S. -/
def listed (S : Finset (Party G)) (f : Party G → β) : List (Party G × β) := S.toList.map fun j => (j, f j)
theorem given_listed (S : Finset (Party G)) (f : Party G → β) (x : β) (j : Party G) : given x (listed S f) j = if j ∈ S then f j else x := by
  rw [given, listed, lookup_pairs]; split_ifs with h h' <;> simp_all
theorem listed_length (S : Finset (Party G)) (f : Party G → β) : (listed S f).length = #S := by simp [listed]
theorem mem_listed {S : Finset (Party G)} {f : Party G → β} {y} (h : y ∈ listed S f) : y.1 ∈ S ∧ y.2 = f y.1 := by
  obtain ⟨j, m, rfl⟩ := List.mem_map.1 h; exact ⟨mem_toList.1 m, rfl⟩
theorem entries {S : Finset (Party G)} (hS : #S ≤ 256) {v : Party G → Vals} (h : Among S v) :
    ∃ l, Entries l ∧ (fun j => vector (given [] l j)) = v :=
  ⟨listed S fun j => first (2 ^ 22) (v j), ⟨(listed_length ..).le.trans hS, fun y m => by rw [(mem_listed m).2, first_length]⟩, funext fun j => by
    rw [given_listed]; split_ifs with c
    exacts [vector_first (h j).1, ((h j).2 c).symm ▸ rfl]⟩
theorem mem_uses (u : Use) : u ∈ uses := by rcases u with (_ | _) | (_ | _) | _ | _ | _ <;> simp [uses]
theorem uses_length : uses.length = 38 := rfl
theorem nth_past {n : ℕ} [Zero β] (f : Fin n → β) : Past n 0 (nth f) := fun _ h => dif_neg (not_lt.2 h)
attribute [local irreducible] first uses
theorem strand (p : PairStreams) : ∃ l : Strand, l.Tidy ∧ l.read = p :=
  ⟨uses.map fun u => (u, first (2 ^ 21) (nth (p u))),
    ⟨by rw [List.length_map, uses_length], fun y m => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 m; exact (first_length ..).le⟩,
    funext₂ fun u g => by
      rw [Strand.read, lookup_pairs, if_pos (mem_uses u), Option.getD_some, vector_first (nth_past _)]; exact dif_pos g.2⟩

theorem writes : Writes := fun G S hS => by
  refine ⟨fun B r aux h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p h1 h2 h3 => ?_, fun v h => ⟨_, (first_length ..).le, vector_first h⟩⟩
  · obtain ⟨l, t, e⟩ := entries hS h3
    let c : Cast G := ⟨first (2 ^ 22) r.sum, first (2 ^ 22) r.word, l, listed S r.nonces, r.sid, r.audited.toList, 2 ^ 17,
      first (40 * 2 ^ 17) fun k => r.rows (k / 2 ^ 17) (k % 2 ^ 17), r.request, r.fast, aux⟩
    have rows (g n) : c.read.rows g n = if 2 ^ 17 * g + n < 40 * 2 ^ 17 then r.rows ((2 ^ 17 * g + n) / 2 ^ 17) ((2 ^ 17 * g + n) % 2 ^ 17) else false :=
      first_getD ..
    have read : c.read = { r with rows := c.read.rows } := by
      have : given (.inr 0) (listed S r.nonces) = r.nonces := funext fun j => by
        rw [given_listed]; split_ifs with u
        exacts [rfl, ((h4 j).1 u).symm]
      simp only [Cast.read, c, vector_first h1, vector_first h2, e, this, toList_toFinset, h8]
    refine ⟨c, ⟨(first_length ..).le, (first_length ..).le, t, ⟨(listed_length ..).le.trans hS, fun y m => (mem_listed m).2 ▸ (h4 _).2⟩,
      ⟨(length_toList _).le.trans ((card_le_card h5).trans (card_range _).le), fun k m => mem_range.1 (h5 (mem_toList.1 m))⟩, le_rfl,
      (first_length ..).le.trans (by norm_num), h6, h7, h9⟩, read, fun g hg n hn => ?_, fun h => ?_⟩
    · rw [rows, if_pos (by omega)]; congr 1 <;> omega
    · rw [read, show c.read.rows = r.rows from funext₂ fun g n => by rw [rows, h, h, ite_self]]
  · obtain ⟨l, t, e⟩ := entries hS (h2 false)
    obtain ⟨l', t', e'⟩ := entries hS (h2 true)
    choose f tf ef using strand
    let S' := S.filter fun j => p.named j ≠ none
    refine ⟨⟨listed S' fun j => (f ((p.named j).getD 0).1, f ((p.named j).getD 0).2), l, l', p.spoiled.toList⟩,
      ⟨⟨(listed_length ..).le.trans ((card_filter_le ..).trans hS), fun y m => by rw [(mem_listed m).2]; exact ⟨tf _, tf _⟩⟩, t, t',
        (length_toList _).le.trans ((card_le_card h3).trans hS)⟩, ?_⟩
    obtain ⟨named, got, spoiled⟩ := p
    simp only [Direct.read, toList_toFinset, Private.mk.injEq, and_true]
    refine ⟨funext fun j => ?_, funext fun b => by cases b <;> assumption⟩
    rw [listed, lookup_pairs]
    rcases u : named j with _ | y
    · rw [if_neg (by simp [S', u])]; rfl
    · rw [if_pos (by simpa [S', u] using by_contra fun c => by simp [show named j = none from h1 j c] at u)]
      simp only [Option.map_some, Option.getD_some, ef]
end MoulinHelped.Adaptive.Counted.Witness
