import Aggregate.Unregistered.Statement.Key.Link

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Link

def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: t, acc => !acc.testBit a && fresh t (acc ||| 2 ^ a)

theorem fresh_spec : ∀ (l : List ℕ) (acc : ℕ), fresh l acc = true → l.Nodup ∧ ∀ a ∈ l, acc.testBit a = false
  | [], _, _ => by simp
  | a :: t, acc, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := fresh_spec t _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun ha => ?_, h1⟩, fun b hb => ?_⟩
    · have := h2 a ha
      simp [Nat.testBit_or] at this
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · have := h2 b hb
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

def bitsOf : List ℕ → ℕ
  | [] => 0
  | a :: t => 2 ^ a ||| bitsOf t

theorem mem_of_bit : ∀ (l : List ℕ) (a : ℕ), (bitsOf l).testBit a = true → a ∈ l
  | [], _, h => by simp [bitsOf] at h
  | b :: t, a, h => by
    simp only [bitsOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_bit t a h)

theorem all_nodup : (pubAt ++ copies.map (·.1) ++ copies.map (·.2)).Nodup :=
  (fresh_spec _ 0 (by decide +kernel)).1

theorem all_lt : ∀ a ∈ pubAt ++ copies.map (·.1) ++ copies.map (·.2), a < 2 ^ 13 := by
  have h : (pubAt ++ copies.map (·.1) ++ copies.map (·.2)).all (fun a => decide (a < 2 ^ 13)) = true := by
    decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.1 h a ha)

def written : List ℕ := (List.range 252).flatMap holders ++ (List.range 30).map fun b => 128 * b + 124

theorem spread_fst (row : ℕ → W) : (spreadRow row).map (·.1) = written := by
  simp only [spreadRow, written, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_id']

theorem written_nodup : written.Nodup := (fresh_spec _ 0 (by decide +kernel)).1

theorem written_pub : ∀ a ∈ written, a ∈ pubAt := by
  have h : written.all (fun a => (bitsOf pubAt).testBit a) = true := by decide +kernel
  exact fun a ha => mem_of_bit _ _ (List.all_eq_true.1 h a ha)

theorem pub_nodup : pubAt.Nodup := all_nodup.of_append_left.of_append_left
theorem dst_nodup : (copies.map (·.1)).Nodup := all_nodup.of_append_left.of_append_right
theorem pub_lt : ∀ a ∈ pubAt, a < 2 ^ 13 := fun a ha => all_lt a (by simp [ha])
theorem dst_lt : ∀ p ∈ copies, p.1 < 2 ^ 13 := fun p hp =>
  all_lt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
theorem src_lt : ∀ p ∈ copies, p.2 < 2 ^ 13 := fun p hp =>
  all_lt _ (List.mem_append_right _ (List.mem_map_of_mem hp))
theorem dst_not_pub : ∀ p ∈ copies, p.1 ∉ pubAt := fun _ hp ha =>
  (List.nodup_append.1 all_nodup.of_append_left).2.2 _ ha _ (List.mem_map_of_mem hp) rfl

theorem slotWord_entry (rows : List Row) (i : ℕ) (h : i < rows.length) (a : ℕ) :
    slotWord rows (16 + i) a = pubWord rows[i] a := by
  simp [slotWord, h]

theorem slotWord_off (rows : List Row) (j a : ℕ) (h : j < 16 ∨ 16 + rows.length ≤ j) : slotWord rows j a = 0 := by
  unfold slotWord
  split_ifs with h16
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

end Aggregate.Circuit.Unregistered.Link

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Link

theorem link_sets : LinkSets :=
  ⟨all_nodup, by decide +kernel, by decide +kernel, all_lt,
    fun row => ⟨spread_fst row ▸ written_nodup,
      fun _ hp => written_pub _ (spread_fst row ▸ List.mem_map_of_mem hp)⟩,
    fun _ rows _ h i hi hn => ⟨fun a ha => ((h _ hn).1 a ha).trans (slotWord_entry rows i hi a), (h _ hn).2⟩⟩

end Aggregate.Circuit.Unregistered
