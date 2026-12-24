import ExactSeeds.Proof.SortingSlot
/-! # The caps of the tree, the trim, and the slots of a part -/
namespace ExactSeeds.Proof.Sorter
open Finset ExactSeeds.Sorter
open scoped BigOperators

variable {n : ℕ} {φ : Row}
theorem card_flagged (P : ℕ → Prop) [DecidablePred P] :
    #{i ∈ flagged n φ | P i.val} = #{i ∈ range (n * 256) | φ i = 1 ∧ P i} := by
  refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) fun b hb => ?_
  · simpa [flagged] using hi
  · simp only [mem_filter, mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa [flagged] using hb.2, rfl⟩
theorem card_start {a : ℕ} (ha : a ≤ n * 256) : #{i ∈ flagged n φ | i.val < a} = ones φ a := by
  rw [card_flagged (· < a), ones]
  congr 1; ext i; simp only [mem_filter, mem_range]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨by omega, h.2, h.1⟩⟩
theorem card_all : #(flagged n φ) = ones φ (n * 256) := by
  rw [← card_start le_rfl, filter_true_of_mem fun i _ => i.2]
theorem level_iff {s M : ℕ} (h : s * M = n * 256) (c : ℕ) :
    (∀ u < M, span φ (s * u) s ≤ c) ↔ ∀ u, #{i ∈ flagged n φ | i.val / s = u} ≤ c := by
  have hin : ∀ u < M, #{i ∈ flagged n φ | i.val / s = u} = span φ (s * u) s := fun u hu => by
    rw [card_flagged (· / s = u), span, ones, ← h]
    refine (card_bij (fun t _ => s * u + t) (fun t ht => ?_) (fun _ _ _ _ h => by omega) fun i hi => ?_).symm
    · simp only [mem_filter, mem_range] at ht ⊢
      have : s * (u + 1) ≤ s * M := Nat.mul_le_mul_left _ hu
      refine ⟨by linarith, ht.2, ?_⟩
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht.1, add_zero]
    · simp only [mem_filter, mem_range] at hi
      obtain ⟨hi, hφ, rfl⟩ := hi
      have hs : 0 < s := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le i) hi)
      exact ⟨i % s, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hs), by rwa [Nat.div_add_mod]⟩, Nat.div_add_mod i s⟩
  refine ⟨fun hall u => ?_, fun hall u hu => hin u hu ▸ hall u⟩
  by_cases hu : u < M
  · rw [hin u hu]; exact hall u hu
  · rw [filter_false_of_mem, card_empty]
    · exact Nat.zero_le _
    · rintro i - rfl
      exact hu (Nat.div_lt_of_lt_mul (i.2.trans_eq h.symm))
theorem levels_iff (block : ℕ) (L : List (ℕ × ℕ)) {M : ℕ} (h : 8 * blocks L * M = n * 256) :
    (∀ u < M, Good block φ L u) ↔ ∀ x ∈ levels block L, ∀ u, #{i ∈ flagged n φ | i.val / x.1 = u} ≤ x.2 := by
  induction L generalizing M with
  | nil => simpa [levels, Good] using level_iff (φ := φ) (s := 8) h block
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    rw [blocks_cons] at h
    simp only [levels, List.forall_mem_append, List.forall_mem_singleton]
    rw [← ih (M := m * M) (by rw [← h]; ring), ← level_iff h c]
    have e : ∀ u, span φ (8 * blocks L * (m * u)) (8 * blocks L * m) =
        span φ (8 * (m * blocks L) * u) (8 * (m * blocks L)) := fun u => by congr 1 <;> ring
    refine ⟨fun hall => ⟨fun v hv => ?_, fun u hu => e u ▸ (hall u hu).2⟩, fun hall u hu => ⟨fun k hk => hall.1 _ ?_, ?_⟩⟩
    · have hm : 0 < m := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le v) hv)
      have := (hall (v / m) (Nat.div_lt_of_lt_mul hv)).1 (v % m) (Nat.mod_lt _ hm)
      rwa [Nat.div_add_mod] at this
    · have : m * (u + 1) ≤ m * M := Nat.mul_le_mul_left _ hu
      linarith
    · rw [e]; exact hall.2 u hu
theorem fine_iff {T : Layout} (h : n * 256 = 8 * T.size) : Fine T φ ↔ ¬ (T.sorting n).Over (flagged n φ) := by
  have hs : ∀ k < T.starts.length, #{i ∈ flagged n φ | i.val < 8 * ((k + 1) * blocks T.inner)} =
      ones φ (8 * blocks T.inner * (k + 1)) := fun k hk => by
    rw [card_start, mul_comm (k + 1), mul_assoc]
    rw [h, Layout.size]; gcongr
  simp only [Layout.sorting, tree, not_or, not_exists, not_and, not_lt, List.forall_mem_map, List.mem_range]
  rw [← levels_iff T.block T.inner (size_eq.trans h.symm), card_all, congrArg (ones φ) h]
  refine ⟨fun hF => ⟨hF.le_slots, fun u hu => (hF u hu).1, fun k hk => hs k hk ▸ (hF k (by omega)).2⟩,
    fun hF k hk => ⟨hF.2.1 k hk, ?_⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact hs k hk ▸ hF.2.2 k hk
  · rw [size_eq, late_last]; exact hF.1
theorem lone_iff (x : Row) : Lone x ↔ x 9 = 1 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧
    x 7 = 0 ∧ x 8 = 0 := by
  simp only [Lone, Nat.forall_lt_succ_right, and_assoc, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
end ExactSeeds.Proof.Sorter

namespace ExactSeeds.Proof
open Finset ExactSeeds.Sorter Proof.Sorter
theorem capped : Capped := fun _ _ _ h => ok_iff.trans (fine_iff h)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem trimmed : Trim := by
  refine ⟨fun x => ?_, by decide⟩
  simp only [lone_iff, trim, value, prod_Ico_eq_prod_range, prod_range_succ, sum_range_succ, prod_range_zero, sum_range_zero,
    Nat.reduceSub, Nat.reduceAdd]
  generalize x 0 = a0, x 1 = a1, x 2 = a2, x 3 = a3, x 4 = a4, x 5 = a5, x 6 = a6, x 7 = a7, x 8 = a8, x 9 = a9, x 10 = a10
  revert a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  decide +kernel
theorem kinds : Kinds := by
  refine ⟨fun w x hk hv hs hl => ⟨hs, hl, ?_⟩, fun y x hk hv h9 => ?_⟩
  · rw [← hl, hv, kindW]; split_ifs <;> simp [*] <;> omega
  · have hl : ¬ Lone x := fun h => one_ne (h.1.symm.trans h9)
    refine ⟨fun _ => h9, ?_, ?_⟩
    · rw [kindY]; split_ifs <;> simp [*]
    · rw [hv, kindY]; split_ifs <;> simp [*] <;> omega
theorem filled : Filled := fun n T l φ pay hn hφ hfit => by
  have hS : near l = flagged n φ := by ext i; simp [flagged, hφ]
  rw [hS] at hfit ⊢
  refine ⟨fun hO j => (overflow T φ pay (ok_bad fun h => (fine_iff hn).1 h hO) j).2, fun hO => ?_⟩
  have h := (fine_iff hn).2 hO
  have hm : ∀ j, T.mark φ pay j = (trim 1 (T.nu φ j) (T.got φ pay j)).2 := fun j => by
    simp [Layout.mark, ok_good h, add_self]
  refine ⟨fun i hi => ?_, fun j hj hN => ?_⟩
  · obtain ⟨hj, hnu, hp, hg⟩ := slot_good pay h (hn ▸ i.2) (mem_filter.1 hi).2
    obtain ⟨hs, hl, hv⟩ := hfit i hi
    have hc : #{i' ∈ flagged n φ | i' < i} = ones φ i := card_start i.2.le
    simp only [hc]
    refine ⟨hj, hp, hg, ?_, ?_⟩
    · rw [Layout.live, ok_good h, hnu, hg, hv, (trimmed.1 _ hs).2]
    · rw [hm, hnu, hg, hl, (trimmed.1 _ hs).1]
  · rw [card_all, hn] at hN
    obtain ⟨hnu, hp, hg⟩ := slot_empty pay h hj hN
    refine ⟨hp, hg, ?_, ?_⟩
    · rw [Layout.live, ok_good h, hnu, hg, trimmed.2]
    · rw [hm, hnu, hg, trimmed.2]
open Classical in
theorem shown_iff {lam ν : Bit} {x : Fp} {y : Kind × Fp} (hv : ν = 1 ↔ y.1 = .live) (hm : lam = 1 ↔ y.1 = .lone)
    (hx : y.1 = .live → x = y.2) : lam + ν * (if Table x then 1 else 0) = 0 ↔ ¬ Refused y := by
  rcases bit_cases lam with rfl | rfl <;> rcases bit_cases ν with rfl | rfl <;> simp_all [Refused]
theorem slotMarks : SlotMarks := fun n T l φ pay x hn hφ hfit hx => by
  obtain ⟨hover, hfine⟩ := filled n T l φ pay hn hφ hfit
  by_cases hO : (T.sorting n).Over (near l)
  · refine iff_of_false (fun h => ?_) fun h => h.1 hO
    have := h 0 T.pos
    rw [(hover hO 0).1, (hover hO 0).2] at this
    simp at this
  obtain ⟨hin, hout⟩ := hfine hO
  have key := fun i hi => shown_iff (hin i hi).2.2.2.1 (hin i hi).2.2.2.2 (hx i)
  refine ⟨fun h => ⟨hO, fun i => ?_⟩, fun h j hj => ?_⟩
  · by_cases hi : i ∈ near l
    · exact (key i hi).1 (h _ (hin i hi).1)
    · have : (l i).1 = .far := by simpa [near] using hi
      simp [Refused, this]
  · by_cases hN : #(near l) ≤ j
    · rw [(hout j hj hN).2.2.1, (hout j hj hN).2.2.2]; simp
    · have hS : near l = flagged n φ := by ext i; simp [flagged, hφ]
      rw [hS, card_all, ones_eq, not_le] at hN
      have hc : ∀ hf : (Set.ofPred (φ · = 1)).Finite, j < #hf.toFinset := fun hf => hN.trans_le (Nat.count_le_card hf _)
      let i : Fin (n * 256) := ⟨_, Nat.nth_lt_of_lt_count hN⟩
      have hj : #{i' ∈ near l | i' < i} = j := by
        rw [hS]; exact (card_start i.2.le).trans ((ones_eq _ _).trans (Nat.count_nth hc))
      exact hj ▸ (key i ((hφ i).1 (Nat.nth_mem j hc))).2 (h.2 i)
theorem designLayouts : Design := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
end ExactSeeds.Proof
