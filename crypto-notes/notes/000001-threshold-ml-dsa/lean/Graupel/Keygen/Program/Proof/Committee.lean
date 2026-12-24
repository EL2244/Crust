import Graupel.Keygen.Program.Statement.Joined
/-! # The committee in the engine's terms and in those of the ideal engine -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Common Whole
open Moulin.Engine (Account Results nth)
variable {T N R : ℕ} {C : Finset Party}

theorem mem_corrupt (hN : N ≤ 128) {i : Fin N} : i ∈ (setup T N C R).C ↔ i.castLE hN ∈ C := by
  rw [mem_filter, and_iff_right (mem_univ _), show Fin.ofNat 128 i.val = i.castLE hN from Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le hN))]
theorem nth_cast {M : Type} [Zero M] (hN : N ≤ 128) (f : Fin N → M) (i : Fin N) : nth f (i.castLE hN).val = f i := dif_pos i.2
theorem setup_ok (h : Sized T N C) : (setup T N C R).Ok := by
  obtain ⟨h2, hT, hN, hC⟩ := h
  refine ⟨fun j => ⟨by simp, j.2.trans_le hN⟩, fun ρ => ⟨fun i _ j _ h => Nat.succ_lt_succ h, h2, hT.trans hN, ?_, ?_⟩⟩
  · exact (card_le_card_of_injOn (Fin.castLE hN) (fun i hi => (mem_corrupt hN).1 (mem_inter.1 hi).2)
      (Fin.castLE_injective hN).injOn).trans_lt hC
  · by_cases e : 0 = ρ <;> simp [Moulin.Engine.Setup.on, e, hT]
/-- The first honest party of a session of all parties is the least honest party of the committee. -/
theorem lead_eq (hN : N ≤ 128) {h : Fin N} (hh : (Moulin.Engine.honest (G := setup T N C R) univ).head? = some h) :
    h ∉ (setup T N C R).C ∧ lead N C = h.castLE hN := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 hh
  have m (j) : j ∈ h :: l ↔ j ∉ (setup T N C R).C := by rw [← e, Moulin.Engine.honest, mem_sort, mem_sdiff, and_iff_right (mem_univ _)]
  have so : (h :: l).Pairwise (· ≤ ·) := e ▸ pairwise_sort _ _
  have hm := (m h).1 List.mem_cons_self
  have mem : h.castLE hN ∈ honest N C := mem_filter.2 ⟨mem_univ _, h.2, mt (mem_corrupt hN).2 hm⟩
  refine ⟨hm, (dif_pos ⟨_, mem⟩).trans (le_antisymm (min'_le _ _ mem) (le_min' _ _ _ fun j hj => ?_))⟩
  obtain ⟨lt, hj⟩ := (mem_filter.1 hj).2
  rcases List.mem_cons.1 ((m ⟨j, lt⟩).2 (mt (mem_corrupt hN).1 hj)) with rfl | hl
  exacts [le_rfl, List.rel_of_pairwise_cons so hl]
/-- What the honest parties hold by Lemma 1 is what the ideal engine hands them. -/
theorem handed_names (hN : N ≤ 128) (a : Account (setup T N C R)) (out : Results) (old : a.t.old = univ)
    (hh : (Moulin.Engine.honest a.t.old).head? = some a.h) (w : Held) : handed N C (names a out) w = fun j : Party =>
      nth (fun j => if j ∈ a.t.old \ (setup T N C R).C then if j = a.h then
        w - named a out none - ∑ i ∈ a.t.old.erase j, named a out (some i) else named a out (some j) else 0) j := by
  rw [old] at hh ⊢
  obtain ⟨good, lead⟩ := lead_eq hN hh
  funext j
  rw [handed, lead]
  split_ifs with e
  · subst e
    have : ∑ i : Party with i.val < N ∧ i ≠ a.h.castLE hN, names a out (some i) =
        ∑ i ∈ univ.erase a.h, if i ∈ (setup T N C R).C then 0 else named a out (some i) := by
      symm
      exact sum_bij (fun i _ => i.castLE hN) (fun i hi => by simpa using hi) (fun _ _ _ _ e => Fin.castLE_injective hN e)
        (fun j hj => ⟨⟨j, (mem_filter.1 hj).2.1⟩, mem_erase.2 ⟨fun e => (mem_filter.1 hj).2.2 (e ▸ rfl), mem_univ _⟩, rfl⟩)
        fun i _ => by rw [names, nth_cast]
    rw [this, names, nth_cast, if_pos (mem_sdiff.2 ⟨mem_univ _, good⟩), if_pos rfl, sub_sub, sub_sub, add_assoc, sum_ite,
      sum_const_zero, zero_add, filter_notMem_eq_sdiff, add_comm (∑ c ∈ _, _), sum_sdiff (subset_erase.2 ⟨subset_univ _, good⟩)]
  · rw [names, nth, nth]
    split_ifs with lt <;> simp_all [Fin.ext_iff]
end Graupel.Keygen.Program
