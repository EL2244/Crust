import Refine.Ogive.Proof.Sets.Params
/-! # Facts on sets, blocks and places -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed

theorem mem_members {S i : ℕ} : i ∈ members S ↔ has S i := by
  simp only [members, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by have := h.2.1; omega⟩, h⟩⟩
theorem members_nodup (S : ℕ) : (members S).Nodup := by
  exact (List.nodup_range' 1).filter _
theorem size_le (S : ℕ) : size S ≤ 16 := by
  exact (List.length_filter_le ..).trans (by simp)
theorem has_single {u i : ℕ} (hu : 1 ≤ u ∧ u ≤ 16) : has (single u) i ↔ i = u := by
  simp only [has, single, Nat.testBit_two_pow, decide_eq_true_eq]; omega
theorem single_lt {u : ℕ} (hu : u ≤ 16) : single u < 2 ^ 16 := by
  exact Nat.pow_lt_pow_right (by decide) (by omega)
theorem single_inj {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : single u = single v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := Nat.pow_right_injective (le_refl 2) h
  omega
theorem single_and {u S : ℕ} (hu : 1 ≤ u ∧ u ≤ 16) : single u &&& S = 0 ↔ ¬ has S u := by
  rw [single, Nat.two_pow_and]
  simp only [has, hu.1, hu.2, true_and]
  cases S.testBit (u - 1) <;> simp
theorem Within.has {S N i : ℕ} (h : Within S N) (hi : has S i) : 1 ≤ i ∧ i ≤ N := by
  refine ⟨hi.1, ?_⟩
  by_contra c
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (show N ≤ i - 1 by omega)))
  rw [hi.2.2] at this; cases this
theorem zero_iff (S : ℕ) (h : S < 2 ^ 16) : S = 0 ↔ ∀ i, ¬ has S i := by
  refine ⟨fun e i k => by simpa [e] using k.2.2, fun k => Nat.eq_of_testBit_eq fun e => ?_⟩
  by_cases c : e < 16
  · simpa [has, show e + 1 ≤ 16 from c] using k (e + 1)
  · simpa using Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
theorem has_and (S T i : ℕ) : has (S &&& T) i ↔ has S i ∧ has T i := by
  simp only [has, Nat.testBit_and, Bool.and_eq_true]; tauto
theorem has_or (S T i : ℕ) : has (S ||| T) i ↔ has S i ∨ has T i := by
  simp only [has, Nat.testBit_or, Bool.or_eq_true]; tauto
theorem members_inter (S T : ℕ) : members (S &&& T) = (members S).filter (has T ·) := by
  simp only [members, List.filter_filter]
  exact List.filter_congr fun i _ => by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, has_and]; tauto
theorem dealer_le (U : ℕ) : 1 ≤ dealer U ∧ dealer U ≤ 17 ∧ ¬ has U (dealer U) ∧ ∀ j, 1 ≤ j → j < dealer U → has U j := by
  have m : 17 ∈ {i | 1 ≤ i ∧ ¬ has U i} := ⟨by decide, fun h => by have := h.2.1; omega⟩
  have k := Nat.sInf_mem ⟨_, m⟩
  refine ⟨k.1, Nat.sInf_le m, k.2, fun j h1 h2 => ?_⟩
  by_contra c
  exact Nat.notMem_of_lt_sInf h2 ⟨h1, c⟩
namespace Terms
variable {τ : Terms}
theorem mem_parties {i : ℕ} : i ∈ τ.parties ↔ 1 ≤ i ∧ i ≤ τ.N := by
  simp only [parties, List.mem_range'_1]; omega
theorem Fit.N (h : τ.Fit) : 3 ≤ τ.N ∧ τ.N ≤ 16 ∧ (τ.form = .three → τ.N ≤ 5) ∧ 2 ≤ τ.T ∧ τ.T ≤ 4 := by
  obtain ⟨h1, h2⟩ := h
  have := (tame h1).three
  split at h2 <;> rename_i e <;> simp only [e, forall_const, false_imp_iff, true_and] <;> omega
theorem Fit.three (h : τ.Fit) : τ.form = .three ↔ τ.row.n ≠ 0 := by
  obtain ⟨-, h2⟩ := h
  split at h2 <;> rename_i e <;> simp [e, h2.1]
/-- The two teams lie among the parties and part them. -/
theorem Fit.teams (h : τ.Fit) (e : τ.form ≠ .three) : Within τ.team τ.N ∧ Within τ.other τ.N ∧ has τ.team 1 ∧
    ∀ i ∈ τ.parties, (has τ.other i ↔ ¬ has τ.team i) := by
  have hN := h.N
  have k := h.2
  rw [if_neg e] at k
  obtain ⟨-, -, -, -, -, a, b, -⟩ := k
  refine ⟨a, Nat.xor_lt_two_pow (by have := Nat.two_pow_pos τ.N; omega) a, b, fun i hi => ?_⟩
  have := mem_parties.1 hi
  simp only [has, other, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, this.1, show i ≤ 16 by omega, show i - 1 < τ.N by omega,
    decide_true, true_and]
  cases τ.team.testBit (i - 1) <;> simp
theorem Fit.blocks_length (_ : τ.Fit) : τ.blocks.length = if τ.form = .three then τ.N else 2 := by
  unfold blocks; split <;> simp [parties]
theorem Fit.blocks_nodup (h : τ.Fit) : τ.blocks.Nodup := by
  unfold blocks
  split
  · exact (List.nodup_range' 1).map_on fun a ha b hb e =>
      (single_inj (mem_parties.1 ha).1 (mem_parties.1 hb).1).1 e
  · rename_i e
    have := h.teams e
    have ne : τ.team ≠ τ.other := fun c => (this.2.2.2 1 (mem_parties.2 ⟨le_rfl, by have := h.N; omega⟩)).1 (c ▸ this.2.2.1) this.2.2.1
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    omega
theorem Fit.blocks_lt (h : τ.Fit) : ∀ U ∈ τ.blocks, Within U τ.N := by
  intro U hU
  unfold blocks at hU
  split at hU
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hU
    have := mem_parties.1 hu
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rename_i e
    obtain ⟨a, b, -⟩ := h.teams e
    unfold Within at *
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    omega
/-- The dealer of a block is a party. -/
theorem Fit.dealer (h : τ.Fit) : ∀ U ∈ τ.blocks, dealer U ∈ τ.parties := by
  intro U hU
  have hN := h.N
  obtain ⟨d1, -, -, d4⟩ := dealer_le U
  suffices ∃ j ∈ τ.parties, ¬ has U j by
    obtain ⟨j, hj, c⟩ := this
    have := mem_parties.1 hj
    refine mem_parties.2 ⟨d1, ?_⟩
    by_contra k
    exact c (d4 j this.1 (by omega))
  unfold blocks at hU
  split at hU
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hU
    have := mem_parties.1 hu
    by_cases c : u = 1
    · exact ⟨2, mem_parties.2 (by omega), by rw [has_single (by omega)]; omega⟩
    · exact ⟨1, mem_parties.2 (by omega), by rw [has_single (by omega)]; omega⟩
  · rename_i e
    obtain ⟨a, b, c, d⟩ := h.teams e
    have two : 2 ≤ size τ.other := by have := h.2; rw [if_neg e] at this; exact this.2.2.2.2.2.2.2.2
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := members τ.other) (by unfold size at two; omega)
    have hj := mem_members.1 hj
    have pj := mem_parties.2 (b.has hj)
    have p1 : 1 ∈ τ.parties := mem_parties.2 (by omega)
    have : U = τ.team ∨ U = τ.other := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; omega
    rcases this with rfl | rfl
    · exact ⟨j, pj, (d j pj).1 hj⟩
    · exact ⟨1, p1, fun k => (d 1 p1).1 k c⟩
/-- Three signers hold the pieces of all other parties, and a party of two teams holds one piece. -/
theorem Fit.held_three (h : τ.Fit) (hf : τ.form = .three) (i : ℕ) : τ.held i = (τ.parties.filter (· ≠ i)).map single := by
  have hN := h.N
  rw [held, blocks, if_pos hf, List.filter_map]
  refine congrArg _ (List.filter_congr fun u hu => ?_)
  have := mem_parties.1 hu
  simp only [Function.comp, has_single (show 1 ≤ u ∧ u ≤ 16 by omega), eq_comm (a := i)]
theorem Fit.held_length (h : τ.Fit) {i : ℕ} (hi : i ∈ τ.parties) : (τ.held i).length = if τ.form = .three then τ.N - 1 else 1 := by
  split
  · rename_i e
    rw [h.held_three e, List.length_map]
    have n : τ.parties.Nodup := List.nodup_range' 1
    have : τ.parties.filter (· ≠ i) = τ.parties.erase i := by
      rw [n.erase_eq_filter]; exact List.filter_congr fun u _ => by by_cases u = i <;> simp [*]
    rw [this, List.length_erase_of_mem hi]; simp [parties]
  · rename_i e
    have d := (h.teams e).2.2.2 i hi
    rw [held, blocks, if_neg e]
    rcases le_total τ.team τ.other with c | c <;> by_cases k : has τ.team i <;> simp [c, k, d]
theorem width_cases (τ : Terms) : τ.form = .three ∧ τ.width = 3 ∨ τ.form ≠ .three ∧ τ.width = 4 := by
  unfold width; split <;> simp [*]
theorem Serves.length {S : ℕ} (h : τ.Serves S) : (τ.places S).length = τ.width := by
  rw [← h.2.1]; unfold places size
  split
  · rfl
  · rw [List.length_append]
    have := List.length_eq_length_filter_add (l := members S) (fun i => decide (has τ.team i))
    simpa using this.symm
theorem mem_places {S i : ℕ} : i ∈ τ.places S ↔ has S i := by
  unfold places
  split
  · exact mem_members
  · simp only [List.mem_append, List.mem_filter, mem_members, decide_eq_true_eq]; tauto
theorem places_nodup (S : ℕ) : (τ.places S).Nodup := by
  unfold places
  split
  · exact members_nodup S
  · refine List.nodup_append.2 ⟨(members_nodup S).filter _, (members_nodup S).filter _, fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hb.2 ha.2
/-- Each place holds a party. -/
theorem Serves.party {S i : ℕ} (h : τ.Serves S) (hi : i ∈ τ.places S) : i ∈ τ.parties := by
  exact mem_parties.2 (h.1.has (mem_places.1 hi))
theorem Serves.place {S p : ℕ} (h : τ.Serves S) (hp : p < τ.width) : (τ.places S)[p]! ∈ τ.parties ∧ has S (τ.places S)[p]! := by
  have l : p < (τ.places S).length := by rw [h.length]; exact hp
  have m : (τ.places S)[p]! ∈ τ.places S := by rw [getElem!_pos _ p l]; exact List.getElem_mem l
  exact ⟨h.party m, mem_places.1 m⟩
end Terms
end Refine.Ogive
