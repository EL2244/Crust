import Block.Lists.Proof.Base
/-! # Totals, and the lists that close -/
noncomputable section
namespace BlockLists.Toss
open Common Moulin Classical Function Finset BlockSigner
open scoped ENNReal
variable {τ : Toss} {sid sid' : ℕ} {j : Party} {L : Entries}

theorem total_congr {τ' : Toss} (r : ∀ i, τ'.Reads sid i L ↔ τ.Reads sid i L) (s : ∀ i, τ.Reads sid i L → τ'.shown sid i = τ.shown sid i) :
    τ'.total sid L = τ.total sid L := by
  unfold total
  simp only [r]
  refine if_congr (forall_congr' fun i => imp_congr_right fun h => by rw [s i h]) (congrArg some (sum_congr rfl fun i _ => ?_)) rfl
  split_ifs with h
  exacts [by rw [s i h], rfl]
theorem total_off (h : sid' = sid → ¬ τ.Reads sid j L) (x) : (τ.reveal sid j x).total sid' L = τ.total sid' L :=
  total_congr (fun _ => Iff.rfl) fun i r => by
    by_cases e : sid' = sid
    · subst e; simp only [reveal, update_self]; exact update_of_ne (fun c : i = j => h rfl (c ▸ r)) ..
    · simp only [reveal, update_of_ne e]
theorem total_open (r : τ.Reads sid j L) (h : τ.shown sid j = none) : τ.total sid L = none :=
  if_neg fun c => by have := c j r; rw [h] at this; cases this
theorem total_shift (r : τ.Reads sid j L) (x) : (τ.reveal sid j x).total sid L = ((τ.reveal sid j 0).total sid L).map (x + ·) := by
  have e (y) (i) : (τ.reveal sid j y).Reads sid i L ↔ τ.Reads sid i L := Iff.rfl
  unfold total
  simp only [e]
  simp only [reveal, update_self]
  have c : (∀ i, τ.Reads sid i L → (update (τ.shown sid) j (some x) i).isSome) ↔
      ∀ i, τ.Reads sid i L → (update (τ.shown sid) j (some 0) i).isSome := forall_congr' fun i => imp_congr_right fun _ => by
    by_cases d : i = j
    · subst d; simp
    · simp only [update_of_ne d]
  rw [if_congr c rfl rfl]
  split_ifs
  swap; · rfl
  rw [Option.map_some, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), if_pos r, if_pos r, update_self, update_self,
    Option.getD_some, Option.getD_some, zero_add]
  exact congrArg (fun y => some (x + y)) (sum_congr rfl fun i hi => by simp only [update_of_ne (ne_of_mem_erase hi)])
theorem total_vow {k c} (new : τ.vowed sid j = none) (h : sid' = sid → (L j).map Prod.fst ≠ some c) :
    (τ.vow sid j k c).total sid' L = τ.total sid' L := total_congr (fun i => by
  by_cases e : sid' = sid
  · subst e
    by_cases d : i = j
    · subst d; simpa only [Reads, vow, new, update_self, Option.mem_def, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        exists_false, iff_false] using h rfl
    · simp only [Reads, vow, update_self, update_of_ne d]
  · simp only [Reads, vow, update_of_ne e]) fun _ _ => rfl
theorem mem_closing {y : Cell} : y ∈ τ.closing sid j ↔ y.1 = sid ∧ ∃ i, ∃ L ∈ τ.held sid i, τ.Reads sid j L ∧ τ.total sid L = some y.2 := by
  simp only [closing, List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.map_eq_some_iff, Option.mem_def]
  exact ⟨fun ⟨i, L, a, b, m, c, d⟩ => d ▸ ⟨rfl, i, L, a, b, c⟩, fun ⟨e, i, L, a, b, c⟩ => ⟨i, L, a, b, _, c, e ▸ rfl⟩⟩
variable (τ sid j) in
/-- The holders whose lists close when the piece of j shows. -/
def closers : Finset Party := univ.filter fun i => ∃ L ∈ τ.held sid i, τ.Reads sid j L ∧ ((τ.reveal sid j 0).total sid L).isSome
theorem mem_closers {i} (x) : i ∈ τ.closers sid j ↔ ∃ L ∈ τ.held sid i, τ.Reads sid j L ∧ ((τ.reveal sid j x).total sid L).isSome := by
  simp only [closers, mem_filter, mem_univ, true_and]
  exact exists_congr fun L => and_congr_right fun _ => and_congr_right fun r => by rw [total_shift r x, Option.isSome_map]
theorem length_closing (x) : ((τ.reveal sid j x).closing sid j).length = #(τ.closers sid j) := by
  rw [closing, List.length_filterMap_eq_countP, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  refine congrArg card (Finset.ext fun i => ?_)
  rw [mem_closers x]
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Option.isSome_iff_exists, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.mem_def]
  exact ⟨fun ⟨_, L, a, b, m, c, _⟩ => ⟨L, a, b, m, c⟩, fun ⟨L, a, b, m, c⟩ => ⟨_, L, a, b, m, c, rfl⟩⟩
/-- Each list that closes meets each input of its session with chance 2^-512. -/
theorem closing_rare (S : Finset Cell) : mean (unif Piece) (fun x => ind (∃ y ∈ S, y ∈ (τ.reveal sid j x).closing sid j)) ≤
    ∑ y ∈ S, if y.1 = sid then (#(τ.closers sid j) : ℝ≥0∞) / 2 ^ 512 else 0 := by
  refine (mean_ind_exists_le ..).trans (sum_le_sum fun y _ => ?_)
  split_ifs with e
  swap; · exact ((mean_ind_eq_zero ..).2 fun x _ c => e (mem_closing.1 c).1).le
  let f (i : Party) : Piece := y.2 - ((τ.held sid i).bind ((τ.reveal sid j 0).total sid)).getD 0
  refine (mean_ind_mono _ (E' := fun x => x ∈ f '' τ.closers sid j) fun x _ c => ?_).trans
    ((mean_unif_set _ _ ((Set.encard_image_le ..).trans_eq (Set.encard_coe_eq_coe_finsetCard _))).trans_eq (by rw [card_piece]))
  obtain ⟨-, i, L, a, r, t⟩ := mem_closing.1 c
  refine ⟨i, (mem_closers x).2 ⟨L, a, r, by rw [t]; rfl⟩, ?_⟩
  rw [total_shift (τ := τ) r, Option.map_eq_some_iff] at t
  obtain ⟨m, t, e⟩ := t
  simp only [f, show τ.held sid i = some L from a, Option.bind_some, t, Option.getD_some, ← e, add_sub_cancel_right]
end BlockLists.Toss
