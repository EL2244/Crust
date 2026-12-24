import Refine.Rime87.Statement.Bytes
/-! # Facts on the game's lists of parties and sets -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Finset Common Rime.Mldsa87.Encoding Rust
variable {G : Setting} {n : ℕ}

/-- The set whose members are the set bits of a number. -/
def bitsOf (n m : ℕ) : Finset (Fin n) := univ.filter (m.testBit ·)
/-- The place of j among the members of S. -/
abbrev rank (S : Finset (Fin n)) (j : Fin n) : ℕ := #(S.filter (· < j))

/-! ## Sets as integers -/
theorem setNo_map (S : Finset (Fin n)) : setNo S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by simp [setNo]
theorem testBit_setNo (S : Finset (Fin n)) (k : ℕ) : (setNo S).testBit k = true ↔ ∃ h : k < n, ⟨k, h⟩ ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, setNo_map, Finset.toFinset_bitIndices_sum_two_pow]
  simp only [mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨a.2, ha⟩, fun ⟨h, hs⟩ => ⟨_, hs, rfl⟩⟩
theorem setNo_lt (S : Finset (Fin n)) : setNo S < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [← Bool.not_eq_true, testBit_setNo]; rintro ⟨h, -⟩; omega
@[simp] theorem mem_bitsOf (m : ℕ) (j : Fin n) : j ∈ bitsOf n m ↔ m.testBit j = true := by simp [bitsOf]
@[simp] theorem bitsOf_setNo (S : Finset (Fin n)) : bitsOf n (setNo S) = S := by ext j; simp [testBit_setNo]
theorem setNo_bitsOf {m : ℕ} (h : m < 2 ^ n) : setNo (bitsOf n m) = m := Nat.eq_of_testBit_eq fun k => by
  rw [Bool.eq_iff_iff, testBit_setNo]
  refine ⟨fun ⟨_, h⟩ => by simpa using h, fun hk => ⟨?_, by simpa using hk⟩⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hk; cases hk
theorem setNo_injective : Function.Injective (setNo : Finset (Fin n) → ℕ) := fun a b h => by
  rw [← bitsOf_setNo a, h, bitsOf_setNo]
@[simp] theorem bitsOf_zero : bitsOf n 0 = ∅ := by ext j; simp
@[simp] theorem mem_listOf (S : Finset (Fin n)) (j : Fin n) : j ∈ listOf S ↔ j ∈ S := by simp [listOf]
theorem listOf_nodup (S : Finset (Fin n)) : (listOf S).Nodup := (List.nodup_finRange n).filter _
@[simp] theorem listOf_length (S : Finset (Fin n)) : (listOf S).length = #S := by
  rw [← List.toFinset_card_of_nodup (listOf_nodup S)]; congr 1; ext j; simp
theorem rank_lt {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : rank S j < #S :=
  card_lt_card ⟨filter_subset _ _, fun c => by simpa using c h⟩
theorem listOf_sorted (S : Finset (Fin n)) : (listOf S).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
theorem rank_listOf {S : Finset (Fin n)} {m : ℕ} {j : Fin n} (h : (listOf S)[m]? = some j) : j ∈ S ∧ rank S j = m := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨(mem_listOf ..).1 (List.getElem_mem hm), ?_⟩
  have hs := List.pairwise_iff_getElem.1 (listOf_sorted S)
  have : S.filter (· < (listOf S)[m]) = ((listOf S).take m).toFinset := by
    ext k
    simp only [mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hk, lt⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hk)
      refine ⟨a, lt_min ?_ ha, rfl⟩
      by_contra c
      rcases (not_lt.1 c).lt_or_eq with c | c
      · exact lt_asymm lt (hs _ _ hm ha c)
      · subst c; exact lt_irrefl _ lt
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(mem_listOf ..).1 (List.getElem_mem _), hs _ _ _ hm (lt_min_iff.1 ha).1⟩
  rw [rank, this, List.toFinset_card_of_nodup ((listOf_nodup S).sublist (List.take_sublist ..)), List.length_take, min_eq_left hm.le]
theorem listOf_rank {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : (listOf S)[rank S j]? = some j := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 h)
  rw [(rank_listOf (List.getElem?_eq_getElem ha)).2, List.getElem?_eq_getElem ha]
theorem flatMap_filter {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, (l.flatMap fun a => if p a then f a else []) = (l.filter p).flatMap f
  | [] => rfl
  | a :: l => by by_cases h : p a <;> simp [h, flatMap_filter p f l]
theorem listOf_ranks (S : Finset (Fin n)) : (listOf S).map (rank S) = List.range #S :=
  List.ext_getElem (by simp) fun k k1 k2 => by
    simp [(rank_listOf (List.getElem?_eq_getElem (by simpa using k1))).2]

/-! ## Parties -/
@[simp] theorem mem_above (i j : Party G) : j ∈ above i ↔ i < j := by simp [above]
@[simp] theorem mem_below (i j : Party G) : j ∈ below i ↔ j < i := by simp [below]
@[simp] theorem mem_others (i j : Party G) : j ∈ others i ↔ j ≠ i := by simp [others]
@[simp] theorem mem_parties (j : Party G) : j ∈ parties G := by simp [parties]
@[simp] theorem parties_length : (parties G).length = G.n := by simp [parties]
theorem sorted_ext {α : Type} [LinearOrder α] {l l' : List α} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·))
    (e : ∀ x, x ∈ l ↔ x ∈ l') : l = l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => absurd a (lt_asymm b)) h h'
    ((List.perm_ext_iff_of_nodup (h.imp ne_of_lt) (h'.imp ne_of_lt)).2 e)
theorem nums_sorted (p : Party G → Bool) : (((List.finRange G.n).filter p).map number).Pairwise (· < ·) :=
  List.pairwise_map.2 (((List.pairwise_lt_finRange _).filter _).imp fun h => by simpa [number] using h)
theorem above_nums (i : Party G) : (above i).map number = List.range' (i.val + 2) (G.n - 1 - i.val) :=
  sorted_ext (nums_sorted _) (List.pairwise_lt_range' ..) fun x => by
    simp only [List.mem_map, mem_above, List.mem_range'_1, number]
    exact ⟨by rintro ⟨a, h, rfl⟩; have := a.2; have : i.val < a.val := h; omega,
      fun h => ⟨⟨x - 1, by omega⟩, by show i.val < x - 1; omega, by show x - 1 + 1 = x; omega⟩⟩
theorem below_nums (i : Party G) : (below i).map number = List.range' 1 i.val :=
  sorted_ext (nums_sorted _) (List.pairwise_lt_range' ..) fun x => by
    simp only [List.mem_map, mem_below, List.mem_range'_1, number]
    exact ⟨by rintro ⟨a, h, rfl⟩; have : a.val < i.val := h; omega,
      fun h => ⟨⟨x - 1, by have := i.2; omega⟩, by show x - 1 < i.val; omega, by show x - 1 + 1 = x; omega⟩⟩
theorem others_eq (i : Party G) : others i = below i ++ above i :=
  sorted_ext ((List.pairwise_lt_finRange _).filter _) (List.pairwise_append.2 ⟨(List.pairwise_lt_finRange _).filter _,
    (List.pairwise_lt_finRange _).filter _, fun a ha b hb => ((mem_below ..).1 ha).trans ((mem_above ..).1 hb)⟩) fun x => by
    simp
@[simp] theorem above_length (i : Party G) : (above i).length = G.n - 1 - i.val := by simpa using congrArg List.length (above_nums i)
@[simp] theorem below_length (i : Party G) : (below i).length = i.val := by simpa using congrArg List.length (below_nums i)
@[simp] theorem others_length (i : Party G) : (others i).length = G.n - 1 := by have := i.2; simp [others_eq]; omega
theorem get_of_nums {l : List (Party G)} {k : ℕ} {j : Party G} (h : (l.map number)[k]? = some (number j)) : l[k]? = some j := by
  rw [List.getElem?_map] at h
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  rw [ha, Fin.ext (show a.val = j.val by simpa [number] using e)]
theorem above_get (i j : Party G) (h : i < j) : (above i)[j.val - i.val - 1]? = some j := by
  have : i.val < j.val := h
  have := j.2
  refine get_of_nums ?_
  rw [above_nums, List.getElem?_range' (by omega)]; simp [number]; omega
theorem below_get (i j : Party G) (h : j < i) : (below i)[j.val]? = some j := by
  refine get_of_nums ?_
  rw [below_nums, List.getElem?_range' h]; simp [number]; omega
theorem idxOf_of_get {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup) {k : ℕ} {a : α} (h : l[k]? = some a) :
    l.idxOf a = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hl.idxOf_getElem k hk
theorem above_idxOf (i j : Party G) (h : i < j) : (above i).idxOf j = j.val - i.val - 1 :=
  idxOf_of_get ((List.nodup_finRange _).filter _) (above_get i j h)
theorem others_nodup (i : Party G) : (others i).Nodup := (List.nodup_finRange _).filter _
theorem others_idxOf (i j : Party G) (h : j ≠ i) : (others i).idxOf j = if j < i then j.val else j.val - 1 := by
  refine idxOf_of_get (others_nodup i) ?_
  rw [others_eq]
  split
  · rw [List.getElem?_append_left (by simpa), below_get i j ‹_›]
  · have h' : i < j := lt_of_le_of_ne (not_lt.1 ‹_›) h.symm
    have : i.val < j.val := h'
    rw [List.getElem?_append_right (by simp; omega), below_length, Nat.sub_right_comm, above_get i j h']

/-! ## Sets of t - 1 parties -/
theorem pieceSets_nums : (pieceSets G).map (setNo ·.1) = (List.range (2 ^ G.n)).filter fun m => #(bitsOf G.n m) = G.t - 1 := by
  rw [pieceSets, List.map_filterMap, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun m hm => ?_
  show Option.map _ (if h : #(bitsOf G.n m) = G.t - 1 then some (⟨bitsOf G.n m, h⟩ : PieceSet G) else none) = _
  split <;> simp [Option.guard, *, setNo_bitsOf (List.mem_range.1 hm)]
@[simp] theorem mem_pieceSets (C : PieceSet G) : C ∈ pieceSets G := by
  have : setNo C.1 ∈ (pieceSets G).map (setNo ·.1) := by rw [pieceSets_nums]; simpa using ⟨setNo_lt _, C.2⟩
  obtain ⟨D, hD, e⟩ := List.mem_map.1 this
  rwa [← Subtype.ext (setNo_injective e)]
theorem pieceSets_nodup : (pieceSets G).Nodup := List.Nodup.of_map _ (pieceSets_nums (G := G) ▸ List.nodup_range.filter _)
theorem length_pieceSets_filter (p : PieceSet G → Bool) : ((pieceSets G).filter p).length = #{C : PieceSet G | p C} := by
  rw [← List.toFinset_card_of_nodup (pieceSets_nodup.filter p)]; congr 1; ext C; simp
theorem pieceSets_length : (pieceSets G).length = G.n.choose (G.t - 1) := by
  have := length_pieceSets_filter (G := G) fun _ => true
  simp only [List.filter_true, filter_true, card_univ] at this
  rw [this, Fintype.card_finset_len, Fintype.card_fin]
@[simp] theorem mem_dealtBy (i : Party G) (C : PieceSet G) : C ∈ dealtBy i ↔ dealer C = some i := by simp [dealtBy]
@[simp] theorem mem_held (i : Party G) (C : PieceSet G) : C ∈ held i ↔ i ∉ C.1 := by simp [held]
@[simp] theorem mem_sent (i j : Party G) (C : PieceSet G) : C ∈ sent i j ↔ dealer C = some i ∧ j ∉ C.1 := by simp [sent]
theorem dealtBy_nodup (i : Party G) : (dealtBy i).Nodup := pieceSets_nodup.filter _
theorem held_nodup (i : Party G) : (held i).Nodup := pieceSets_nodup.filter _
theorem sent_nodup (i j : Party G) : (sent i j).Nodup := (dealtBy_nodup i).filter _
theorem dealer_iff (C : PieceSet G) (j : Party G) : dealer C = some j ↔ j ∉ C.1 ∧ ∀ k < j, k ∈ C.1 := by
  rw [dealer, List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq, List.length_finRange, List.getElem_finRange, Fin.cast_mk, decide_not, Bool.not_not,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨j, j.2, rfl, fun k hk => h ⟨k, by omega⟩ hk⟩⟩
  rintro ⟨a, ha, rfl, h⟩ k hk
  exact h k hk
/-- A set that lacks i has i or a lower party as its dealer. -/
theorem dealer_le {i : Party G} {C : PieceSet G} (h : i ∉ C.1) : ∃ j, dealer C = some j ∧ j ≤ i := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, List.mem_finRange i, by simpa using h⟩ :
    ((List.finRange G.n).find? (· ∉ C.1)).isSome)
  exact ⟨j, hj, not_lt.1 fun c => h (((dealer_iff C j).1 hj).2 i c)⟩
theorem dealer_some (h1 : 1 ≤ G.t) (h : G.t ≤ G.n) (C : PieceSet G) : ∃ j, dealer C = some j := by
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C.1) (t := univ) (by rw [C.2]; simp; omega)
  exact (dealer_le hi).imp fun _ h => h.1
theorem held_length (i : Party G) : (held i).length = (G.n - 1).choose (G.t - 1) := by
  have : (univ.filter fun C : PieceSet G => decide (i ∉ C.1) = true).map (Function.Embedding.subtype _) =
      powersetCard (G.t - 1) (univ.erase i) := by
    ext C
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, mem_powersetCard, subset_erase, subset_univ,
      decide_eq_true_eq]
    exact ⟨by rintro ⟨D, h, rfl⟩; exact ⟨h, D.2⟩, fun h => ⟨⟨C, h.2⟩, h.1, rfl⟩⟩
  rw [held, length_pieceSets_filter, ← card_map, this, card_powersetCard]; simp
/-- The sets that i deals, then those that each lower party sends to i, are the sets that i holds, each once. -/
theorem dealt_nodup (i : Party G) : (dealtBy i ++ (below i).flatMap (sent · i)).Nodup := by
  refine List.nodup_append.2 ⟨dealtBy_nodup i, List.nodup_flatMap.2 ⟨fun j _ => sent_nodup j i, ?_⟩, ?_⟩
  · refine ((List.nodup_finRange _).filter _).imp fun {a b} h C ha hb => h ?_
    simp only [mem_sent] at ha hb
    exact Option.some.inj (ha.1.symm.trans hb.1)
  · rintro C hC _ hD rfl
    simp only [List.mem_flatMap, mem_below, mem_sent, mem_dealtBy] at hC hD
    obtain ⟨j, hj, e, -⟩ := hD
    exact hj.ne (Option.some.inj (e.symm.trans hC))
theorem mem_dealt (i : Party G) (C : PieceSet G) : C ∈ dealtBy i ++ (below i).flatMap (sent · i) ↔ i ∉ C.1 := by
  simp only [List.mem_append, List.mem_flatMap, mem_below, mem_sent, mem_dealtBy]
  refine ⟨fun h => h.elim (fun h => ((dealer_iff ..).1 h).1) fun ⟨_, _, _, h⟩ => h, fun h => ?_⟩
  obtain ⟨j, hj, le⟩ := dealer_le h
  exact le.eq_or_lt.imp (fun e => by rw [← e]; exact hj) fun lt => ⟨j, lt, hj, h⟩
theorem sum_pieceSets {M : Type} [AddCommMonoid M] (f : PieceSet G → M) : ∑ C, f C = ((pieceSets G).map f).sum := by
  classical
  rw [← List.sum_toFinset f pieceSets_nodup]; congr 1; ext C; simp
theorem sum_held {M : Type} [AddCommMonoid M] (i : Party G) (f : PieceSet G → M) (h : ∀ C : PieceSet G, i ∈ C.1 → f C = 0) :
    ∑ C, f C = ((held i).map f).sum := by
  classical
  rw [← List.sum_toFinset f (held_nodup i)]
  exact (sum_subset (subset_univ _) fun C _ hC => h C (by simpa using hC)).symm
theorem dealtBy_le (i : Party G) : (dealtBy i).length ≤ (held i).length :=
  ((dealtBy_nodup i).subperm fun C h => (mem_held ..).2 ((dealer_iff ..).1 ((mem_dealtBy ..).1 h)).1).length_le
theorem sent_le (i j : Party G) : (sent i j).length ≤ (dealtBy i).length := List.length_filter_le ..
theorem held_le (i : Party G) : (held i).length ≤ (pieceSets G).length := List.length_filter_le ..
theorem secretLength_le (i : Party G) : secretLength i ≤ G.width := by
  have := held_le i; have := i.2
  unfold secretLength Setting.width; split <;> omega
theorem choose_le {a : ℕ} (k : ℕ) (h : a ≤ 8) : a.choose k ≤ 70 ∧ (a ≤ 7 → a.choose k ≤ 35) := by
  have := Nat.choose_le_middle k a
  interval_cases a <;> simp_all [Nat.choose] <;> omega
theorem pieceSets_le (h : G.n ≤ 8) : (pieceSets G).length ≤ 70 := pieceSets_length (G := G) ▸ (choose_le _ h).1
theorem held_le_six (h : G.n ≤ 8) (i : Party G) : (held i).length ≤ 35 := held_length i ▸ (choose_le _ (by omega)).2 (by omega)
end Rime.Mldsa87.MaskedForm.Tie
