import Aggregate.Outer.Proof.Entries.Cover
import Aggregate.Outer.Statement.Indices

open Finset
open Aggregate.Iop.Entries (Bytes Entry Call listed gives largest enum_list listed_subset)
open scoped Classical

namespace Aggregate.Iop.Mod.Indices

namespace Class
variable {s : Class} {n t o i : ℕ}

theorem pow_ge (h : s.Holds n) : 128 ≤ 2 ^ s.ln :=
  calc 128 = 2 ^ 7 := by norm_num
    _ ≤ 2 ^ s.ln := Nat.pow_le_pow_right (by norm_num) h.1

theorem H_le : s.H ≤ 2 ^ s.ln := by
  unfold H
  split_ifs
  · exact Nat.sub_le _ _
  · exact le_rfl

theorem H_pos (h : s.Holds n) : 0 < s.H := by
  have := pow_ge h; unfold H; split_ifs <;> omega

theorem H'_pos (h : s.Holds n) : 0 < s.H' := by have := pow_ge h; unfold H'; omega

theorem H_le_two (h : s.Holds n) : s.H ≤ 2 * s.H' := by
  have := pow_ge h; have := H_le (s := s); unfold H'; omega

theorem offset_lt (h : s.Holds n) (i : ℕ) : s.offset i < s.H := Nat.mod_lt _ (H_pos h)

theorem index_shard_offset (i : ℕ) : s.index (s.shard i) (s.offset i) = i := Nat.div_add_mod i s.H

theorem shard_index (ho : o < s.H) : s.shard (s.index t o) = t := by
  unfold shard index
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho, add_zero]

theorem offset_index (ho : o < s.H) : s.offset (s.index t o) = o := by
  unfold offset index
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

theorem lt_indices : o < s.keysIn n t ↔ o < s.H ∧ s.index t o < n := by
  unfold keysIn index; omega

theorem shard_lt (h : s.Holds n) (hi : i < n) : s.shard i < s.shards := by
  unfold shard
  rw [Nat.div_lt_iff_lt_mul (H_pos h), mul_comm]
  exact hi.trans_le h.2.2

theorem offset_lt_indices (h : s.Holds n) (hi : i < n) : s.offset i < s.keysIn n (s.shard i) :=
  lt_indices.2 ⟨offset_lt h i, by rwa [index_shard_offset]⟩

theorem pow_lc (h : s.Holds n) : 2 ^ s.lc = 2 ^ s.ln * s.shards := by
  unfold shards
  rw [← pow_add, Nat.add_sub_cancel' h.2.1]

theorem place_div (h : s.Holds n) (i : ℕ) : s.place i / 2 ^ s.ln = s.shard i := by
  unfold place
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ((offset_lt h i).trans_le H_le), add_zero]

theorem place_mod (h : s.Holds n) (i : ℕ) : s.place i % 2 ^ s.ln = s.offset i := by
  unfold place
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ((offset_lt h i).trans_le H_le)]

theorem place_eq_iff (h : s.Holds n) (ho : o < 2 ^ s.ln) :
    s.place i = 2 ^ s.ln * t + o ↔ s.shard i = t ∧ s.offset i = o := by
  constructor
  · intro e
    have h1 := place_div h i
    have h2 := place_mod h i
    rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ho, add_zero] at h1
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt ho] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem place_lt (h : s.Holds n) (hi : i < n) : s.place i < 2 ^ s.lc := by
  have h1 := shard_lt h hi
  have h2 := (offset_lt h i).trans_le H_le
  have h3 : 2 ^ s.ln * (s.shard i + 1) ≤ 2 ^ s.ln * s.shards := Nat.mul_le_mul_left _ h1
  rw [pow_lc h]; unfold place
  rw [mul_add, mul_one] at h3
  omega

theorem place_mono (h : s.Holds n) : StrictMono s.place := by
  intro i j hij
  have hle : s.shard i ≤ s.shard j := Nat.div_le_div_right hij.le
  have hi := index_shard_offset (s := s) i
  have hj := index_shard_offset (s := s) j
  have h2 := (offset_lt h i).trans_le H_le
  unfold place
  rcases hle.eq_or_lt with e | hlt
  · rw [e] at hi ⊢
    unfold index at hi hj
    omega
  · have h3 : 2 ^ s.ln * (s.shard i + 1) ≤ 2 ^ s.ln * s.shard j := Nat.mul_le_mul_left _ hlt
    rw [mul_add, mul_one] at h3
    omega

theorem eight_dvd (h : s.Holds n) : 8 ∣ s.H := by
  have h8 : 8 ∣ 2 ^ s.ln := (pow_dvd_pow 2 (show 3 ≤ s.ln from le_trans (by norm_num) h.1) :)
  unfold H
  split_ifs
  · exact Nat.dvd_sub h8 (by norm_num)
  · exact h8

end Class

theorem class_all : ClassStmt := by
  refine ⟨fun n hn => ?_, by simp [classOf, Class.Holds, Class.H, Class.shards], by decide⟩
  unfold classOf
  split_ifs <;> simp [Class.Holds, Class.H, Class.shards] <;> omega

theorem indices_all : IndicesStmt := by
  intro s S h
  refine ⟨⟨Class.place_mono h, fun i hi => Class.place_lt h hi⟩, Class.eight_dvd h,
    fun t o ho => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨i, hi, e⟩
    obtain ⟨rfl, rfl⟩ := (Class.place_eq_iff h ho).1 e
    exact Class.offset_lt_indices h hi
  · intro hlt
    obtain ⟨h1, h2⟩ := Class.lt_indices.1 hlt
    exact ⟨_, h2, (Class.place_eq_iff h ho).2 ⟨Class.shard_index h1, Class.offset_index h1⟩⟩
  · intro i hi e
    obtain ⟨rfl, rfl⟩ := (Class.place_eq_iff h ho).1 e
    have := Class.offset_lt_indices h hi
    simp only [Class.reg, if_pos this, Class.index_shard_offset, and_self]

namespace Class
variable {s : Class} {n : ℕ} {b : Finset ℕ}

theorem part_le (h : s.Holds n) (b : Finset ℕ) (t : ℕ) : s.part b t ≤ s.H := by
  have : ({i ∈ b | s.shard i = t} : Finset ℕ) ⊆ (range s.H).image (s.index t) := by
    intro i hi
    obtain ⟨_, rfl⟩ := mem_filter.1 hi
    exact mem_image.2 ⟨_, mem_range.2 (offset_lt h i), index_shard_offset i⟩
  exact (card_le_card this).trans (card_image_le.trans (card_range _).le)

theorem exists_counts {ι : Type} (I : Finset ι) (L : ι → Finset ℕ) (hL : ∀ c ∈ I, s.Fit (L c)) :
    ∃ m : ℕ → ℕ, ∑ t ∈ range s.shards, m t ≤ #I ∧
      ∀ t, #{i ∈ I.biUnion L | s.shard i = t} ≤ m t * s.H' := by
  have : ∀ c, ∃ t, c ∈ I → ∀ i ∈ L c, s.shard i = t := fun c => by
    by_cases hc : c ∈ I
    · obtain ⟨t, ht⟩ := (hL c hc).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose σ hσ using this
  refine ⟨fun t => #{c ∈ I | σ c = t}, ?_, fun t => ?_⟩
  · rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  · refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul _ L _
      fun c hc => (hL c (mem_filter.1 hc).1).1)
    intro i hi
    obtain ⟨hu, e⟩ := mem_filter.1 hi
    obtain ⟨c, hc, hic⟩ := mem_biUnion.1 hu
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨hc, (hσ c hc i hic).symm.trans e⟩, hic⟩

theorem need_le (h : s.Holds n) {ι : Type} (I : Finset ι) (L : ι → Finset ℕ)
    (hL : ∀ c ∈ I, s.Fit (L c)) (hb : b ⊆ I.biUnion L) : s.need b ≤ #I := by
  obtain ⟨m, h1, h2⟩ := exists_counts I L hL
  refine le_trans (sum_le_sum fun t _ => ?_) h1
  rw [ceilDiv_le_iff_le_mul (H'_pos h), mul_comm]
  exact (card_le_card (filter_subset_filter _ hb)).trans (h2 t)

theorem held_le (h : s.Holds n) (hb : b ⊆ range n) {k : ℕ} (L : Fin k → Finset ℕ)
    (hL : ∀ c, s.Fit (L c)) :
    #(b ∩ univ.biUnion L) ≤ largest k (range s.shards ×ˢ univ) (s.entry b) := by
  obtain ⟨m, h1, h2⟩ := exists_counts univ L fun c _ => hL c
  rw [card_univ, Fintype.card_fin] at h1
  let J : Finset (ℕ × Bool) := {x ∈ range s.shards ×ˢ univ | (if x.2 then 2 else 1) ≤ m x.1}
  have hJ : #J ≤ k := by
    refine le_trans ?_ h1
    rw [card_filter, sum_product]
    refine sum_le_sum fun t _ => ?_
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  refine le_trans ?_ (le_sup (f := fun J => ∑ x ∈ J, s.entry b x)
    (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hJ⟩))
  rw [card_eq_sum_card_fiberwise (f := s.shard) (t := range s.shards)
    fun i hi => mem_coe.2 (mem_range.2 (shard_lt h (mem_range.1 (hb (mem_inter.1 hi).1))))]
  rw [sum_filter, sum_product]
  refine sum_le_sum fun t _ => ?_
  have a1 : #{i ∈ b ∩ univ.biUnion L | s.shard i = t} ≤ s.part b t :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  have a2 : #{i ∈ b ∩ univ.biUnion L | s.shard i = t} ≤ m t * s.H' :=
    (card_le_card (filter_subset_filter _ inter_subset_right)).trans (h2 t)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, entry]
  rcases Nat.lt_trichotomy (m t) 1 with h0 | h0 | h0
  · have : m t = 0 := by omega
    rw [this] at a2
    omega
  · rw [h0] at a2 ⊢
    simp only [le_refl, if_true]
    omega
  · rw [if_pos (by omega), if_pos (by omega)]
    omega

theorem exists_pieces (h : s.Holds n) (b : Finset ℕ) : ∃ piece : ℕ × Bool → Finset ℕ,
    (∀ x, #(piece x) = s.entry b x ∧ s.Fit (piece x) ∧ piece x ⊆ b) ∧
      (∀ x y, x ≠ y → Disjoint (piece x) (piece y)) ∧ ∀ i ∈ b, ∃ β, i ∈ piece (s.shard i, β) := by
  have : ∀ t, ∃ A ⊆ ({i ∈ b | s.shard i = t} : Finset ℕ), #A = min (s.part b t) s.H' :=
    fun t => exists_subset_card_eq (min_le_left _ _)
  choose A hA hc using this
  let piece : ℕ × Bool → Finset ℕ := fun x =>
    if x.2 then {i ∈ b | s.shard i = x.1} \ A x.1 else A x.1
  have hsub : ∀ x, piece x ⊆ {i ∈ b | s.shard i = x.1} := by
    rintro ⟨t, _ | _⟩
    · exact hA t
    · exact sdiff_subset
  have hcard : ∀ x, #(piece x) = s.entry b x := by
    rintro ⟨t, _ | _⟩
    · exact hc t
    · change #({i ∈ b | s.shard i = t} \ A t) = s.part b t - s.H'
      rw [card_sdiff_of_subset (hA t), hc t]
      unfold part
      omega
  refine ⟨piece, fun x => ⟨hcard x, ⟨?_, x.1, fun i hi => (mem_filter.1 (hsub x hi)).2⟩,
    (hsub x).trans (filter_subset _ _)⟩, ?_, fun i hi => ?_⟩
  · have := part_le h b x.1
    have := H_le_two h
    rw [hcard, entry]
    split_ifs <;> omega
  · rintro ⟨t, β⟩ ⟨t', β'⟩ hne
    rw [disjoint_left]
    intro i hi hi'
    have e : t = t' := (mem_filter.1 (hsub _ hi)).2.symm.trans (mem_filter.1 (hsub _ hi')).2
    subst e
    cases β <;> cases β'
    · exact hne rfl
    · exact (mem_sdiff.1 hi').2 hi
    · exact (mem_sdiff.1 hi).2 hi'
    · exact hne rfl
  · by_cases hi' : i ∈ A (s.shard i)
    · exact ⟨false, hi'⟩
    · exact ⟨true, mem_sdiff.2 ⟨mem_filter.2 ⟨hi, rfl⟩, hi'⟩⟩

theorem exists_leaves (h : s.Holds n) (hb : b ⊆ range n) : ∃ l : List (Finset ℕ),
    l.length = s.need b ∧ (∀ L ∈ l, s.Fit L ∧ L.Nonempty ∧ L ⊆ b) ∧ ∀ i ∈ b, ∃ L ∈ l, i ∈ L := by
  obtain ⟨piece, h1, -, h3⟩ := exists_pieces h b
  let J : Finset (ℕ × Bool) := {x ∈ range s.shards ×ˢ univ | 0 < s.entry b x}
  refine ⟨J.toList.map piece, ?_, fun L hL => ?_, fun i hi => ?_⟩
  · rw [List.length_map, length_toList, card_filter, sum_product]
    refine sum_congr rfl fun t _ => ?_
    have a1 := part_le h b t
    have a2 := H_le_two h
    have a3 := H'_pos h
    simp only [Fintype.sum_bool, entry, if_true, Bool.false_eq_true, if_false]
    rw [Nat.ceilDiv_eq_add_pred_div]
    symm
    split_ifs
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · omega
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hL
    have := (mem_filter.1 (mem_toList.1 hx)).2
    exact ⟨(h1 x).2.1, card_pos.1 (by rwa [(h1 x).1]), (h1 x).2.2⟩
  · obtain ⟨β, hβ⟩ := h3 i hi
    refine ⟨_, List.mem_map.2 ⟨(s.shard i, β), mem_toList.2 (mem_filter.2 ⟨?_, ?_⟩), rfl⟩, hβ⟩
    · exact mem_product.2 ⟨mem_range.2 (shard_lt h (mem_range.1 (hb hi))), mem_univ _⟩
    · rw [← (h1 _).1]; exact card_pos.2 ⟨i, hβ⟩

theorem fit_empty : s.Fit ∅ := ⟨by simp, 0, by simp⟩

end Class

theorem cover_set (s : Class) (n k : ℕ) (b : Finset ℕ) (h : s.Holds n) (hb : b ⊆ range n) :
    IsGreatest {m | ∃ L : Fin k → Finset ℕ, (∀ c, s.Fit (L c)) ∧ m = #(b ∩ univ.biUnion L)}
      (largest k (range s.shards ×ˢ univ) (s.entry b)) ∧
    ((∃ L : Fin k → Finset ℕ, (∀ c, s.Fit (L c)) ∧ b ⊆ univ.biUnion L) ↔ s.need b ≤ k) ∧
    (b.Nonempty → s.need b ≤ k → ∃ L : Fin k → Finset ℕ,
      (∀ c, s.Fit (L c) ∧ (L c).Nonempty) ∧ univ.biUnion L = b) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun hk => ?_⟩, fun hne hk => ?_⟩
  · obtain ⟨piece, h1, h2, -⟩ := Class.exists_pieces h b
    obtain ⟨J, hJ, hs⟩ := exists_mem_eq_sup
      ({J ∈ (range s.shards ×ˢ (univ : Finset Bool)).powerset | #J ≤ k}) ⟨∅, by simp⟩
      fun J => ∑ x ∈ J, s.entry b x
    obtain ⟨e1, e2⟩ := enum_list (J.toList.map piece) (k := k)
      (by simpa using (mem_filter.1 hJ).2) ∅
    have fit : ∀ c : Fin k, s.Fit ((J.toList.map piece).getD c ∅) := fun c => by
      rcases e2 c with hc | hc
      · obtain ⟨x, _, hx⟩ := List.mem_map.1 hc
        rw [← hx]; exact (h1 x).2.1
      · rw [hc]; exact Class.fit_empty
    refine ⟨_, fit, le_antisymm ?_ (Class.held_le h hb _ fit)⟩
    unfold largest
    rw [hs, ← sum_congr rfl fun x _ => (h1 x).1, ← card_biUnion fun x _ y _ hxy => h2 x y hxy]
    refine card_le_card fun i hi => ?_
    obtain ⟨x, hx, hix⟩ := mem_biUnion.1 hi
    obtain ⟨c, hc, e⟩ := e1 _ (List.mem_map.2 ⟨x, mem_toList.2 hx, rfl⟩)
    exact mem_inter.2 ⟨(h1 x).2.2 hix, mem_biUnion.2 ⟨⟨c, hc⟩, mem_univ _, by rw [e]; exact hix⟩⟩
  · rintro m ⟨L, hL, rfl⟩
    exact Class.held_le h hb L hL
  · rintro ⟨L, hL, hsub⟩
    simpa using Class.need_le h univ L (fun c _ => hL c) hsub
  · obtain ⟨l, h1, h2, h3⟩ := Class.exists_leaves h hb
    obtain ⟨e1, e2⟩ := enum_list l (k := k) (by omega) ∅
    refine ⟨fun c => l.getD c ∅, fun c => ?_, fun i hi => ?_⟩
    · rcases e2 c with hc | hc
      · exact (h2 _ hc).1
      · beta_reduce; rw [hc]; exact Class.fit_empty
    · obtain ⟨L, hL, hiL⟩ := h3 i hi
      obtain ⟨c, hc, e⟩ := e1 L hL
      exact mem_biUnion.2 ⟨⟨c, hc⟩, mem_univ _, by rw [e]; exact hiL⟩
  · obtain ⟨l, h1, h2, h3⟩ := Class.exists_leaves h hb
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨d, hd, -⟩ := h3 i₀ hi₀
    obtain ⟨e1, e2⟩ := enum_list l (k := k) (by omega) d
    have mem : ∀ c, l.getD c d ∈ l := fun c => (e2 c).elim id fun e => by rw [e]; exact hd
    refine ⟨fun c => l.getD c d, fun c => ⟨(h2 _ (mem c)).1, (h2 _ (mem c)).2.1⟩,
      Subset.antisymm (biUnion_subset.2 fun c _ => (h2 _ (mem c)).2.2) fun i hi => ?_⟩
    obtain ⟨L, hL, hiL⟩ := h3 i hi
    obtain ⟨c, hc, e⟩ := e1 L hL
    exact mem_biUnion.2 ⟨⟨c, hc⟩, mem_univ _, by rw [e]; exact hiL⟩

theorem cover_fits (n : ℕ) (hn : n ≤ 16128) (b : Finset ℕ) :
    (classOf n).need b ≤ if n ≤ 1024 then 2 else 4 := by
  have h := (class_all.1 n hn).1
  have hp := Class.part_le h b
  have one : ∀ m, (classOf n).H ≤ (classOf n).H' * m →
      (classOf n).need b ≤ (classOf n).shards * m := fun m hm => by
    refine le_trans (sum_le_card_nsmul _ _ m fun t _ => ?_) (by simp)
    rw [ceilDiv_le_iff_le_mul (Class.H'_pos h)]
    exact (hp t).trans hm
  split_ifs with h1
  · refine (one 2 (by have := Class.H_le_two h; omega)).trans ?_
    unfold classOf
    rw [if_pos h1]
    split_ifs <;> decide
  · have e : classOf n = ⟨14, 12⟩ := by unfold classOf; rw [if_neg (by omega), if_neg h1]
    refine (one 1 ?_).trans ?_ <;> rw [e] <;> decide

theorem exists_entry {s : Class} {n : ℕ} (h : s.Holds n) {L : Finset ℕ} (hL : s.Fit L)
    (hne : L.Nonempty) (hn : L ⊆ range n) (r : ℕ) :
    ∃ e : Entry, e.r = r ∧ s.Step4 n e ∧ s.named e = L := by
  obtain ⟨hc, t, ht⟩ := hL
  have lt : ∀ o ∈ L.image s.offset, o < s.keysIn n t := fun o ho => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ho
    rw [← ht i hi]
    exact Class.offset_lt_indices h (mem_range.1 (hn hi))
  refine ⟨⟨t, r, L.image s.offset⟩, rfl, ⟨?_, lt, hne.image _, card_image_le.trans hc⟩, ?_⟩
  · obtain ⟨o, ho⟩ := hne.image s.offset
    exact (Nat.zero_le _).trans_lt (lt o ho)
  · unfold Class.named
    rw [image_image]
    refine (image_congr (g := id) fun i hi => ?_).trans image_id
    have := Class.index_shard_offset (s := s) i
    rwa [ht i hi] at this

theorem cover_pairLists (s : Class) (n k : ℕ) (pairLists : List (List (ℕ × Bytes))) (h : s.Holds n)
    (hO : (Call.each pairLists).Ok n) :
    (∃ es : ℕ → Entry, (∀ c < k, s.Step4 n (es c)) ∧ s.Step5 k es (.each pairLists)) ↔
      ∑ r ∈ range pairLists.length, s.need (listed (pairLists.getD r [])) ≤ k := by
  constructor
  · rintro ⟨es, h4, h5, h6⟩
    have : ∑ r ∈ range pairLists.length, #{c ∈ range k | (es c).r = r} ≤ k := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le _ _).trans (card_range k).le
    refine le_trans (sum_le_sum fun r hr => ?_) this
    refine Class.need_le h _ (fun c => s.named (es c)) (fun c hc => ?_)
      (h6 r (mem_range.1 hr)).le
    obtain ⟨-, a, -, b⟩ := h4 c (mem_range.1 (mem_filter.1 hc).1)
    refine ⟨card_image_le.trans b, (es c).t, fun i hi => ?_⟩
    obtain ⟨o, ho, rfl⟩ := mem_image.1 hi
    exact Class.shard_index (Class.lt_indices.1 (a o ho)).1
  · intro hk
    have build : ∀ m ≤ pairLists.length, ∃ E : List Entry,
        E.length = ∑ r ∈ range m, s.need (listed (pairLists.getD r [])) ∧
        (∀ e ∈ E, s.Step4 n e ∧ e.r < m ∧ s.named e ⊆ listed (pairLists.getD e.r [])) ∧
        ∀ r < m, ∀ j ∈ listed (pairLists.getD r []), ∃ e ∈ E, e.r = r ∧ j ∈ s.named e := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], by simp, by simp, by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨E, a1, a2, a3⟩ := ih (by omega)
        have hsub := (listed_subset hO (show m < pairLists.length by omega)).1
        obtain ⟨l, b1, b2, b3⟩ := Class.exists_leaves h hsub
        have : ∀ L, ∃ e : Entry, L ∈ l → e.r = m ∧ s.Step4 n e ∧ s.named e = L := fun L => by
          by_cases hL : L ∈ l
          · obtain ⟨e, he⟩ := exists_entry h (b2 L hL).1 (b2 L hL).2.1 ((b2 L hL).2.2.trans hsub) m
            exact ⟨e, fun _ => he⟩
          · exact ⟨⟨0, 0, ∅⟩, fun h' => absurd h' hL⟩
        choose g hg using this
        refine ⟨E ++ l.map g, by rw [List.length_append, List.length_map, sum_range_succ, a1, b1],
          fun e he => ?_, fun r hr j hj => ?_⟩
        · rcases List.mem_append.1 he with he | he
          · exact ⟨(a2 e he).1, by have := (a2 e he).2.1; omega, (a2 e he).2.2⟩
          · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 he
            obtain ⟨c1, c2, c3⟩ := hg L hL
            exact ⟨c2, by omega, by rw [c1, c3]; exact (b2 L hL).2.2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
          · obtain ⟨e, he, hj⟩ := a3 r hr j hj
            exact ⟨e, List.mem_append_left _ he, hj⟩
          · obtain ⟨L, hL, hjL⟩ := b3 j hj
            obtain ⟨c1, -, c3⟩ := hg L hL
            exact ⟨g L, List.mem_append_right _ (List.mem_map_of_mem hL), c1, by rwa [c3]⟩
    obtain ⟨E, a1, a2, a3⟩ := build _ le_rfl
    have h0 : 0 < pairLists.length := hO.1
    obtain ⟨j₀, hj₀⟩ := (listed_subset hO h0).2
    obtain ⟨d, hd, -⟩ := a3 0 h0 j₀ hj₀
    obtain ⟨e1, e2⟩ := enum_list E (k := k) (by omega) d
    have mem : ∀ c, E.getD c d ∈ E := fun c => (e2 c).elim id fun e => by rw [e]; exact hd
    refine ⟨fun c => E.getD c d, fun c _ => (a2 _ (mem c)).1, fun c _ => (a2 _ (mem c)).2.1,
      fun r hr => Subset.antisymm (fun j hj => ?_) (biUnion_subset.2 fun c hc => ?_)⟩
    · obtain ⟨e, he, hr', hje⟩ := a3 r hr j hj
      obtain ⟨c, hc, ec⟩ := e1 e he
      exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_range.2 hc, by beta_reduce; rw [ec]; exact hr'⟩,
        by beta_reduce; rw [ec]; exact hje⟩
    · have := (a2 _ (mem c)).2.2
      rwa [(mem_filter.1 hc).2] at this

theorem cover_all : CoverStmt :=
  ⟨cover_set, cover_pairLists, fun n hn b _ => cover_fits n hn b⟩

end Aggregate.Iop.Mod.Indices
