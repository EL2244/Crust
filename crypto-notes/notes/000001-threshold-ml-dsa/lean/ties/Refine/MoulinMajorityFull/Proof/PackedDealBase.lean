import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.PackedSums
import Refine.MoulinMajorityFull.Proof.PackedSumsNat2
import Rust.MoulinMajorityFull.Funs.PackedDeal
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
theorem pk_values_spec (n : Usize) : wire.Vector.values n ⦃ v => VecIs v (false, n.val) ⦄ := by
  unfold wire.Vector.values
  exact spec_bind fpLaws.modulus fun m hm => (spec_ok _).2 ⟨rfl, by rw [Bits.bits_p]; rfl, hm⟩
omit X in
theorem pk_values_q_spec (n : Usize) : wire.Vector.values_q n ⦃ v => VecIs v (true, n.val) ⦄ := by
  unfold wire.Vector.values_q
  exact spec_bind fqLaws.modulus fun m hm => (spec_ok _).2 ⟨rfl, by rw [Bits.bits_q]; rfl, hm⟩

omit X in
theorem sPts_place {i : Party G} (hi : i ∈ t.parties) : (sPts t).idxOf (G.point i) < (sPts t).length ∧
    (sPts t).getD ((sPts t).idxOf (G.point i)) 0 = G.point i := by
  have hmem : G.point i ∈ sPts t := List.mem_map.2 ⟨i, by simp [holders, hi], rfl⟩
  have ha := List.idxOf_lt_length_of_mem hmem
  exact ⟨ha, by rw [List.getD_eq_getElem _ _ ha, List.getElem_idxOf]⟩

omit X in
theorem pk_to_vec_u8 (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun x _ => rfl)
  rw [e]; exact (spec_ok _).2 rfl

omit X in
@[step] theorem deal_per_spec (count width : Usize) (hw : 0 < width.val) :
    packed.deal.per count width ⦃ r => r.val = ceilDiv count.val width.val ⦄ := by
  unfold packed.deal.per; exact Check.div_ceil_spec count width hw

omit X in
theorem gotAt_two_off {b : Bool} {j : Party G} (hj : j ∉ holders t b) (q : Bool) (c : ℕ) : gotAt t j 2 (b, q, c) = [] := by
  unfold gotAt
  simp only [if_true]
  rw [List.filter_eq_nil_iff]
  intro g _ h
  exact hj (List.mem_rotate.1 (List.mem_of_mem_take (of_decide_eq_true h)))

omit X in
theorem openD_count (ht : Ok t) (b : Bool) {j : Party G} (hj : j ∈ t.parties) (q : Bool) (c : ℕ) :
    ((openD ((holders t b).map G.point) (degree t b) (dealingsN (Packed.width t) c) (G.point j)).map
      (servedN (Packed.width t) c)).sum = (gotAt t j 2 (b, q, c)).length := by
  by_cases hm : j ∈ holders t b
  · have hpm : G.point j ∈ (holders t b).map G.point := List.mem_map.2 ⟨j, hm, rfl⟩
    set p := ((holders t b).map G.point).idxOf (G.point j) with hp
    have hpl : p < ((holders t b).map G.point).length := List.idxOf_lt_length_of_mem hpm
    rw [List.length_map] at hpl
    have hget : (holders t b)[p] = j := by
      have e : ((holders t b).map G.point)[p]'(by rw [List.length_map]; exact hpl) = G.point j := List.getElem_idxOf _
      rw [List.getElem_map] at e
      exact point_injOn_old ht (seats_sub b (List.mem_toFinset.2 (List.getElem_mem _))) hj e
    unfold openD
    rw [if_pos hpm, List.length_map, ← hp]
    have := sums_count ht b hpl q c
    rw [hget] at this
    exact this
  · have hpm : G.point j ∉ (holders t b).map G.point := by
      intro h
      obtain ⟨j', hj', e⟩ := List.mem_map.1 h
      exact hm (point_injOn_old ht (seats_sub b (List.mem_toFinset.2 hj')) hj e ▸ hj')
    unfold openD
    rw [if_neg hpm, gotAt_two_off hm]
    rfl

omit X in
theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem_left t a ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

omit X in
theorem toldAt_len_le (ht : Ok t) (i : Party G) (x : Bool × Bool × ℕ) :
    (toldAt t i x).length ≤ 128 * ceilDiv x.2.2 (Packed.width t) := by
  unfold toldAt
  rw [List.length_flatMap]
  have hl : (holders t x.1).length ≤ 128 := by
    rw [seats_length]; have := (seat_counts ht); split_ifs <;> omega
  calc ((holders t x.1).map fun j => (((List.range (ceilDiv x.2.2 (Packed.width t))).filter
          (j ∈ toldParties t x.1 i ·)).map (j, ·)).length).sum
      ≤ ((holders t x.1).map fun _ => ceilDiv x.2.2 (Packed.width t)).sum := by
        apply List.sum_le_sum; intro j _; simp only [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    _ = (holders t x.1).length * ceilDiv x.2.2 (Packed.width t) := by simp
    _ ≤ 128 * ceilDiv x.2.2 (Packed.width t) := Nat.mul_le_mul_right _ hl

end Refine.MoulinMajorityFull.Packed
