import Aggregate.Outer.Proof.Entries.Top
import Aggregate.Outer.Proof.Indices.Cover

open Finset
open Aggregate.Iop.Entries (Bytes Entry Call listed gives largest getElem?_rank lookup_of_rising)
open scoped Classical

namespace Aggregate.Iop.Mod.Indices

theorem gives_msgList (call : Call) (s : Class) (e : Entry) {o : ℕ} (ho : o ∈ e.bm) :
    gives (s.msgList call e) e.bm o = call.message e.r (s.index e.t o) := by
  have hl : (e.bm.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((pairwise_sort e.bm (· ≤ ·)).and (sort_nodup e.bm (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hc : #{o' ∈ e.bm | o' < o} =
      ((e.bm.sort (· ≤ ·)).filter fun x => decide (x < o)).length := by
    rw [card_def, filter_val, ← sort_eq e.bm (· ≤ ·), Multiset.filter_coe, Multiset.coe_card]
  unfold gives Class.msgList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hc, getElem?_rank hl ((mem_sort _).2 ho)]
  rfl

theorem gives_named (call : Call) {s : Class} {n : ℕ} {e : Entry} (h4 : s.Step4 n e) {j : ℕ}
    (hj : j ∈ s.named e) : gives (s.msgList call e) e.bm (s.offset j) = call.message e.r j := by
  obtain ⟨o, ho, rfl⟩ := mem_image.1 hj
  rw [Class.offset_index (Class.lt_indices.1 (h4.2.1 o ho)).1, gives_msgList call s e ho]

theorem inner_all : InnerProofStmt := by
  intro n hn k es call j M s hO h4 h5 hp
  have hH : s.H' ≤ 4032 := by
    have : 2 ^ s.ln ≤ 2 ^ 12 := Nat.pow_le_pow_right two_pos (class_all.1 n hn).2.1
    unfold Class.H'
    omega
  have key : ∀ c < k, j ∈ s.named (es c) → call.message (es c).r j = M → ∃ c < k, ∀ w,
      let y := s.byIndex (es c) (s.msgList call (es c)) w
      j ∈ y.bm ∧ y.msg j = M ∧ #y.bm ≤ 4032 ∧ ∀ i ∈ y.bm, i < n := fun c hc hj hm =>
    ⟨c, hc, fun _ => ⟨hj, (gives_named call (h4 c hc) hj).trans hm, card_image_le.trans ((h4 c hc).2.2.2.trans hH), fun i hi => by
      obtain ⟨o, ho, rfl⟩ := mem_image.1 hi
      exact (Class.lt_indices.1 ((h4 c hc).2.1 o ho)).2⟩⟩
  cases call with
  | one M' =>
    obtain ⟨⟨c, hc, hj⟩, rfl⟩ := hp
    exact key c hc hj rfl
  | each pairLists =>
    obtain ⟨pairList, hs, hj⟩ := hp
    obtain ⟨r, hr, er⟩ := List.getElem_of_mem hs
    have er' : pairLists.getD r [] = pairList := by simp [List.getD_eq_getElem?_getD, hr, er]
    have : j ∈ listed (pairLists.getD r []) := by
      rw [er']
      exact List.mem_toFinset.2 (List.mem_map_of_mem (f := Prod.fst) hj)
    rw [h5.2 r hr] at this
    obtain ⟨c, hc, hjc⟩ := mem_biUnion.1 this
    obtain ⟨hc, hcr⟩ := mem_filter.1 hc
    refine key c (mem_range.1 hc) hjc ?_
    rw [hcr, Call.message, er', lookup_of_rising (hO.2.2 _ hs).2.1 hj]
    rfl

section Rename
variable {sh : Shape} {s : Class} {n : ℕ} {e : Entry} {ce : Trapdoor}

theorem index_inj (s : Class) (t : ℕ) : Function.Injective (s.index t) :=
  fun _ _ h => Nat.add_left_cancel h

theorem star_iff {t o : ℕ} (ho : o < s.H) :
    (s.onShard ce t).star = some o ↔ ce.star = some (s.index t o) := by
  simp only [Class.onShard, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    split_ifs at h with ht
    rw [hj, ← Option.some.inj h, ← ht, Class.index_shard_offset]
  · intro h
    exact ⟨_, h, by rw [if_pos (Class.shard_index ho), Class.offset_index ho]⟩

theorem vals_eq (h4 : s.Step4 n e) (i u : ℕ) :
    vals sh (s.named e) ce i u = vals sh e.bm (s.onShard ce e.t) i u := by
  have lt : ∀ o ∈ e.bm, o < s.H := fun o ho => (Class.lt_indices.1 (h4.2.1 o ho)).1
  have sum : ∀ d τ, noise sh (s.named e) ce d τ i u =
      noise sh e.bm (s.onShard ce e.t) (fun o => d (s.index e.t o)) τ i u := fun d τ => by
    unfold noise Class.named
    rw [sum_image (index_inj s e.t).injOn]
    rfl
  ext y
  constructor
  · rintro ⟨d, τ, hd, hτ, rfl⟩
    exact ⟨_, τ, fun o ho => hd _ (mem_image_of_mem _ ho), hτ, sum d τ⟩
  · rintro ⟨d, τ, hd, hτ, rfl⟩
    refine ⟨fun j => d (s.offset j), τ, fun j hj => ?_, hτ, ?_⟩
    · obtain ⟨o, ho, rfl⟩ := mem_image.1 hj
      show Digits (d (s.offset (s.index e.t o)))
      rw [Class.offset_index (lt o ho)]
      exact hd o ho
    · rw [sum]
      unfold noise
      refine congrArg (· + _ - _) (sum_congr rfl fun o ho => ?_)
      simp only [Class.offset_index (lt o ho)]

end Rename

theorem rename_all : RenameStmt := by
  intro sh eA s S e R w ce _ h4 x y cx
  have lt : ∀ o ∈ e.bm, o < s.H := fun o ho => (Class.lt_indices.1 (h4.2.1 o ho)).1
  have hl : ∀ i u, least sh y.bm ce i u = least sh x.bm cx i u := fun i u =>
    congrArg sInf (vals_eq h4 i u)
  have hw : ∀ i u, width sh y.bm ce i u = width sh x.bm cx i u := fun i u =>
    congrArg₂ (· - ·) (congrArg sSup (vals_eq h4 i u)) (hl i u)
  have hp : ∀ i u, phase sh y.words ce i u = phase sh x.words cx i u := fun _ _ => rfl
  have hm : ∀ o ∈ e.bm, y.msg (s.index e.t o) = x.msg o := fun o ho =>
    congrArg (gives R e.bm) (Class.offset_index (lt o ho))
  have hk : ∀ o ∈ e.bm, (s.reg S e.t).pk o = S.pk (s.index e.t o) := fun o ho => if_pos (h4.2.1 o ho)
  have hM : ∀ o ∈ e.bm, (s.reg S e.t).M o = S.M (s.index e.t o) := fun o ho => if_pos (h4.2.1 o ho)
  have all : ∀ p : ℕ → Prop, (∀ j ∈ y.bm, p j) ↔ ∀ o ∈ e.bm, p (s.index e.t o) := fun p =>
    forall_mem_image
  refine ⟨fun o ho => ⟨?_, hm o ho⟩, ?_, ?_, ?_⟩
  · refine congrArg (sh.s0 + ·) ?_
    show #{j ∈ e.bm.image (s.index e.t) | j < s.index e.t o} = #{j ∈ e.bm | j < o}
    rw [filter_image, card_image_of_injective _ (index_inj s e.t)]
    exact congrArg card (filter_congr fun j _ => Nat.add_lt_add_iff_left)
  · unfold Valid
    rw [all]
    simp only [hw]
    refine and_congr (forall₂_congr fun o ho => ?_) Iff.rfl
    have hs : cx.star = some o ↔ ce.star = some (s.index e.t o) := star_iff (lt o ho)
    simp only [hM o ho, hs]
    exact and_congr (iff_of_true (Class.lt_indices.1 (h4.2.1 o ho)).2 (h4.2.1 o ho)) Iff.rfl
  · unfold Ok InRanges
    simp only [all, hl, hw, hp]
    refine exists_congr fun d => and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact imp_congr_left (forall₂_congr fun o ho => not_congr (star_iff (lt o ho)).symm)
    · exact forall₂_congr fun o ho => by rw [hk o ho, hm o ho, star_iff (lt o ho)]
  · funext i u
    unfold decode shifted
    rw [hl, hp]

theorem index_all : ClassStmt ∧ IndicesStmt ∧ CoverStmt ∧ InnerProofStmt ∧ RenameStmt :=
  ⟨class_all, indices_all, cover_all, inner_all, rename_all⟩

end Aggregate.Iop.Mod.Indices
