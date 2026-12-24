import Refine.MoulinHelped.Proof.Decode.Wit
import Refine.MoulinHelped.Proof.Select.Wit
import MoulinHelped.Witness.Controls.JudgeSearch
open MoulinHelped MoulinHelped.Ablation
/-! # The game's steps in that run -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset

theorem seven_univ : seven.members 0 = univ := eq_univ_of_forall seven_on
theorem pick_first (z : Search seven) : Selector.pick 0 {} z = ({ allowed := [0, 1, 2, 3, 4, 5, 6] }, some [0, 1, 2, 3, 4]) := by
  rw [Judge.pickPlain seven 0 {} z rfl rfl rfl rfl (by simp [seven_univ, Setup.minBatch])]
  simp [seven_univ, Fin.sort_univ, List.finRange_succ, Setup.minBatch]
theorem note_pair : Selector.note 0 ({} : Selector seven) [0, 1, 2, 3, 4] { disputes := [{4, 3}] } = { disputes := [{3, 4}], failed := true } := by
  have : ((seven.members 0).sort (· ≤ ·)).filter (fun i => seven.f 0 < ([{4, 3}] : List (Finset (Party seven))).countP (i ∈ ·)) = [] :=
    List.filter_eq_nil_iff.2 fun i _ h => absurd ((of_decide_eq_true h).trans_le List.countP_le_length) (by decide)
  simp only [Selector.note, List.foldl, List.not_mem_nil, if_false, List.nil_append, this]
  simp [pair_comm]
theorem pick_second (z : Search seven) : Selector.pick 0 { disputes := [{3, 4}], failed := true } z =
    ({ disputes := [{3, 4}], matched := [{3, 4}], failed := true, allowed := [0, 1, 2, 5, 6] }, some [0, 1, 2, 5, 6]) := by
  have e : (univ \ {3, 4} : Finset (Party seven)).sort (· ≤ ·) = [0, 1, 2, 5, 6] := by
    rw [show (univ \ {3, 4} : Finset (Party seven)) = [0, 1, 2, 5, 6].toFinset by decide]
    exact (List.toFinset_sort _ (by decide)).2 (by decide)
  set q : Selector seven := { disputes := [{3, 4}], failed := true } with hq
  have e0 : q.prep 0 = q := by
    unfold Selector.prep; rw [if_neg fun h => h.1 rfl]; rfl
  have e1 : q.outOf 0 z = ∅ := rfl
  have e2 : among q.disputes ∅ = [{3, 4}] := by simp [among, hq]
  have e3 : apart [{3, 4}] = ([{3, 4}] : List (Finset (Party seven))) := by simp [apart]
  have e4 : among [{3, 4}] (({3, 4} : Finset (Party seven)) ∪ ∅) = [] := by simp [among]
  have e5 : q.cand 0 z ∅ 1 = some ([{3, 4}], [0, 1, 2, 5, 6]) := by
    simp only [Selector.cand, e2, e3, List.take, List.foldr, e4]
    rw [Judge.coverNil, if_pos (by simp [places, seven_univ, Setup.minBatch]), Option.map_some, Bound.pairs_nil, seven_univ, ← e]
    simp
  rw [pick_split]
  simp only [e0, e1, e2, e3, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.findSome?_cons, e5]
  rfl
theorem many_nil {α} (f) (l : List (Finset α)) (L : List α) (h : l.length ≤ f) {d : ∀ i x, Decidable (i ∈ x)} :
    L.filter (fun i => f < l.countP fun x => @decide (i ∈ x) (d i x)) = [] :=
  List.filter_eq_nil_iff.2 fun _ _ u => absurd ((of_decide_eq_true u).trans_le List.countP_le_length) (not_lt.2 h)
theorem note_misfit : (Selector.note 0 ({ disputes := [{3, 4}], matched := [{3, 4}], failed := true } : Selector seven) [0, 1, 2, 5, 6]
    { misfit := some (pointsOf oneLie) }).blamed = [0] := by
  rw [note_eq _ _ _ rfl (named := []) (by rw [many_nil _ _ _ (by decide)]; simp) rfl, noteTail]
  simp [judge_pair]
theorem pick_all {P p S} (h : Sound 7 5 2 8 P) (hp : ∀ z, (planner partyAt P).pick 0 z = (p, some (partiesOf partyAt S))) (hS : Indexed 7 S) :
    ∃ k P', select.Selector.pick P (sliceOf allParties) = ok (some k, P') ∧ Sound 7 5 2 8 P' ∧ Given 7 8 P' k ∧ k.parties.val = S ∧
      planner partyAt P' = { p with allowed := [] } := by
  obtain ⟨⟨o, P'⟩, e, h1, h2, ⟨_, -, h3⟩, h4⟩ := spec_imp_exists (plan_meets.pick seven 0 7 5 partyAt 8 P [] (sliceOf allParties) seven_committee h
    (by unfold Indexed; decide))
  rcases h3.all (by rw [seven_univ]; decide) with ⟨b, -⟩ | ⟨-, z, hz⟩
  · exact absurd (h4 b).1 (by omega)
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((hp z).symm.trans hz)
  obtain ⟨k, rfl, e3⟩ := Option.map_eq_some_iff.1 e2.symm
  exact ⟨k, P', e, h1, h2 k rfl, partiesOf_inj seven_committee (h2 k rfl).indexed hS e3, by rw [e1]; rfl⟩

theorem plan_met : PlanMet := by
  have hl {K} : Linked partyAt 7 K (sliceOf allParties) := ⟨by unfold Indexed; decide, fun s hs x => absurd (by revert s; decide) x⟩
  refine ⟨fun i _ => seven_on i, by decide, by decide, hl, ?_⟩
  obtain ⟨P0, e0, s0, p0, -⟩ := spec_imp_exists (plan_meets.new seven partyAt 7#usize 5#usize 2#usize 8#usize (by simp) (by simp) (by simp) (by simp))
  obtain ⟨k1, P1, e1, s1, g1, t1, p1⟩ := pick_all (S := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8]) s0 (fun z => by rw [p0]; exact pick_first z) (by simp [Indexed])
  have st1 := stands_found seven_committee (S := k1.parties.val) (y := ⟨vecOf [], vecOf [(5#u8, 4#u8)], vecOf [], none⟩)
    (by simp [Indexed, vecOf]) (by simp [vecOf]) (by simp [Indexed, vecOf]) (by simp)
  obtain ⟨P2, e2, s2, p2, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P1 [] _ _ _ seven_committee s1 g1.indexed g1.clear st1)
  rw [p1, t1] at p2
  replace p2 := p2.trans note_pair
  obtain ⟨k2, P3, e3, s3, g3, t3, p3⟩ := pick_all (S := oneLie.parties.val) s2 (fun z => by rw [p2]; exact pick_second z) formed_one.indexed
  have st2 := stands_found seven_committee (S := k2.parties.val) (y := ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩)
    (by simp [Indexed, vecOf]) (by simp [vecOf]) (by simp [Indexed, vecOf]) (by rintro _ ⟨⟩; exact ⟨t3.symm, formed_one⟩)
  obtain ⟨P4, e4, s4, p4, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P3 [] _ _ _ seven_committee s3 g3.indexed g3.clear st2)
  rw [p3, t3] at p4
  have f1 : P1.failed = false := congrArg Selector.failed p1
  have f3 : P3.failed = true := congrArg Selector.failed p3
  have life (K) : Lived 0 partyAt 7#usize 5#usize 2#usize {partyAt 1, partyAt 4} K 2 P4 := by
    refine Lived.narrow (Lived.narrow (.start e0) hl e1 g1 st1 ?_ e2) hl e3 g3 st2 (t3 ▸ fair_one (by simp)) e4
    rw [t1]
    refine ⟨⟨fun _ h => (nomatch h), fun e he => ?_, ⟨.nil, fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩, .inr (.inl (List.cons_ne_nil _ _))⟩
    obtain rfl := List.mem_singleton.1 he
    decide
  refine ⟨P0, k1, P1, P2, k2, P3, P4, e0, e1, t1, UScalar.eq_of_val_eq (by simpa [f1] using g1.attempts), e2, ?_, e3,
    alloc.vec.Vec.ext _ _ t3, UScalar.eq_of_val_eq (by simpa [f3] using g3.attempts), e4,
    partiesOf_inj seven_committee s4.named.1 (by simp [Indexed]) ((congrArg Selector.blamed p4).trans note_misfit), life _, life _⟩
  · obtain ⟨⟨a, b⟩, e, x⟩ := List.map_eq_singleton_iff.1 (show pairsOf partyAt P2.pairs.val = [{3, 4}] from congrArg Selector.disputes p2)
    have h : 1 ≤ a.val ∧ a.val < b.val ∧ b.val ≤ 7 := s2.pairs.1 (a, b) (by simp [e])
    have y : ({a.val, b.val} : Finset ℕ) = {4, 5} := seven_committee.image_inj (σ := partyAt)
      (by simp [insert_subset_iff]; omega) (by decide) (by rw [image_insert, image_singleton]; exact x)
    have m1 : 4 ∈ ({a.val, b.val} : Finset ℕ) := by simp [y]
    have m2 : 5 ∈ ({a.val, b.val} : Finset ℕ) := by simp [y]
    simp only [mem_insert, mem_singleton] at m1 m2
    rw [e, UScalar.eq_of_val_eq (show a.val = (4#u8).val by simp; omega), UScalar.eq_of_val_eq (show b.val = (5#u8).val by simp; omega)]
theorem silent_met : SilentMet := lived_one (n := 7#usize) (t := 5#usize) (f := 2#usize) seven_committee rfl (by simp) (by simp)
end Refine.Helped.Plan
