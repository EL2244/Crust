import Refine.MoulinHelped.Proof.Select.WitLife
open MoulinHelped MoulinHelped.Ablation
/-! # Runs with silence, a missing link and a wide set -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset

theorem pick_free (z : Search seven) {p q : Selector seven} {out} {S : List (Party seven)} (h : p.prep 0 = q) (h1 : q.disputes = [])
    (h2 : q.stuck = false) (h3 : q.outOf 0 z = out) (h4 : #out ≤ 2) (h5 : univ \ out = S.toFinset) (h6 : S.Pairwise (· < ·)) :
    p.pick 0 z = ({ q with matched := [], allowed := S }, some (if q.wide then S else S.take 5)) := by
  have e : q.cand 0 z out 0 = some ([], S) := by
    simp only [Selector.cand, h1, among, apart, List.filter_nil, List.foldl_nil, List.take_nil, List.foldr_nil]
    rw [Judge.coverNil, if_pos (by simp [places, seven_univ, Setup.minBatch]; omega), Option.map_some, Bound.pairs_nil, seven_univ]
    simp only [union_empty, h5, List.append_nil, (List.toFinset_sort (· ≤ ·) (h6.imp ne_of_lt)).2 (h6.imp le_of_lt)]
  rw [pick_split]
  simp only [h, h3, h1, among, apart, List.filter_nil, List.foldl_nil, List.length_nil, zero_add, List.range_one, List.reverse_singleton,
    List.findSome?_cons, e]
  simp [Option.filter, h2, Setup.minBatch]
theorem leave_free (z : Search seven) {q : Selector seven} (h : q.disputes = []) : ∀ l out, #(l.toFinset ∪ out) ≤ 2 →
    leave q z (places seven 0) l out = l.toFinset ∪ out
  | [], _, _ => by simp [leave]
  | i :: l, out, h2 => by
    have e : l.toFinset ∪ insert i out = (i :: l).toFinset ∪ out := by simp
    have := card_le_card (show insert i out ⊆ (i :: l).toFinset ∪ out from e ▸ subset_union_right)
    rw [leave, h, show among [] (insert i out) = [] from rfl, Judge.coverNil, if_pos (c := 0 ≤ _) (by simp only [places, seven_univ]; simp [Setup.minBatch]; omega),
      if_pos (Option.isSome_some ..), leave_free z h l _ (e ▸ h2), e]
theorem note_silent (p : Selector seven) (S l) (h : p.disputes = []) : Selector.note 0 p S { silent := l } =
    { p with failed := true, queue := p.queue.filter (· ∉ l) ++ l } := by
  simp [Selector.note, h]

theorem unlinked_met : UnlinkedMet := by
  have hl : Linked partyAt 7 {partyAt 1} (sliceOf [2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]) := ⟨by unfold Indexed; decide, by decide⟩
  obtain ⟨P0, e0, s0, p0, -⟩ := spec_imp_exists (plan_meets.new seven partyAt 7#usize 5#usize 2#usize 8#usize (by simp) (by simp) (by simp) (by simp))
  obtain ⟨⟨o, P1⟩, e1, s1, g1, ⟨a', -, h3⟩, h4⟩ := spec_imp_exists (plan_meets.pick seven 0 7 5 partyAt 8 P0 [] _ seven_committee s0 hl.1)
  let q : Selector seven := { queue := [0], failed := true, allowed := [0, 1, 2, 3, 4, 5, 6] }
  have two (z) : Selector.pick 0 q z = ({ q with allowed := [1, 2, 3, 4, 5, 6] }, some [1, 2, 3, 4, 5]) :=
    pick_free z (q := q) (S := [1, 2, 3, 4, 5, 6]) (by unfold Selector.prep; rw [if_neg fun h => h.1 rfl]; rfl)
      rfl rfl (leave_free z rfl _ _ (by decide)) (by decide) (by decide) (by decide)
  have key : ∃ z, Selector.pick 0 q z = (planner partyAt P1 a', o.map (partiesOf partyAt ·.parties.val)) := by
    rw [p0] at h3
    generalize P1.bounded = b, planner partyAt P1 a' = p, o.map (partiesOf partyAt ·.parties.val) = o' at h3 h4
    cases h3 with
    | stop => exact absurd (h4 rfl).1 (by omega)
    | none z hz => simp [pick_first] at hz
    | some z hz h => rw [pick_first] at hz h; cases hz; exact absurd (h 0 (by decide)) (by decide)
    | again z hz eS _ h =>
      rw [pick_first] at hz h eS; cases hz
      obtain rfl : _ = [0, 1, 2, 3, 4] := eS.trans (by decide)
      rw [note_silent _ _ _ rfl] at h
      rcases h.all (by rw [seven_univ]; decide) with ⟨rfl, -⟩ | ⟨-, z', hz'⟩
      · exact absurd (h4 rfl).1 (by omega)
      · refine ⟨z', Eq.trans (congrArg (Selector.pick 0 · z') ?_) hz'⟩
        congr 1
  obtain ⟨z, hz⟩ := key
  obtain ⟨p1, e⟩ := Prod.mk.inj ((two z).symm.trans hz)
  obtain ⟨k, rfl, t1⟩ := Option.map_eq_some_iff.1 e.symm
  have g := g1 k rfl
  obtain ⟨P2, e2, s2, p2, -⟩ := spec_imp_exists (plan_meets.signed seven partyAt _ _ _ _ P1 [] s1)
  have st := stands_found seven_committee (S := k.parties.val) (y := ⟨vecOf [], vecOf [], vecOf [], none⟩)
    (by simp [Indexed, vecOf]) (by simp [vecOf]) (by simp [Indexed, vecOf]) (by simp)
  obtain ⟨P3, e3, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P2 [] _ _ _ seven_committee s2 g.indexed
    ((after_pick (σ := partyAt) (a := []) plan_meets s1 rfl (.inr e2)).2.1 ▸ g.clear) st)
  exact ⟨hl, P0, k, P1, P2, P3, e0, e1, partiesOf_inj seven_committee g.indexed (by simp [Indexed]) t1,
    partiesOf_inj seven_committee s1.queue.1 (by simp [Indexed]) (congrArg Selector.queue p1).symm, e2, e3,
    .chance (.start e0) hl e1 (.inr e2) st e3⟩

theorem wide_met : WideMet := by
  have hl : Linked partyAt 7 univ (sliceOf allParties) := ⟨by unfold Indexed; decide, fun _ _ _ => mem_univ _⟩
  obtain ⟨c, d0, o0⟩ := one_decodes
  obtain ⟨P0, e0, s0, p0, -⟩ := spec_imp_exists (plan_meets.new seven partyAt 7#usize 5#usize 2#usize 8#usize (by simp) (by simp) (by simp) (by simp))
  obtain ⟨k1, P1, e1, s1, g1, t1, p1⟩ := pick_all (S := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8]) s0
    (fun z => by rw [p0]; exact pick_first z) (by simp [Indexed])
  have st1 := stands_found seven_committee (S := k1.parties.val) (y := ⟨vecOf [], vecOf [], vecOf [4#u8, 5#u8], none⟩)
    (by simp [Indexed, vecOf]) (by simp [vecOf]) (by simp [Indexed, vecOf]) (by simp)
  obtain ⟨P2, e2, s2, p2, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P1 [] _ _ _ seven_committee s1 g1.indexed g1.clear st1)
  rw [p1] at p2
  replace p2 : planner partyAt P2 = { queue := [3, 4], failed := true } := p2.trans (note_silent {} _ [3, 4] rfl)
  have st {k : select.Pick} (t : k.parties.val = oneLie.parties.val) := stands_found seven_committee (S := k.parties.val)
    (y := ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩) (by simp [Indexed, vecOf]) (by simp [vecOf]) (by simp [Indexed, vecOf])
    (by rintro _ ⟨⟩; exact ⟨t.symm, formed_one⟩)
  obtain ⟨k2, P3, e3, s3, g3, t3, p3⟩ := pick_all (p := { queue := [3, 4], failed := true, allowed := [0, 1, 2, 5, 6] }) (S := oneLie.parties.val) s2 (fun z => by
    rw [p2]; exact pick_free z (q := { queue := [3, 4], failed := true }) (S := [0, 1, 2, 5, 6])
      (by unfold Selector.prep; rw [if_neg fun h => h.1 rfl]; rfl) rfl rfl (leave_free z rfl _ _ (by decide)) (by decide) (by decide)
      (by decide)) formed_one.indexed
  obtain ⟨P4, e4, s4, p4, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P3 [] _ _ _ seven_committee s3 g3.indexed g3.clear (st t3))
  rw [p3, t3] at p4
  replace p4 : planner partyAt P4 = { queue := [3, 4], suspects := [0], failed := true } := p4.trans (by
    show Selector.note 0 _ [0, 1, 2, 5, 6] { misfit := some (pointsOf oneLie) } = _
    simp [Selector.note, judge_one, d0, o0])
  obtain ⟨k3, P5, e5, s5, g5, t5, p5⟩ := pick_all (p := { queue := [3, 4], wide := true, failed := true, allowed := [0, 1, 2, 5, 6] }) (S := oneLie.parties.val) s4
    (fun z => by
      rw [p4]; exact pick_free z (q := { queue := [3, 4], wide := true, failed := true }) (S := [0, 1, 2, 5, 6])
        (by unfold Selector.prep; rw [if_pos ⟨by simp, by simp [places, seven_univ, Selector.marked, among, apart, Setup.minBatch]⟩]; rfl) rfl rfl
        (leave_free z rfl _ _ (by decide)) (by decide) (by decide) (by decide)) formed_one.indexed
  obtain ⟨P6, e6, s6, p6, -⟩ := spec_imp_exists (plan_meets.note seven 0 _ _ partyAt _ P5 [] _ _ _ seven_committee s5 g5.indexed g5.clear (st t5))
  rw [p5, t5] at p6
  replace p6 : planner partyAt P6 = { queue := [4], wide := true, failed := true } := p6.trans (by
    show Selector.note 0 _ [0, 1, 2, 5, 6] { misfit := some (pointsOf oneLie) } = _
    simp [Selector.note, judge_one])
  refine ⟨P0, k1, P1, P2, k2, P3, P4, k3, P5, P6, e0, e1, e2, e3, e4,
    partiesOf_inj seven_committee s4.suspects.1 (by simp [Indexed]) (congrArg Selector.suspects p4), e5,
    g5.wide.trans (congrArg Selector.wide p5), e6, partiesOf_inj seven_committee s6.queue.1 (by simp [Indexed]) (congrArg Selector.queue p6),
    Lived.narrow (Lived.narrow (Lived.narrow (.start e0) hl e1 g1 st1 ?_ e2) hl e3 g3 (st t3) (t3 ▸ fair_one (by simp)) e4)
      hl e5 g5 (st t5) (t5 ▸ fair_one (by simp)) e6⟩
  rw [t1]
  exact ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h), by decide, fun _ h => (nomatch h)⟩, .inr (.inr (.inl (List.cons_ne_nil _ _)))⟩
end Refine.Helped.Plan
