import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsB
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def clearOf (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st0 : LSt)
    (F : List (ℕ × ℕ × packed.program.Ends)) (j : ℕ) : List (ℕ × List field.Fp) :=
  (List.range j).filterMap fun i => let x := F.getD i (0, 0, .Receives)
    if x.2.2 = .Bits then some (x.1, (clr.drop (lfold k toS clr rds st0 F i).2.2.2.2.1).take (k * x.2.1)) else none

theorem lfold_cl (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) :
    ∀ j, (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).1 = cl ++ clearOf k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j := by
  intro j
  induction j with
  | zero => simp [lfold, clearOf]
  | succ j ih =>
    have hc : clearOf k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F (j + 1) = clearOf k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j ++
        (let x := F.getD j (0, 0, .Receives)
         if x.2.2 = .Bits then [(x.1, (clr.drop (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.2.2.2.1).take (k * x.2.1))]
         else []) := by
      unfold clearOf; rw [List.range_succ, List.filterMap_append]
      congr 1
      simp only [List.filterMap_cons, List.filterMap_nil]
      split_ifs <;> rfl
    simp only [lfold]
    rw [hc, ← List.append_assoc, ← ih]
    generalize lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j = st
    obtain ⟨a, b, s, w, c, tot, vals, lat⟩ := st
    generalize F.getD j (0, 0, .Receives) = y
    obtain ⟨pl, n, e⟩ := y
    cases e <;> simp [lstep]

theorem good_before_eleven (ht : Ok t) (r : Broadcast G) {e j : ℕ} (h3 : 3 ≤ e) (hen : e < 11) (hj : j < openedIn t e) :
    kindAt t r e j ≠ .Good := by
  rw [kindAt_eq ht r h3 (by omega) hj]
  unfold kindOf; split_ifs <;> first | omega | simp

theorem no_good_before {n : ℕ} (ht : Ok t) (r : Broadcast G) (hn : n ≤ 11) (l : List Reveal)
    (hflat : flat l = roundsTo t r n) (hpos : ∀ s ∈ l, 0 < s.covers.val.length) :
    ∀ s ∈ l, s.kind ≠ .Good := by
  intro s hs hk
  have h0 := hpos s hs
  have hm : (s.kind, (s.covers.val[0]'h0).val) ∈ flat l := by
    unfold flat; rw [List.mem_flatMap]; exact ⟨s, hs, by simp [List.mem_map]; exact ⟨_, List.getElem_mem h0, rfl⟩⟩
  rw [hflat] at hm
  unfold roundsTo at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [List.mem_range'] at he
  obtain ⟨i, hi, rfl⟩ := he
  unfold opensIn at hm
  obtain ⟨j, hj, hq⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at hq
  exact good_before_eleven ht r (by omega) (by omega) (List.mem_range.1 hj) (hq.1.trans hk)

theorem placed_succ_take (p0 : ℕ) (l : List Reveal) {j : ℕ} (hj : j < l.length) :
    placed p0 (l.take (j + 1)) = placed p0 (l.take j) ++ [(p0 + (flat (l.take j)).length, l[j])] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, placed_append]
  simp [placed]

theorem side2_eleven (ht : Ok t) (r : Broadcast G) {j : ℕ} (hj : j ≤ openedIn t 11) :
    sideSum t.slots 2 ((opensIn t r 11).take j) = t.slots * j := by
  induction j with
  | zero => simp [sideSum]
  | succ j ih =>
    have hj' : j < (opensIn t r 11).length := by rw [(sides_round ht r (by omega) le_rfl).2]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, sideSum_eq, List.map_append, List.sum_append,
      ← sideSum_eq, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, opensIn, List.getElem_map,
      List.getElem_range]
    rw [kindAt_eq ht r (by omega) le_rfl (by omega)]
    unfold kindOf
    split_ifs <;> simp_all [sideOf, replyOf] <;> ring

theorem good_range (ht : Ok t) (r : Broadcast G) {n j : ℕ} (h3 : 3 ≤ n) (hn : n ≤ 11) (hj : j < openedIn t n)
    (hk : kindAt t r n j = .Good) : n = 11 ∧ j < 2 * attemptGroups t := by
  rw [kindAt_eq ht r h3 hn hj] at hk
  unfold kindOf at hk
  split_ifs at hk with h1 h2 h3' h4 h5 <;> first | exact ⟨h4, by omega⟩ | cases hk
end Refine.MoulinMajorityFull.Packed
