import MoulinHelped.Adaptive.Proof.PatchTailDefs
/-! # Moves of pads -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch.Stage
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable [Bad] {G : Setup} {s : Finset (Party G)} {u : Use} {h : Party G}

theorem pads_off (v : Party G → Vals) (a b : Party G) {u' : Use} (hu : u' ≠ u) : movePads s u h v a b u' = 0 := by
  simp only [movePads_apply, moveArc, if_neg hu]
theorem pads_rows (hh : h ∈ s \ G.corrupt) (v : Party G → Vals) {a b : Party G} (hab : a ∉ s \ G.corrupt ∨ b ∉ s \ G.corrupt) :
    movePads s u h v a b = 0 := by
  funext u'
  simp only [movePads_apply, moveArc]
  split_ifs with h0 h1 h2
  · exact absurd (mem_of_mem_erase h1.2.1) (hab.resolve_right (not_not.2 (h1.1 ▸ hh)))
  · exact absurd (mem_of_mem_erase h2.2.1) (hab.resolve_left (not_not.2 (h2.1 ▸ hh)))
  · rfl
  · rfl
theorem pad_against (hh : h ∈ s \ G.corrupt) {S : SessionView G} (hS : S.Keyed s s) (T : Table G) (v : Party G → Vals) {j : Party G}
    (hj : j ∈ s \ G.corrupt) : padOver j s (S.holds (T + movePads s u h v) j).streams u = padOver j s (S.holds T j).streams u +
      cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ (s \ G.corrupt).erase h, v i else v j) := by
  have hjs := (mem_sdiff.1 hj).1
  simp only [padOver, if_pos hjs]
  rw [sum_congr rfl fun k hk => term_move v hh S hS T hj hk, sum_add_distrib]
  congr 1
  by_cases hjh : j = h
  · obtain rfl := hjh
    rw [if_pos rfl, ← cutL_apply, map_neg, map_sum]
    rw [show (s \ G.corrupt).erase j = (s.erase j).filter (· ∉ G.corrupt) from by ext; simp; tauto, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkj, hks⟩ := mem_erase.1 hk
    rw [moveArc_self, moveArc_self]
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · by_cases hkC : k ∈ G.corrupt <;>
        simp [hkj, hks, hkC, hlt, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun, nth_zero_fun, cutL_apply]
    · by_cases hkC : k ∈ G.corrupt <;>
        simp [hkj, hks, hkC, hlt, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun, nth_zero_fun, cutL_apply]
  · rw [if_neg hjh, sum_eq_single h]
    · rw [moveArc_self, moveArc_self]
      have hjm : j ∈ (s \ G.corrupt).erase h := mem_erase.2 ⟨hjh, hj⟩
      rcases lt_or_gt_of_ne hjh with hlt | hlt
      · simp [hjm, hlt, nth_toArc_fun]
      · simp [hjm, hlt, hjh, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun]
    · intro k _ hkh
      rw [moveArc_self, moveArc_self]
      simp [hjh, hkh, nth_zero_fun]
    · intro hn; exact absurd (mem_erase.2 ⟨fun e => hjh e.symm, (mem_sdiff.1 hh).1⟩) hn
/-- Moves that sum to 0 reach each pad as they are. -/
theorem pad_even (hh : h ∈ s \ G.corrupt) {S : SessionView G} (hS : S.Keyed s s) (T : Table G) {v : Party G → Vals}
    (hv : ∑ i ∈ s \ G.corrupt, v i = 0) {j : Party G} (hj : j ∈ s \ G.corrupt) :
    padOver j s (S.holds (T + movePads s u h v) j).streams u = padOver j s (S.holds T j).streams u + cut (2 ^ 21, 2 ^ 21) (v j) := by
  rw [pad_against hh hS T v hj]
  split_ifs with e
  · subst e
    rw [← add_sum_erase _ _ hh] at hv
    rw [eq_neg_of_add_eq_zero_left hv]
  · rfl
theorem mask_congr {T T' : Table G} (hT : ∀ b, SameAt (.point b) T T' ∧ SameAt (.deal b) T T') (S : SessionView G) (P : Plan) (t : Task G)
    (i : Party G) : P.nonceMask t i (S.holds T' i) = P.nonceMask t i (S.holds T i) := by
  unfold Plan.nonceMask Packed.nonceMask
  rw [(hT true).1.points (hT true).2, (hT true).1.pointsK]
theorem same_trans {T T' T'' : Table G} (a : SameAt u T T') (b : SameAt u T' T'') : SameAt u T T'' := fun i j => (b i j).trans (a i j)
theorem cands_le {t : Task G} (ht : t.Ok) : t.candidates ≤ 64 := by
  have : t.attempts ≤ 32 := by
    cases t with
    | batch S k K => exact ht.2.2.2.2.1
    | _ => exact Nat.zero_le _
  unfold Task.candidates Task.audits
  split_ifs <;> omega
/-- The pads of the pairs with j, beside the pads among the others. -/
theorem late_split (P : Finset (Party G)) (j : Party G) (π : Table G) {i : Party G} (hi : i ∈ P) :
    let π' : Table G := fun a b => if a ∈ P ∧ b ∈ P ∧ (a = j ∨ b = j) then π a b else 0
    padOver i P (fun k => (π' i k, π' k i)) u + padOver i (P.erase j) (fun k => (π i k, π k i)) u = padOver i P (fun k => (π i k, π k i)) u := by
  intro π'
  by_cases e : i = j
  · subst e
    simp only [padOver, if_pos hi, notMem_erase, if_false, add_zero]
    refine sum_congr rfl fun k hk => ?_
    simp [π', hi, mem_of_mem_erase hk]
  · simp only [padOver, if_pos hi, if_pos (mem_erase.2 ⟨e, hi⟩)]
    rw [show (P.erase j).erase i = (P.erase i).filter (· ≠ j) from by ext; simp; tauto, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    by_cases e' : k = j
    · subst e'
      simp [π', hi, mem_of_mem_erase hk]
    · simp [π', e, e', nth_zero_fun]
end MoulinHelped.Adaptive.Patch.Stage
