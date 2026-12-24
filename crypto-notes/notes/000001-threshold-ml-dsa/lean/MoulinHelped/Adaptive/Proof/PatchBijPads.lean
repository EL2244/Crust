import MoulinHelped.Adaptive.Proof.PatchSource
import MoulinHelped.Adaptive.Static.Proof.Findings.Deal
/-! # How pads follow the streams -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch.Bij
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable [Bad] {G : Setup} {s : Finset (Party G)} {u : Use} {h : Party G} {S : SessionView G}

theorem pad_add (hS : S.Keyed s s) (T Z : Table G) (u : Use) {j : Party G} (hj : j ∈ s \ G.corrupt) :
    padOver j s (S.holds (T + Z) j).streams u = padOver j s (S.holds T j).streams u + padOver j (s \ G.corrupt) (fun i => (Z j i, Z i j)) u := by
  simp only [padOver, if_pos hj, if_pos (mem_sdiff.1 hj).1]
  rw [show (s \ G.corrupt).erase j = (s.erase j).filter (· ∉ G.corrupt) from by ext; simp; tauto, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkj, hks⟩ := mem_erase.1 hk
  rw [holds_add]
  by_cases hkC : k ∈ G.corrupt
  · simp [hkC]
  · have hn := (hS j hj k (mem_sdiff.2 ⟨hks, hkC⟩) (Ne.symm hkj)).1
    simp only [hn, hkC, not_false_eq_true, and_self, if_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, nth_add_fun]
    split_ifs <;> abel
/-- The pads of the parties that stand have one sum for all tables. -/
theorem pads_sum (hS : S.Keyed s s) (T T' : Table G) (u : Use) :
    ∑ j ∈ s \ G.corrupt, padOver j s (S.holds T' j).streams u = ∑ j ∈ s \ G.corrupt, padOver j s (S.holds T j).streams u := by
  have z := Find.pads_cancel_of (s := s \ G.corrupt) (o := fun j => ⟨fun i => ((T' - T) j i, (T' - T) i j), 0, 0⟩) (fun _ _ _ _ _ => rfl) u
  rw [← add_sub_cancel T T', sum_congr rfl fun j hj => pad_add hS T (T' - T) u hj, sum_add_distrib, z, add_zero]
theorem pad_part {A : Type} [AddCommGroup A] (φ : Twin →+ A) {T T' : Table G} (e : ∀ a b n, φ (T' a b u n) = φ (T a b u n))
    (S : SessionView G) (j : Party G) (s : Finset (Party G)) (n : ℕ) :
    φ (padOver j s (S.holds T' j).streams u n) = φ (padOver j s (S.holds T j).streams u n) := by
  have one (k : Party G) : φ (nth (((S.holds T' j).streams k).1 u) n) = φ (nth (((S.holds T j).streams k).1 u) n) ∧
      φ (nth (((S.holds T' j).streams k).2 u) n) = φ (nth (((S.holds T j).streams k).2 u) n) := by
    unfold SessionView.holds
    dsimp only
    rcases (S.own j).1.named k with _ | y
    · by_cases hk : k ∈ G.corrupt
      · simp [hk]
      · simp only [hk, if_false, Option.getD_none, nth_eq]
        split_ifs
        exacts [⟨e _ _ _, e _ _ _⟩, ⟨rfl, rfl⟩]
    · simp
  unfold padOver
  split_ifs
  · simp only [Finset.sum_apply, map_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · exact (one k).1
    · simp only [Pi.neg_apply, map_neg, (one k).2]
  · rfl
theorem move_off (v : Party G → Vals) (a b : Party G) {u' : Use} (hu : u' ≠ u) : movePads s u h v a b u' = 0 := by
  simp only [movePads_apply, moveArc, if_neg hu]
theorem move_congr {v v' : Party G → Vals} (e : ∀ i ∈ s \ G.corrupt, v i = v' i) : movePads s u h v = movePads s u h v' := by
  funext a b u'
  simp only [movePads_apply, moveArc]
  split_ifs with h1 h2 h3
  · rw [e a (mem_of_mem_erase h2.2.1)]
  · rw [e b (mem_of_mem_erase h3.2.1)]
  · rfl
  · rfl
theorem move_part {A : Type} [AddCommGroup A] (φ : Twin →+ A) {v : Party G → Vals} (e : ∀ i n, φ (v i n) = 0) (a b : Party G) (u' : Use)
    (n : Fin (2 ^ 21)) : φ (movePads s u h v a b u' n) = 0 := by
  simp only [movePads_apply, moveArc]
  split_ifs <;> simp [toArc, e]
theorem move_pad (hh : h ∈ s \ G.corrupt) (hS : S.Keyed s s) (T : Table G) (v : Party G → Vals) {j : Party G} (hj : j ∈ s \ G.corrupt)
    (hjh : j ≠ h) : padOver j s (S.holds (T + movePads s u h v) j).streams u =
      padOver j s (S.holds T j).streams u + cut (2 ^ 21, 2 ^ 21) (v j) := by
  have hjs := (mem_sdiff.1 hj).1
  simp only [padOver, if_pos hjs]
  rw [sum_congr rfl fun k hk => term_move v hh S hS T hj hk, sum_add_distrib]
  congr 1
  rw [sum_eq_single h]
  · rw [moveArc_self, moveArc_self]
    have hjm : j ∈ (s \ G.corrupt).erase h := mem_erase.2 ⟨hjh, hj⟩
    rcases lt_or_gt_of_ne hjh with hlt | hlt
    · simp [hjm, hlt, nth_toArc_fun]
    · simp [hjm, hlt, hjh, not_lt.2 hlt.le, nth_toArc_fun, nth_neg_fun]
  · intro k _ hkh
    rw [moveArc_self, moveArc_self]
    simp [hjh, hkh, nth_zero_fun]
  · intro hn; exact absurd (mem_erase.2 ⟨fun e => hjh e.symm, (mem_sdiff.1 hh).1⟩) hn
/-- The weighted masks read the streams of the deals alone. -/
theorem mask_congr {T T' : Table G} (e : ∀ b, SameAt (.point b) T T' ∧ SameAt (.deal b) T T') (S : SessionView G) (t : Task G) (P : Plan)
    (i : Party G) : P.weightedMask t i (S.holds T' i) = P.weightedMask t i (S.holds T i) := by
  unfold Plan.weightedMask Plan.nonceMask
  split_ifs
  · rw [(e true).1.points (e true).2]
  · congr 1; funext n; simp only [Packed.nonceMask, (e true).1.pointsK]
omit [Bad] in
theorem cands_le {t : Task G} (ht : t.Ok) : t.candidates ≤ 64 := by
  have : t.attempts ≤ 32 := by
    cases t with
    | batch S k K => exact ht.2.2.2.2.1
    | _ => exact Nat.zero_le _
  unfold Task.candidates Task.audits
  split_ifs <;> omega
end MoulinHelped.Adaptive.Patch.Bij
