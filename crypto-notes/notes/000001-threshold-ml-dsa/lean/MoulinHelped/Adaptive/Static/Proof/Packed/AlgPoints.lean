-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgPoints`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgMoves
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgPlan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {H : Finset (Party G)} {S : SessionView G}

def shiftCurve (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (b : Bool) (i : Party G) (g e : ℕ) : Twin :=
  if i ∈ H then cut (2 ^ 21, 2 ^ 21) (dealMove t H δ b i e) g else 0
theorem shiftCurve_deg (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) (b : Bool) (i : Party G) (g : ℕ) :
    Deg (degree t b) (shiftCurve t H δ b i g) := by
  unfold shiftCurve
  by_cases hiH : i ∈ H
  · simp only [hiH, if_true]; exact dealMove_deg hG ht δ b i g
  · simp only [hiH, if_false]; exact Deg.zero _
theorem shift_streams (st : Setting t H S) (δ : Bool → Vals) {i : Party G} (b : Bool) (g : ℕ) :
    ∀ c ∈ t.parties, c ≠ i → (c ∈ G.corrupt → shiftP t H δ i c = 0 ∧ shiftP t H δ c i = 0) ∧
      nth (shiftP t H δ i c (.point b)) g = shiftCurve t H δ b i g (G.point c) := by
  intro c hc hci
  refine ⟨fun hcC => ?_, ?_⟩
  · have hcH : c ∉ H := fun h => (mem_sdiff.1 (st.honest h)).2 hcC
    have h0 : toArc (0 : Vals) = 0 := rfl
    constructor <;> funext u <;> rcases u with _ | _ | _ | _ | _ <;>
      simp [shiftP_apply, shiftArcP, dealMove_corrupt st.ok.setup st.ok δ _ i (mem_inter.2 ⟨hc, hcC⟩), hcH, h0]
  · rw [nth_shift_point]; unfold shiftCurve; by_cases hiH : i ∈ H <;> simp [hiH, hci]
theorem cut_place (b : Bool) (v : Vals) : cut (place t b 11, (count t b).2) (cut (count t b) v) = cut (count t b) v := by
  rw [cut_cut, Nat.min_eq_right (count_le_place b), min_self]

theorem points_move : PointsMove := fun G t H S st T δ j hj b => by
  have hG := st.ok.setup
  have ht := st.ok
  have hX := fun g => shift_streams st δ (i := j) b g
  refine ⟨?_, fun hjb => ?_⟩
  · funext c
    unfold entry
    congr 1
    funext g
    split_ifs with hc
    · obtain ⟨hco, hcj⟩ : c ∈ t.parties ∧ c ≠ j := by
        have := (fixers ht b j g).1 (List.mem_toFinset.2 hc)
        exact ⟨seats_sub b (mem_of_mem_erase this), ne_of_mem_erase this⟩
      rw [poly_move hG ht st.keyed T _ hj b g (shiftCurve_deg hG ht δ b j g) (hX g) (G.point c),
        nth_fst_move st.keyed T _ hj hco (Ne.symm hcj) (hX g c hco hcj).1, Pi.add_apply, (hX g c hco hcj).2]
      ring
    · rfl
  · have h2 := width_two ht
    have hR : ∀ n, n < 2 ^ 21 →
        outputs t (fun i g => shiftCurve t H δ b i g (G.point j)) n = raw t δ b (G.point j) n := by
      intro n hn
      unfold outputs
      rw [← sum_subset (st.honest.trans sdiff_subset) (fun i _ hi => by simp [shiftCurve, hi]),
        ← sum_leads hG ht st.honest st.card (raw t δ b (G.point j)) (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
      exact sum_congr rfl fun i hi => by simp only [shiftCurve, hi, if_true]; rfl
    have hout : outputs t (fun i => if i = j then poly t j (S.holds (T + shiftP t H δ) j) b (G.point j)
          else nth (((S.holds (T + shiftP t H δ) j).streams i).2 (.point b))) =
        outputs t (fun i => if i = j then poly t j (S.holds T j) b (G.point j) else nth (((S.holds T j).streams i).2 (.point b))) +
        outputs t (fun i g => shiftCurve t H δ b i g (G.point j)) := by
      funext n
      simp only [outputs, Pi.add_apply, ← sum_add_distrib, ← mul_add]
      refine sum_congr rfl fun i hi => ?_
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        exact poly_move hG ht st.keyed T _ hj b _ (shiftCurve_deg hG ht δ b i _) (hX _) _
      · simp only [if_neg hij]
        rw [nth_snd_move st.keyed T _ hj hi (Ne.symm hij) (hX 0 i hi hij).1, Pi.add_apply, nth_shift_point]
        unfold shiftCurve
        by_cases hiH : i ∈ H <;> simp [hiH, Ne.symm hij]
    have e1 : cut (count t b) (outputs t (fun i g => shiftCurve t H δ b i g (G.point j))) = moveAt t δ b (G.point j) := by
      rw [moveAt_raw]; exact cut_congr_lt fun n hn => hR n (by have := count_small st.sized b; omega)
    have hh : (S.holds (T + shiftP t H δ) j).received = (S.holds T j).received := rfl
    unfold points
    rw [if_pos hjb, if_pos hjb, hh, hout, cut_plus (count t b), e1, ← add_assoc, cut_plus (place t b 11, _), moveAt_raw, cut_place]
end MoulinHelped.Adaptive.Packed
