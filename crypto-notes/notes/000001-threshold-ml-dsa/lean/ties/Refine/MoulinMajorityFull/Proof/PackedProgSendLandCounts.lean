import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardFold
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandM
import Refine.MoulinMajorityFull.Proof.PackedShow
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem lstep_counts (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st : LSt) (i : ℕ)
    (x : Usize × Reveal × packed.program.Ends) (hE : EndsOk x.2.1.kind x.2.2) :
    let st' := lstep k toS clr rds st i (x.1.val, x.2.1.covers.val.length, x.2.2)
    let d := fun e => if sideOf x.2.1.kind = e then replyOf k x.2.1.kind * x.2.1.covers.val.length else 0
    st'.2.2.1 = st.2.2.1 + d 0 ∧ st'.2.2.2.1 = st.2.2.2.1 + d 1 ∧ st'.2.2.2.2.1 = st.2.2.2.2.1 + d 2 ∧
      st'.2.2.2.2.2.1 = st.2.2.2.2.2.1 + x.2.1.covers.val.length := by
  obtain ⟨cl, rd, s, w, c, tot, vals, lat⟩ := st
  obtain ⟨pl, sh, e⟩ := x
  obtain ⟨κ, cv⟩ := sh
  simp only at hE ⊢
  rcases hE with hf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases κ <;> cases e <;> simp [EndsFit] at hf <;> simp [lstep, sideOf, replyOf] <;> ring
  · simp [lstep, sideOf, replyOf]
  · simp [lstep, sideOf, replyOf]

theorem lfold_counts (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (fl : List (Usize × Reveal × packed.program.Ends)) (hE : ∀ x ∈ fl, EndsOk x.2.1.kind x.2.2) :
    ∀ i ≤ fl.length,
      (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.1 = sideSum k 0 (flat ((fl.map (·.2.1)).take i)) ∧
      (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.2.1 = sideSum k 1 (flat ((fl.map (·.2.1)).take i)) ∧
      (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.2.2.1 = sideSum k 2 (flat ((fl.map (·.2.1)).take i)) ∧
      (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i).2.2.2.2.2.1 = (flat ((fl.map (·.2.1)).take i)).length := by
  intro i hi
  induction i with
  | zero => simp [lfold, flat, sideSum]
  | succ i ih =>
    have hi' : i < fl.length := by omega
    obtain ⟨a0, a1, a2, a3⟩ := ih (by omega)
    have hF : (sendOf fl).getD i (0, 0, .Receives) = ((fl[i]).1.val, (fl[i]).2.1.covers.val.length, (fl[i]).2.2) := by
      simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hc := lstep_counts k toS clr rds (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) i) i fl[i]
      (hE _ (List.getElem_mem hi'))
    have hft := flat_take_succ (fl.map (·.2.1)) (j := i) (by simpa using hi')
    simp only [List.getElem_map] at hft
    simp only [lfold, hF]
    simp only at hc
    rw [hft, sideSum_append, sideSum_append, sideSum_append]
    simp only [List.length_append, List.length_map]
    omega
end Refine.MoulinMajorityFull.Packed
