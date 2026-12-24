import Refine.MoulinMajorityFull.Proof.PackedProgSendLandVals
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem lfold_lists (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) (j : ℕ) :
    (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).1.length ≤ cl.length + j ∧
    (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.1.length ≤ rd.length + j := by
  induction j with
  | zero => simp [lfold]
  | succ j ih =>
    simp only [lfold]
    generalize lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j = st at ih
    obtain ⟨a, b, s, w, c, tot, vals, lat⟩ := st
    obtain ⟨pl, n, e⟩ := F.getD j (0, 0, .Receives)
    simp only at ih
    have hrd : (if j < rds.length then b ++ [(pl, rds.getD j [])] else b).length ≤ b.length + 1 := by split <;> simp
    cases e <;> simp only [lstep, List.length_append, List.length_singleton] <;> omega

theorem sideSum_take_le (k d : ℕ) (l : List (Kind × ℕ)) (j : ℕ) : sideSum k d (l.take j) ≤ sideSum k d l := by
  conv_rhs => rw [← List.take_append_drop j l]
  rw [sideSum_eq, sideSum_eq k d (l.take j ++ l.drop j), List.map_append, List.sum_append]
  omega

theorem ends_side0 (k : ℕ) {κ : Kind} {e : packed.program.Ends} (h : EndsOk κ e)
    (he : e = .Roots ∨ e = .Receives ∨ ∃ m, e = .Mixed m) : sideOf κ = 0 ∧ 1 ≤ replyOf k κ := by
  rcases he with rfl | rfl | ⟨m, rfl⟩ <;> rcases h with hf | ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  all_goals first | (simp [sideOf, replyOf]; done) | (cases hh; done) | (cases κ <;> simp [EndsFit] at hf <;> simp [sideOf, replyOf])
theorem ends_bits (k : ℕ) {κ : Kind} {e : packed.program.Ends} (h : EndsOk κ e)
    (he : e = .Bits) : sideOf κ = 2 ∧ replyOf k κ = k := by
  subst he
  rcases h with hf | ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · cases κ <;> simp [EndsFit] at hf
  · cases hh
  · simp [sideOf, replyOf]

theorem lstepOk_all (ht : Ok t) {r : Broadcast G} {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) (hw : System.Platform.numBits = 64)
    (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (fl : List (Usize × Reveal × packed.program.Ends)) (hE : ∀ x ∈ fl, EndsOk x.2.1.kind x.2.2)
    (hflat : flat (fl.map (·.2.1)) = opensIn t r n)
    (hsl : toS ≠ [] → toS.length = gives t false n)
    (hcl : clr.length = if n = 11 then t.slots * openedIn t 11 else 0)
    (hcr : cl.length + fl.length < 2 ^ 62) (hrd : rd.length + fl.length < 2 ^ 62) :
    ∀ j < fl.length, LStepOk t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) j := by
  intro j hj
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
  obtain ⟨-, -, -, hkt, -⟩ := room_of_ok ht
  have hR := (room_of_ok ht).1
  have hp12 : openedIn t n ≤ placesTo t 12 := by
    unfold placesTo
    exact Finset.single_le_sum (f := fun e => openedIn t e) (fun _ _ => Nat.zero_le _) (by simp; omega)
  have hsides := sides_round ht r h3 h11
  have hF : (sendOf fl).getD j (0, 0, .Receives) = ((fl[j]).1.val, (fl[j]).2.1.covers.val.length, (fl[j]).2.2) := by
    simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have c0 := lfold_counts t.slots toS clr rds cl rd fl hE j (by omega)
  have c1 := lfold_counts t.slots toS clr rds cl rd fl hE (j + 1) (by omega)
  have hl := lfold_lists t.slots toS clr rds cl rd (sendOf fl) (j + 1)
  have hst := lstep_counts t.slots toS clr rds (lfold t.slots toS clr rds (cl, rd, 0, 0, 0, 0, [], []) (sendOf fl) j) j fl[j]
    (hE _ (List.getElem_mem hj))
  have hpre : flat ((fl.map (·.2.1)).take (j + 1)) = (opensIn t r n).take (flat ((fl.map (·.2.1)).take (j + 1))).length := by
    conv_lhs => rw [flat_take_prefix]
    rw [hflat]
  have hle : ∀ d, sideSum t.slots d (flat ((fl.map (·.2.1)).take (j + 1))) ≤ sideSum t.slots d (opensIn t r n) := fun d => by
    rw [hpre]; exact sideSum_take_le _ _ _ _
  have hsz : ∀ d, sideSum t.slots d (opensIn t r n) ≤ (t.slots + 2) * openedIn t n := fun d => by
    have := sideSum_le t.slots d (opensIn t r n); rwa [hsides.2] at this
  have hlenle : (flat ((fl.map (·.2.1)).take (j + 1))).length ≤ openedIn t n := by
    rw [← hsides.2, ← hflat]; exact flat_take_le _ _
  have hbig : (t.slots + 2) * openedIn t n < 2 ^ 40 := by
    have : openedIn t n < 2 ^ 31 := by omega
    calc (t.slots + 2) * openedIn t n ≤ 258 * openedIn t n := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 40 := by omega
  have hcov : (fl[j]).2.1.covers.val.length ≤ openedIn t n := by
    have := flat_take_le (fl.map (·.2.1)) (j + 1)
    rw [flat_take_succ _ (by simpa using hj)] at this; simp at this
    rw [hflat, hsides.2] at this; omega
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have z0 := hsz 0; have z1 := hsz 1; have z2 := hsz 2
  have s0 : sideSum t.slots 0 (opensIn t r n) = gives t false n := by have := congrArg (·[0]?) hsides.1; simpa using this
  have s2 : sideSum t.slots 2 (opensIn t r n) = if n = 11 then t.slots * openedIn t 11 else 0 := by
    have := congrArg (·[2]?) hsides.1; simpa using this
  simp only at hst
  unfold LStepOk
  simp only [lfold]
  rw [hF]
  dsimp only
  simp only [lfold, hF] at c1 hl
  have hE' := hE _ (List.getElem_mem hj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he hne
    rw [hsl hne, ← s0]
    obtain ⟨hs0, hr1⟩ := ends_side0 t.slots hE' he
    rw [if_pos hs0] at hst
    have : (fl[j]).2.1.covers.val.length ≤ replyOf t.slots (fl[j]).2.1.kind * (fl[j]).2.1.covers.val.length :=
      Nat.le_mul_of_pos_left _ hr1
    omega
  · intro he
    rw [hcl, ← s2]
    obtain ⟨hs2, hr⟩ := ends_bits t.slots hE' he
    rw [if_pos hs2, hr] at hst
    omega
  all_goals rw [hmax]
  all_goals have hkl : t.slots * (fl[j]).2.1.covers.val.length ≤ 256 * (fl[j]).2.1.covers.val.length := Nat.mul_le_mul_right _ hkt
  all_goals omega
end Refine.MoulinMajorityFull.Packed
