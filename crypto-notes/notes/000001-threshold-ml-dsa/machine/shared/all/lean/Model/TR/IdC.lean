import Model.TR.Ideal
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {rid rid' : Y}

theorem Inv0.num_lt (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : σ.num rid < s.rids.length := by
  unfold Sh.num; rw [I.rids]; exact List.idxOf_lt_length_of_mem h
theorem Inv0.num_le (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) : σ.num rid ≤ c.cap.run :=
  Nat.le_trans (Nat.le_of_lt (I.num_lt h)) I.runs.2.2.2.2
theorem Inv0.num_inj (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) (h' : rid' ∈ s.rids) (e : σ.num rid = σ.num rid') : rid = rid' := by
  unfold Sh.num at e; rw [I.rids] at e
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem h')]
  simp only [e]
theorem Inv0.idx_le (I : Inv0 c cur s x σ z) (name : Option Y) : idxOf σ.names name ≤ c.cap.run := by
  cases name with
  | none => exact Nat.zero_le _
  | some y =>
    show ((look σ.names y).map (·.2)).getD 0 ≤ _
    cases e : look σ.names y with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨_, ρ, _, _, _, _, a, b, _⟩ := I.names y v.1 v.2 e
      show v.2 ≤ _; rw [b]; exact I.num_le a.1
theorem Inv0.par_eq (I : Inv0 c cur s x σ z) (h : rid ∈ s.rids) {hd : Head} {name : Option Y} :
    c.W.par (σ.rid c.cap hd name rid).hd = c.U.par hd := hdI_par (I.num_le h) (I.idx_le name)

end E2E.TR
