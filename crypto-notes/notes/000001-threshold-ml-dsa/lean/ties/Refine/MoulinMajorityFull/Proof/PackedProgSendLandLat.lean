import Refine.MoulinMajorityFull.Proof.PackedProgSendLandM
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

def latEntry (k : ℕ) (st : LSt) (j : ℕ) (x : ℕ × ℕ × packed.program.Ends) : packed.program.Ends × ℕ × ℕ × ℕ :=
  match x.2.2 with
  | .Roots => (.Roots, st.2.2.1 + x.2.1, x.2.1, j)
  | .Receives => (.Receives, st.2.2.1, x.2.1, j)
  | .Mixed m => (.Mixed m, st.2.2.1, x.2.1, j)
  | .Bits => (.Bits, st.2.2.2.2.1, k * x.2.1, j)
  | .Kept q => (.Kept q, st.2.2.2.1, k * x.2.1, j)
  | .Clear q => (.Clear q, st.2.2.2.2.1, k * x.2.1, j)

theorem lstep_lat (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st : LSt) (i : ℕ)
    (x : ℕ × ℕ × packed.program.Ends) :
    (lstep k toS clr rds st i x).2.2.2.2.2.2.2 = st.2.2.2.2.2.2.2 ++ [latEntry k st i x] := by
  obtain ⟨cl, rd, s, w, c, tot, vals, lat⟩ := st
  obtain ⟨pl, n, e⟩ := x
  cases e <;> rfl

theorem lfold_lat (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) :
    ∀ J ≤ F.length, ∀ j < J, ((lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F J).2.2.2.2.2.2.2)[j]? =
      some (latEntry k (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j) j (F.getD j (0, 0, .Receives))) := by
  intro J hJ
  induction J with
  | zero => intro j hj; omega
  | succ J ih =>
    intro j hj
    have hl := (lfold_lens k toS clr rds cl rd F J).2
    simp only [lfold]
    rw [lstep_lat]
    rcases Nat.lt_or_ge j J with h | h
    · rw [List.getElem?_append_left (by omega)]; exact ih (by omega) j h
    · have : j = J := by omega
      subst this
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
      rfl
end Refine.MoulinMajorityFull.Packed
