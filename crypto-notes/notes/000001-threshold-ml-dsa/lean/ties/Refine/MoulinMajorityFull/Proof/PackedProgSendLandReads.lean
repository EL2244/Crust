import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem zip_concat {α β : Type} (l : List α) (a : α) (m : List β) (d : β) :
    (l ++ [a]).zip m = l.zip m ++ (if l.length < m.length then [(a, m.getD l.length d)] else []) := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons x l ih =>
    cases m with
    | nil => simp
    | cons y m => simp [ih]

theorem lfold_rd_zip (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) :
    ∀ j ≤ F.length, (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.1 = rd ++ ((F.take j).map (·.1)).zip rds := by
  intro j hj
  induction j with
  | zero => simp [lfold]
  | succ j ih =>
    have hjF : j < F.length := by omega
    simp only [lfold]
    rw [List.take_add_one, List.getElem?_eq_getElem hjF, Option.toList_some, List.map_append, List.map_singleton,
      zip_concat _ _ _ [], ← List.append_assoc, ← ih (by omega)]
    have hF : F.getD j (0, 0, .Receives) = F[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjF]
    rw [hF]
    have hl : ((F.take j).map (·.1)).length = j := by simp; omega
    rw [hl]
    generalize lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j = st
    obtain ⟨a, b, s, w, c, tot, vals, lat⟩ := st
    obtain ⟨pl, n, e⟩ := F[j]
    cases e <;> simp only [lstep] <;> split_ifs <;> simp

theorem LandCtx.readsPost (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (c'.reads.val.map fun e => (e.1.val, e.2.val)) = (c.reads.val.map fun e => (e.1.val, e.2.val)) ++
      ((c.in_transit.val.map (·.1.val)).zip (reads.val.map (·.val))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fR, -⟩ := H.fields
  have hrd := H.rds
  unfold landFold at hrd
  rw [lfold_rd_zip _ _ _ _ _ _ _ _ (by simp [sendOf]), List.take_of_length_le (by simp [sendOf])] at hrd
  rw [fR, hrd]
  simp [sendOf, List.map_map, Function.comp_def]
end Refine.MoulinMajorityFull.Packed
