import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # The row of a dispute says what the claim says, for any set of named holders -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop.AnySet
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks)
open RobustTables.Sworn
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party} (C' : Finset p.Party) {ε : ℝ} (W : X.World) (j : p.Party) (d : X.Dispute) (ω mine ψ) (A : Mat)

section
open RobustTables.After KeyRow
theorem row_key (v) (ok : Y.Ok C) (reg : Regular d.view) :
    ((onRow (Y := Y) (fun κ => (W.named (some (.kit κ))).slot) j d ω mine ψ .key).rows.map fun r => r.eval (handOf Y C' W j .key, v)) =
      [(rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d)).1] := by
  obtain ⟨a, b, c⟩ := gathered_parts j d.view (term C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ W.values 0
    (W.coin d.view.list.coin, fun i => W.kit (position d.view i).kit) j)
  simp only [onRow]
  rw [rows_eval]
  refine congrArg (fun x => [x]) ?_
  rw [rowSum, below_sub, dot_sub, Prod.fst_add, Prod.fst_sub, Prod.fst_sum]
  have mask (l) : handOf Y C' W j .key (.mask d s(j, l) (some j)) = (W.masks d s(j, l)).1 := by
    simp only [handOf, World.hand, maskPoint, Sym2.mem_mk_left, if_true]
    exact fill_self _ (ok.away j).2.1 _ _
  simp only [mask, signed_fst, Prod.fst_add, List.map_append, List.sum_append, List.map_map, comp_def]
  rw [sum_opened, sum_opened]
  set u : X.KeyWire → X.R.K := handOf Y C' W j .key with hu
  set S := d.view.list.signers
  set n := d.view.list.coin
  set L := X.R.ptsK.weight 0 S j
  set T := termsIn C' W A d j with hT
  have a' : T.1 = (L * u (.toss n false), L * u (.toss n true)) := a
  have b' (g) : T.2.1 g = if 0 < done d.view then if g ∈ S then L * (u (.gate n g) + u (.blind n g false) * (u (.toss n false) - (X.R.enc d.view.toss).1) +
      u (.blind n g true) * (u (.toss n true) - (X.R.enc d.view.toss).2)) else 0 else 0 := by
    refine (b g).trans (if_congr Iff.rfl (if_congr Iff.rfl ?_ rfl) rfl)
    simp only [term, Setting.coin, After.bodyView_list, body_toss]
    rfl
  have c' (i : Fin 16) (g) : T.2.2.2.2 i g = if i.val < done d.view then if g ∈ S then
      X.R.ptsK.weight (X.R.slotK (W.named (some (.kit (position d.view i).kit))).slot) S j * (u (.seed (position d.view i).kit g false) +
        u (.bit (position d.view i).kit (cellOf p (reported d.view i))) * u (.seed (position d.view i).kit g true)) else 0 else 0 := by
    refine (c i g).trans (if_ctx_congr Iff.rfl (fun hi => if_congr Iff.rfl ?_ rfl) fun _ => rfl)
    simp only [term, Setting.kit, body_position, body_reported reg hi]
    rfl
  have gates : ∑ g, ω.2.1 g * T.2.1 g = if 0 < done d.view then
      L * (∑ g ∈ S, ω.2.1 g * u (.blind n g false)) * (u (.toss n false) - (X.R.enc d.view.toss).1) +
      L * (∑ g ∈ S, ω.2.1 g * u (.blind n g true)) * (u (.toss n true) - (X.R.enc d.view.toss).2) + L * ∑ g ∈ S, ω.2.1 g * u (.gate n g) else 0 := by
    simp only [b']
    split_ifs
    · simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => by ring
    · simp only [mul_zero, sum_const_zero]
  have bodies (i : Fin 16) : ∑ g, ω.2.2.2.2 i g * (if i.val < d.height then T.2.2.2.2 i else 0) g =
      (if i.val < d.height then if i.val < done d.view then X.R.ptsK.weight (X.R.slotK (W.named (some (.kit (position d.view i).kit))).slot) S j *
        (∑ g ∈ S, ω.2.2.2.2 i g * u (.seed (position d.view i).kit g true)) * u (.bit (position d.view i).kit (cellOf p (reported d.view i))) else 0 else 0) +
      if i.val < d.height then if i.val < done d.view then X.R.ptsK.weight (X.R.slotK (W.named (some (.kit (position d.view i).kit))).slot) S j *
        ∑ g ∈ S, ω.2.2.2.2 i g * u (.seed (position d.view i).kit g false) else 0 else 0 := by
    by_cases h : i.val < d.height
    · simp only [if_pos h, c']
      split_ifs
      · simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_sum, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun g _ => by ring
      · simp only [mul_zero, sum_const_zero, add_zero]
    · simp only [if_neg h, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  have e : (dot ω (below d.height T)).1 = ω.1.1 * T.1.1 + ω.1.2 * T.1.2 + ∑ g, ω.2.1 g * T.2.1 g +
      ∑ i : Fin 16, ∑ g, ω.2.2.2.2 i g * (if i.val < d.height then T.2.2.2.2 i else 0) g := rfl
  rw [e, a', gates]
  simp only [bodies, sum_add_distrib]
  split_ifs
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · simp only [List.map_nil, List.sum_nil]
    ring

end
section
open WideRow
theorem row_wide (z) (rings : X.R.Ok ε) (ok : Y.Ok C) (res : ∀ y, Residues (W.named y)) (reg : Regular d.view) :
    ((onRow (Y := Y) (fun κ => (W.named (some (.kit κ))).slot) j d ω mine ψ .wide).rows.map fun r => r.eval (handOf Y C' W j .wide, z)) =
      [(rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d)).2] := by
  have mem (i : Fin 16) : X.R.ptsL.weight 0 d.view.list.signers j * Setting.masked C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ d.view W.values i j ∈
      X.R.up.range := mul_mem (weight_mem ok.residues _ _) (masked_mem ok.residues C' (res _) (res _) (res _) ..)
  have e := dot_terms C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ W.values
    (W.coin d.view.list.coin, fun i => W.kit (position d.view i).kit) j d.view rings reg ω d.height mem
  have mask (l : p.Party) : handOf Y C' W j .wide (.mask d s(j, l) (some j)) = (W.masks d s(j, l)).2 :=
    (if_pos (Sym2.mem_mk_left j l)).trans (fill_self _ (ok.away j).2.1 _ _)
  dsimp only at e ⊢
  rw [rowSum, After.below_sub, After.dot_sub, Prod.snd_add, Prod.snd_sub, Prod.snd_sum, termsIn, e]
  simp only [onRow, rows, List.map_cons, List.map_nil, RobustTools.Quad.eval, List.map_map, comp_def, mask, sum_kept, signed_snd, Prod.snd_add]
  refine congrArg (fun x => [x]) ?_
  have move (a b t u : X.R.L) : a + (b - t + u) = a + b - t + u := by ring
  exact move _ _ _ _

end
open Exact
theorem on_row (rings : X.R.Ok ε) (ok : Y.Ok C) (res : ∀ y, Residues (W.named y)) (reg : Regular d.view) :
    Zero (Y := Y) C C' W j (onRow (fun κ => (W.named (some (.kit κ))).slot) j d ω mine ψ) ↔ rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d) = 0 := by
  refine all_rings.trans ((and_congr (holds_iff _ rfl _) (and_congr (holds_iff _ rfl _) (and_congr (holds_plain ..) (holds_plain ..)))).trans ?_)
  rw [RobustTools.Claim.wires, RobustTools.Claim.wires, row_key C' W j d ω mine ψ A _ ok reg, row_wide C' W j d ω mine ψ A _ rings ok res reg]
  simp only [List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact (Prod.ext_iff (x := rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d)) (y := 0)).symm

end RobustTables.Whole.Knit.Hop.AnySet
