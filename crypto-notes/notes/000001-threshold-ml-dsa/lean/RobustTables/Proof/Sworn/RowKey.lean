import RobustTables.Proof.Sworn.Plan

/-! # The row of a dispute over the field of keys -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTables.After

namespace KeyRow
/-- The values of rows with no input. -/
theorem rows_eval (c : Ring) (l : List (List (Y.Form c × Y.Form c) × Y.Form c)) (u : X.WireOf c → Y.carrier c) (v : ℕ → Y.carrier c) :
    ((rows c l).rows.map fun r => r.eval (u, v)) = l.map fun r => (r.1.map fun y => y.1 u * y.2 u).sum + r.2 u := by
  simp only [rows, List.map_map, comp_def, RobustTools.Quad.eval]
/-- One later request releases a position below `done`, and none releases another. -/
theorem sum_released {β : Type} [AddCommMonoid β] (v : View p) (i : ℕ) (F : View p → β) :
    ((List.range' 1 v.steps.length).map fun n => if Released (upTo v n) i then F (upTo v n) else 0).sum = if i < done v then F (bodyView v i) else 0 := by
  split_ifs with h
  · obtain ⟨n, a, b, e, r, one⟩ := bodyView_released h
    rw [← List.sum_toFinset _ List.nodup_range', sum_eq_single_of_mem n (List.mem_toFinset.2 (List.mem_range'_1.2 ⟨a, by omega⟩)) fun m hm ne => ?_]
    · rw [if_pos r, e]
    · rw [List.mem_toFinset, List.mem_range'_1] at hm
      exact if_neg fun z => ne (one m hm.1 (by omega) z)
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hn
    refine if_neg fun z => h (z.2.trans_le ?_)
    rw [done_upTo v (by omega), done_eq]
    exact upon_mono v (by omega)
theorem steps_parts (L : List ℕ) (u : ℕ → View p) (m : (n : ℕ) → Terms X.R) : let T := (L.map fun n => spread (.step (u n)) (m n)).sum
    T.1 = 0 ∧ (∀ g, T.2.1 g = (L.map fun n => (m n).1 g).sum) ∧ ∀ i g, T.2.2.2.2 i g = (L.map fun n => (m n).2.2.2 i g).sum := by
  induction L with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  | cons n L ih =>
    simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply] at ih ⊢
    exact ⟨by rw [ih.1]; exact add_zero _, fun g => by rw [ih.2.1]; rfl, fun i g => by rw [ih.2.2]; rfl⟩
theorem ite_both {β : Type} [Zero β] (P R : Prop) {_ : Decidable P} {_ : Decidable R} {_ : Decidable (P ∧ R)} (x : β) :
    (if P ∧ R then x else 0) = if P then if R then x else 0 else 0 := by by_cases a : P <;> by_cases b : R <;> simp [a, b]
/-- The entries over the field of keys. -/
theorem gathered_parts (j : p.Party) (v : View p) (t : (l : Label p) → Finset p.Party → l.Msg X.R) : let S := v.list.signers
    (gathered j v t).1 = t (.list v.list) S ∧
    (∀ g, (gathered j v t).2.1 g = if 0 < done v then if g ∈ S then (t (.step (bodyView v 0)) S).1 g else 0 else 0) ∧
    ∀ (i : Fin 16) g, (gathered j v t).2.2.2.2 i g = if i.val < done v then if g ∈ S then (t (.step (bodyView v i)) S).2.2.2 i g else 0 else 0 := by
  obtain ⟨a, b, c⟩ := steps_parts (X := X) (List.range' 1 v.steps.length) (upTo v) fun n => Label.gather j (.step (upTo v n)) (t (.step (upTo v n)))
  simp only [gathered, trail, List.map_cons, List.sum_cons, List.map_map, comp_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  refine ⟨by rw [a]; exact add_zero _, fun g => ?_, fun i g => ?_⟩
  · rw [b, ← sum_released v 0 fun u => if g ∈ v.list.signers then (t (.step u) v.list.signers).1 g else 0]
    refine (zero_add _).trans (congrArg List.sum (List.map_congr_left fun n _ => ?_))
    simp only [Label.gather, Wire.Released, upTo_list, Nat.le_zero]
    exact (if_congr and_assoc.symm rfl rfl).trans (ite_both _ _ _)
  · rw [c, ← sum_released v i fun u => if g ∈ v.list.signers then (t (.step u) v.list.signers).2.2.2 i g else 0]
    refine (zero_add _).trans (congrArg List.sum (List.map_congr_left fun n _ => ?_))
    exact ite_both _ _ _
theorem body_toss (v : View p) (i : ℕ) : (bodyView v i).toss = v.toss := by
  unfold bodyView
  cases e : ((List.range' 1 v.steps.length).map (upTo v)).find? fun u => decide (Released u i) with
  | none => rfl
  | some u =>
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    rfl
theorem body_position (v : View p) (i k : ℕ) : position (bodyView v i) k = position v k := by simp only [position, After.bodyView_list]
/-- The number of a released position is reported in the view of its body. -/
theorem body_reported {v : View p} (h : Regular v) {i : ℕ} (hi : i < done v) : reported (bodyView v i) i = reported v i := by
  obtain ⟨n, -, -, e, r, -⟩ := bodyView_released hi
  have lt : i < ((v.steps.take n).flatMap (·.1)).length := r.2.trans_eq (h.1 n).symm
  rw [e, reported, reported]
  conv_rhs => rw [← List.take_append_drop n v.steps, List.flatMap_append, List.getD_append _ _ _ _ lt]
  rfl
theorem sum_opened {β : Type} [AddCommMonoid β] (P R : Fin 16 → Prop) [DecidablePred P] [DecidablePred R] (F : Fin 16 → β) :
    ((((List.finRange 16).filter fun i => decide (P i)).filter fun i => decide (R i)).map F).sum = ∑ i, if R i then if P i then F i else 0 else 0 := by
  rw [List.filter_filter, ← List.sum_toFinset _ ((List.nodup_finRange 16).filter _), List.toFinset_filter, List.toFinset_finRange, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : P i <;> by_cases b : R i <;> simp [a, b]
/-- A mask that is read at `j` has its value as the point of `j`. -/
theorem fill_self {K : Type} [CommRing K] (π : Points p.Party K) {B : Finset p.Party} {j : p.Party} (hj : j ∉ B) (r : K) (y : p.Party → K) :
    π.fill (π.x j) B r y j = r := by
  rw [Points.fill, sum_eq_zero fun l _ => by rw [sub_self, zero_mul, zero_mul, mul_zero], add_zero, Points.phi,
    prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (π.apart j u fun e => hj (e ▸ hu)), mul_one]
theorem signed_fst (j l : p.Party) (x : X.Both) : (signed j l x).1 = signed j l x.1 := by unfold signed; split_ifs <;> rfl
end KeyRow
open KeyRow

theorem rowKey : RowKey := fun p X Y C C' ε W j d ω mine ψ A v _ ok _ reg => by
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

end RobustTables.Sworn
