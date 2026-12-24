import RobustTables.Proof.Sworn.RowWideSums

/-! # The row of a dispute modulo `P` -/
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
namespace WideRow
variable (C' : Finset p.Party) (σ : Setting X.R) (o : Values X.R) (s : Secrets X.R) (j : p.Party) (v : View p)

/-- The first position of the request that releases a position. -/
def first (i : Fin 16) : Fin 16 := .ofNat 16 (sent (bodyView v i))
theorem first_val {v : View p} {i : Fin 16} (h : i.val < done v) : (first v i).val = sent (bodyView v i) :=
  Nat.mod_eq_of_lt ((sent_body h).trans_lt i.2)
/-- The points of a key `ξ'` and of its blind. -/
def guard (i : Fin 16) (g : p.Party) : X.R.L := X.R.ptsL.fill 0 C' ((σ.kit v i).guardKey C' (s.2 i) g) (((σ.kit v i).guard g).2 · |>.1) j
def shade (i : Fin 16) (g : p.Party) : X.R.L := X.R.ptsL.fill 0 C' (s.2 i g).2.2 (((σ.kit v i).guard g).2 · |>.2) j

theorem mask_term (i : Fin 16) : (gathered j v (term C' σ o 0 s j)).2.2.1 i =
    if i.val < (v.steps.map (·.2)).sum then X.R.pr (X.R.ptsL.weight 0 v.list.signers j * σ.masked C' v o i j) else 0 := by
  rw [← sum_masked]
  exact gathered_at (maskAt i) (fun _ => rfl) j v _
theorem guard_step (u : View p) (e : u.list = v.list) (i : Fin 16) (g : p.Party) :
    guardAt i g (spread (.step u) (Label.gather j (.step u) (term C' σ o 0 s j (.step u)))) =
      (if Released u i then (if sent u = i.val ∧ g ∈ keepers v.list.signers then X.R.ptsL.weight 0 v.list.signers j * guard C' σ s j v i g else 0) else 0) +
      ∑ k : Fin 16, if Released u k then (if sent u = i.val ∧ g ∈ keepers v.list.signers then
        X.R.ptsL.weight 0 v.list.signers j * (shade C' σ s j v k g * (σ.masked C' v o k j - X.R.up (reported u k))) else 0) else 0 := by
  obtain ⟨l, toss, steps⟩ := u
  obtain ⟨l', toss', steps'⟩ := v
  obtain rfl : l = l' := e
  set u : View p := ⟨l, toss, steps⟩
  show (if i.val = sent u then fun g => if sent u < done u ∧ g ∈ keepers l.signers then (term C' σ o 0 s j (.step u) l.signers).2.2.1 g else 0 else 0) g = _
  by_cases a : sent u = i.val
  swap
  · rw [if_neg (Ne.symm a)]
    simp only [a, false_and, if_false, ite_self, sum_const_zero, add_zero, Pi.zero_apply]
  rw [if_pos a.symm]
  by_cases b : g ∈ keepers l.signers
  swap
  · simp only [b, and_false, if_false, ite_self, sum_const_zero, add_zero]
  simp only [a, b, and_true, if_true]
  by_cases c : i.val < done u
  · have r : Released u i := ⟨a.le, c⟩
    have f : Fin.ofNat 16 (sent u) = i := Fin.ext (by rw [a]; exact Nat.mod_eq_of_lt i.2)
    rw [if_pos c, if_pos r]
    simp only [term, f, mul_add, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [a]
    rfl
  · rw [if_neg c, if_neg fun r : Released u i => c r.2, zero_add]
    exact (sum_eq_zero fun k _ => if_neg fun r => c ((a.ge.trans r.1).trans_lt r.2)).symm
theorem guard_term (reg : Regular v) (i : Fin 16) (g : p.Party) : (gathered j v (term C' σ o 0 s j)).2.2.2.1 i g =
    if g ∈ keepers v.list.signers then X.R.ptsL.weight 0 v.list.signers j * ((if i.val < done v ∧ first v i = i then guard C' σ s j v i g else 0) +
      ∑ k : Fin 16, if k.val < done v ∧ first v k = i then shade C' σ s j v k g * (σ.masked C' v o k j - X.R.up (reported v k)) else 0) else 0 := by
  refine (gathered_at (guardAt i g) (fun _ => rfl) j v _).trans ?_
  simp only [guard_step C' σ o s j v (upTo v _) rfl]
  rw [List.sum_map_add, After.list_sum_sum, sum_released v i fun u => if sent u = i.val ∧ g ∈ keepers v.list.signers then _ else 0,
    sum_congr rfl fun (k : Fin 16) _ => sum_released v k fun u => if sent u = i.val ∧ g ∈ keepers v.list.signers then
      X.R.ptsL.weight 0 v.list.signers j * (shade C' σ s j v k g * (σ.masked C' v o k j - X.R.up (reported u k))) else 0]
  have e {k : Fin 16} (h : k.val < done v) : sent (bodyView v k) = i.val ↔ first v k = i := by rw [← first_val h, Fin.val_inj]
  by_cases b : g ∈ keepers v.list.signers
  swap
  · simp only [b, and_false, if_false, ite_self, sum_const_zero, add_zero]
  simp only [b, and_true, if_true, mul_add, mul_sum, mul_ite, mul_zero, ite_and]
  refine congrArg₂ _ (if_ctx_congr Iff.rfl (fun h => if_congr (e h) rfl rfl) fun _ => rfl) (sum_congr rfl fun k _ => ?_)
  exact if_ctx_congr Iff.rfl (fun h => if_congr (e h) (by rw [reported_body reg h]) rfl) fun _ => rfl

/-- The sum of the terms under the weights. -/
theorem dot_terms {ε : ℝ} (ok : X.R.Ok ε) (reg : Regular v) (ω : X.Weights) (h : ℕ)
    (mem : ∀ i : Fin 16, X.R.ptsL.weight 0 v.list.signers j * σ.masked C' v o i j ∈ X.R.up.range) :
    let L := X.R.ptsL.weight 0 v.list.signers j; let K := keepers v.list.signers
    (dot ω (below h (gathered j v (term C' σ o 0 s j)))).2 =
      ∑ i : Fin 16 with i.val < done v, (L * ∑ g ∈ K, ω.2.2.2.1 (first v i) g * shade C' σ s j v i g) * (σ.masked C' v o i j - X.R.up (reported v i)) +
      (L * ∑ i : Fin 16 with i.val < (v.steps.map (·.2)).sum, ω.2.2.1 i * σ.masked C' v o i j +
        L * ∑ i : Fin 16 with i.val < done v ∧ first v i = i, ∑ g ∈ K, ω.2.2.2.1 i g * guard C' σ s j v i g) := by
  intro L K
  show ∑ i, ω.2.2.1 i * X.R.up ((gathered j v (term C' σ o 0 s j)).2.2.1 i) + ∑ i, ∑ g, ω.2.2.2.1 i g * (gathered j v (term C' σ o 0 s j)).2.2.2.1 i g = _
  have a : ∑ i, ω.2.2.1 i * X.R.up ((gathered j v (term C' σ o 0 s j)).2.2.1 i) =
      L * ∑ i : Fin 16 with i.val < (v.steps.map (·.2)).sum, ω.2.2.1 i * σ.masked C' v o i j := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [mask_term]
    split_ifs
    · rw [up_pr ok (mem i)]; ring
    · rw [map_zero, mul_zero]
  have b (i : Fin 16) : ∑ g, ω.2.2.2.1 i g * (gathered j v (term C' σ o 0 s j)).2.2.2.1 i g =
      L * (if i.val < done v ∧ first v i = i then ∑ g ∈ K, ω.2.2.2.1 i g * guard C' σ s j v i g else 0) +
      ∑ k : Fin 16, if first v k = i then (if k.val < done v then
        (L * ∑ g ∈ K, ω.2.2.2.1 i g * shade C' σ s j v k g) * (σ.masked C' v o k j - X.R.up (reported v k)) else 0) else 0 := by
    simp only [guard_term C' σ o s j v reg, mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_add, sum_add_distrib]
    refine congrArg₂ _ ?_ ?_
    · split_ifs
      · rw [mul_sum]; exact sum_congr rfl fun g _ => mul_left_comm ..
      · exact sum_const_zero
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      by_cases x : k.val < done v <;> by_cases y : first v k = i <;>
        simp only [x, y, and_self, and_true, and_false, if_true, if_false, mul_zero, sum_const_zero, sum_mul]
      exact sum_congr rfl fun g _ => by ring
  rw [a, sum_congr rfl fun i _ => b i, sum_add_distrib, ← mul_sum, sum_comm, ← sum_filter]
  simp only [sum_ite_eq, mem_univ, if_true, ← sum_filter]
  ring
theorem sum_kept {A : Type} [AddCommMonoid A] (P : Fin 16 → Prop) [DecidablePred P] (f : Fin 16 → A) :
    (((List.finRange 16).filter fun i => decide (P i)).map f).sum = ∑ i with P i, f i := by
  rw [← List.sum_toFinset _ ((List.nodup_finRange 16).filter _), List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq]
theorem signed_snd (j l : p.Party) (x : X.Both) : (signed j l x).2 = signed j l x.2 := by unfold signed; split_ifs <;> rfl
end WideRow
open WideRow

theorem rowWide : RowWide := by
  intro p X Y C C' ε W j d ω mine ψ A z fine ok res reg
  have mem (i : Fin 16) : X.R.ptsL.weight 0 d.view.list.signers j * Setting.masked C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ d.view W.values i j ∈
      X.R.up.range := mul_mem (weight_mem ok.residues _ _) (masked_mem ok.residues C' (res _) (res _) (res _) ..)
  have e := dot_terms C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ W.values
    (W.coin d.view.list.coin, fun i => W.kit (position d.view i).kit) j d.view fine.ok.rings reg ω d.height mem
  have mask (l : p.Party) : handOf Y C' W j .wide (.mask d s(j, l) (some j)) = (W.masks d s(j, l)).2 :=
    (if_pos (Sym2.mem_mk_left j l)).trans (fill_self _ (ok.away j).2.1 _ _)
  dsimp only at e ⊢
  rw [rowSum, After.below_sub, After.dot_sub, Prod.snd_add, Prod.snd_sub, Prod.snd_sum, termsIn, e]
  simp only [onRow, rows, List.map_cons, List.map_nil, RobustTools.Quad.eval, List.map_map, comp_def, mask, sum_kept, signed_snd, Prod.snd_add]
  refine congrArg (fun x => [x]) ?_
  have move (a b t u : X.R.L) : a + (b - t + u) = a + b - t + u := by ring
  exact move _ _ _ _

end RobustTables.Sworn
