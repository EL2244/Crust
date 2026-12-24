import Pingo.Game.Inner.Base

/-! # Pingo: uniform tables, and covers that are drawn at their first use -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common
open scoped ENNReal
variable {Γ : Family} {ι κ X : Type}

/-- One cell of a uniform table may be drawn afresh. -/
theorem mean_cell [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (i : ι) (g : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) g = mean (unif (ι → X)) fun V => mean (unif X) fun u => g (update V i u) := by
  let e : (ι → X) × X ≃ (ι → X) × X := Function.Involutive.toPerm (fun z => (update z.1 i z.2, z.1 i)) fun z => by simp
  have h := mean_unif_equiv e fun z => g z.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  exact h.symm
/-- One cell of one row. -/
theorem mean_cell₂ [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype X] [Nonempty X] (i : ι) (k : κ)
    (g : (ι → κ → X) → ℝ≥0∞) : mean (unif (ι → κ → X)) g =
      mean (unif (ι → κ → X)) fun V => mean (unif X) fun u => g (update V i (update (V i) k u)) := by
  rw [mean_cell i g, mean_cell i fun V => mean (unif X) fun u => g (update V i (update (V i) k u))]
  refine congrArg _ (funext fun V => ?_)
  rw [mean_cell k]
  simp only [update_self, update_idem]
/-- A uniform value meets a given one rarely. -/
theorem mean_hit (a b : Sd) : mean (unif Sd) (fun u => ind (a - u = b)) ≤ 1 / 2 ^ 384 := by
  have : ∀ u, (a - u = b) = (u = a - b) := fun u => propext ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
  simp only [this, mean_ind_eq, unif_apply, one_div]
  exact (congrArg _ card_Seed).le

/-- The state with the covers toward `j` from the places in `A` drawn, by the table `W` where they were missing. -/
def drawn (s : Truth Γ) (ct : Dig) (j : Place Γ) (A : Place Γ → Prop) (W : Place Γ → Sd) : Truth Γ :=
  { s with cover := fun c a b => if (c, b) = (ct, j) ∧ A a then some ((s.cover c a b).getD (W a)) else s.cover c a b }
theorem mean_covers {σ : Type} (h : (x : Bytes) → σ → PMF (Out × σ)) (ct : Dig) (j : Place Γ) (A : Place Γ → Prop) [DecidablePred A]
    (ps : List (Place Γ)) (nd : ps.Nodup) (r : Sd) (s : Truth Γ) (t : σ) (F : (Sd × Truth Γ) × σ → ℝ≥0∞) :
    mean (lawWith h (ps.foldlM (fun r p => if A p then (fun u => (r.1 + u.1, u.2)) <$> covering ct p j r.2 else pure r) (r, s)) t) F =
    mean (unif (Place Γ → Sd)) fun W => F ((r + ∑ p, if p ∈ ps ∧ A p then (s.cover ct p j).getD (W p) else 0,
      drawn s ct j (fun a => a ∈ ps ∧ A a) W), t) := by
  induction ps generalizing r s with
  | nil => simp [drawn]
  | cons p ps ih =>
    obtain ⟨hp, nd⟩ := List.nodup_cons.1 nd
    have split : ∀ f : Place Γ → Sd, A p → (∑ q, if q ∈ p :: ps ∧ A q then f q else 0) = f p + ∑ q, if q ∈ ps ∧ A q then f q else 0 := by
      intro f ha
      rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ (fun q => if q ∈ ps ∧ A q then f q else 0) (mem_univ p)]
      simp only [List.mem_cons, true_or, ha, and_self, if_true, hp, false_and, if_false, zero_add]
      refine congrArg _ (sum_congr rfl fun q hq => ?_)
      simp [ne_of_mem_erase hq]
    rw [List.foldlM_cons, mean_lawWith_seq]
    by_cases ha : A p
    · simp only [ha, if_true, mean_lawWith_map, split _ ha]
      cases hc : s.cover ct p j with
      | some u =>
        rw [covering, hc]
        simp only [Option.elim, mean_lawWith_pure, ih nd, Option.getD_some, add_assoc]
        refine congrArg _ (funext fun W => ?_)
        congr 3
        simp only [drawn]; congr 1; funext c a b
        by_cases e : (c, b) = (ct, j) ∧ a = p
        · obtain ⟨e, rfl⟩ := e; cases e; simp [hc]
        · by_cases e' : (c, b) = (ct, j)
          · have : a ≠ p := fun h => e ⟨e', h⟩
            cases e'; simp [this]
          · simp only [e', false_and, if_false]
      | none =>
        rw [covering, hc]
        simp only [Option.elim, mean_lawWith_map, mean_lawWith_sample, ih nd, Option.getD_none, add_assoc]
        rw [mean_comm]; symm; rw [mean_cell p]; symm
        refine congrArg _ (funext fun W => congrArg _ (funext fun u => ?_))
        have ne : ∀ q ∈ ps, q ≠ p := fun q hq e => hp (e ▸ hq)
        refine congrArg F (Prod.ext (Prod.ext ?_ ?_) rfl)
        · simp only [update_self]
          refine congrArg (r + ·) (congrArg (u + ·) (sum_congr rfl fun q _ => ?_))
          by_cases hq : q ∈ ps
          · simp [ne q hq]
          · simp [hq]
        · simp only [drawn]; congr 1; funext c a b
          by_cases e : (c, b) = (ct, j) ∧ a = p
          · obtain ⟨e, rfl⟩ := e; cases e; simp [hc, hp, ha]
          · by_cases e' : (c, b) = (ct, j)
            · have : a ≠ p := fun h => e ⟨e', h⟩
              cases e'; simp [this]
            · have : (c, a, b) ≠ (ct, p, j) := fun h => e' (by cases h; rfl)
              simp only [e', this, false_and, if_false]
    · simp only [ha, if_false, mean_lawWith_pure, ih nd]
      have : ∀ q, (q ∈ p :: ps ∧ A q) = (q ∈ ps ∧ A q) := fun q => by
        by_cases e : q = p
        · simp [e, ha]
        · simp [e]
      simp only [this]
end Pingo.Game.Replies
