import RobustTables.Proof.Run.Plan

/-! # The run for `u`: masks that serve once give uniform values -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
section
variable {B K D M α : Type} [AddCommGroup M] [Fintype M] {part : K → M →+ M} {fn : D → M → M}

/-- The law of the masks does not change when a part that may serve is shifted. -/
def Steady (part : K → M →+ M) (L : PMF (B → M)) (S : Set (B × K)) : Prop :=
  ∀ b k, (b, k) ∈ S → ∀ δ (φ : (B → M) → ℝ≥0∞), mean L (fun ρ => φ (update ρ b (ρ b + part k δ))) = mean L φ

omit [Fintype M] in
theorem Steady.strike (orth : ∀ k k' δ, k ≠ k' → part k (part k' δ) = 0) {L : PMF (B → M)} {S : Set (B × K)} (h : Steady part L S) (b : B) (k : K) :
    Steady part (L.map fun ρ => update ρ b (ρ b - part k (ρ b))) (S \ {(b, k)}) := by
  intro b' k' hk δ φ
  rw [mean_map, mean_map, ← h b' k' hk.1 δ fun ρ => φ (update ρ b (ρ b - part k (ρ b)))]
  refine mean_congr _ fun ρ _ => congrArg φ ?_
  by_cases e : b' = b
  · subst e
    have ne : k ≠ k' := fun e => hk.2 (by rw [e]; rfl)
    simp only [update_self, update_idem, map_add, orth _ _ _ ne, add_zero]
    congr 1; abel
  · rw [update_of_ne e, update_of_ne (Ne.symm e), update_comm e]

theorem Steady.fresh {L : PMF (B → M)} {S : Set (B × K)} (h : Steady part L S) (b : B) :
    Steady part (L.bind fun ρ => (unif M).map (update ρ b)) (S ∪ {y | y.1 = b}) := by
  intro b' k' hk δ φ
  simp only [mean_bind, mean_map]
  by_cases e : b' = b
  · subst e
    refine mean_congr _ fun ρ _ => ?_
    simp only [update_self, update_idem]
    exact mean_unif_equiv (Equiv.addRight (part k' δ)) fun μ => φ (update ρ b' μ)
  · rw [← h b' k' (hk.resolve_right e) δ fun ρ => mean (unif M) fun μ => φ (update ρ b μ)]
    refine mean_congr _ fun ρ _ => mean_congr _ fun μ _ => congrArg φ ?_
    rw [update_of_ne e, update_comm e]

theorem eager_late (idem : ∀ k δ, part k (part k δ) = part k δ) (orth : ∀ k k' δ, k ≠ k' → part k (part k' δ) = 0)
    (x : Prog (Cell B K D) (Cell.Val M) α) (φ : α → ℝ≥0∞) (L : PMF (B → M)) (S : Set (B × K)) (h : Steady part L S) :
    mean L (fun ρ => mean (lawWith (eager part fn) x (ρ, S)) fun r => φ r.1) = mean (lawWith (late part) x ()) fun r => φ r.1 := by
  induction x generalizing L S with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_congr _ fun b _ => ih b L S h
  | ask c k ih =>
    cases c with
    | fresh b =>
      simp only [lawWith, mean_bind, eager, late, mean_map, mean_pure]
      rw [← ih () _ _ (h.fresh b)]
      simp only [mean_bind, mean_map]
    | read b c d =>
      simp only [lawWith, mean_bind, eager, late, mean_map]
      by_cases o : (b, c) ∈ S ∧ Hides part c (fn d)
      · simp only [if_pos o, mean_pure]
        set ψ : M → (B → M) → ℝ≥0∞ := fun v ρ => mean (lawWith (eager part fn) (k v) (ρ, S \ {(b, c)})) fun r => φ r.1
        calc mean L (fun ρ => ψ (part c (fn d (ρ b))) (update ρ b (ρ b - part c (ρ b))))
            = mean (unif M) fun δ => mean L fun ρ => ψ (part c (fn d (ρ b + part c δ))) (update ρ b (ρ b - part c (ρ b))) := by
              rw [← mean_const (unif M) (mean L _)]
              refine mean_congr _ fun δ _ => ?_
              rw [← h b c o.1 δ]
              refine mean_congr _ fun ρ _ => ?_
              simp only [update_self, update_idem, map_add, idem, add_sub_add_right_eq_sub]
          _ = mean (unif M) fun δ => mean L fun ρ => ψ (part c δ) (update ρ b (ρ b - part c (ρ b))) := by
              rw [mean_comm, mean_comm (unif M)]
              refine mean_congr _ fun ρ _ => ?_
              have := congrArg (mean · fun v => ψ v (update ρ b (ρ b - part c (ρ b)))) (o.2 (ρ b))
              simpa only [mean_map] using this
          _ = _ := mean_congr _ fun δ _ => by rw [← ih (part c δ) _ _ (h.strike orth b c), mean_map]
      · simp only [if_neg o, mean_map]
        rw [mean_comm]
        exact mean_congr _ fun δ _ => ih _ L S h
end

theorem cells : Cells := fun _ _ _ _ _ _ part fn idem orth _ x => ext_mean fun φ => by
  rw [mean_map, mean_map, ← eager_late (fn := fn) idem orth x φ (.pure 0) ∅ fun _ _ h => h.elim, mean_pure]

end RobustTables.Run
