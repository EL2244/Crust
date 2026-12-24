import Graupel.Adaptive.Keygen.Proof.Made.GuessesRun
/-! # Keys from the KEM: with a uniform secret the solver accepts with chance q over the number of secrets at most -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open scoped ENNReal
namespace Guess
variable {T N n : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {Z ε : Type} {V : Z → Type}
variable (T n J loads F V) in
/-- The game of RoundsKeyed under a program that also makes the calls V. -/
def low (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) : (x : RoundsKeyed.Call T J (2 * n) F ⊕ Z) →
    RoundsKeyed.Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F → Prog (Z ⊕ RoundsKeyed.Cell N) (Two V RoundsKeyed.Cell.Ans)
      (Two (RoundsKeyed.Call.Ans T J _ F) V x × RoundsKeyed.Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F)
  | .inl x, u => (step T J loads F n K s x u).via fun y => call (R := Two V RoundsKeyed.Cell.Ans) (.inr y)
  | .inr z, u => (·, u) <$> call (Sum.inl z)
theorem running_eq (g : (z : Z) → ε → PMF (V z × ε)) (e : ε) {α : Type} (X : Crs (Base N) → Low T n J F Z V α) (φ : α → ℝ≥0∞) :
    mean (lawWith g (running T J loads F n X) e) (fun r => φ r.1) =
      mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (Moulin.Engine.distM 0 Moulin.Engine.crs) fun s =>
        mean (lawWith (Common.under (Common.under g (keeps RoundsKeyed.Cell.law)) (low T n J loads F V K s)) (X s)
          ((.start _, .start T J _ F), fun _ => none, e)) fun r => φ r.1 := by
  rw [running, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq]
  refine mean_congr _ fun K _ => ?_
  rw [Net.mean_draws]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_map, mean_lawWith_serve]
  congr 3
  funext x u
  cases x <;> rfl
theorem last_le {K₀ : Type} [Fintype K₀] [Nonempty K₀] (q : ℕ) (m : ℕ × Prop) :
    mean (unif K₀) (fun u => ind (m.2 ∨ (Fintype.equivFin K₀ u).val < q - m.1)) ≤ ending q K₀ m := by
  unfold ending
  split_ifs with h
  · exact mean_ind_le_one ..
  simp only [h, false_or]
  refine mean_unif_set {u | (Fintype.equivFin K₀ u).val < q - m.1} _ ?_
  rw [← (Fin.val_injective.comp (Fintype.equivFin K₀).injective).encard_image, ← Finset.card_range (q - m.1), ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard (by rintro _ ⟨u, h, rfl⟩; exact Finset.mem_coe.2 (mem_range.2 (by simpa using h)))
theorem solver_le {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} {A : Adversary T J F n κ} {q : ℕ} (s : Slot N n)
    {o : Call T J F n κ → Bool} (ho : ∀ a l, o (.half a l) = true) (few : ∀ x, Law.Calls o (A x) q) (top : q ≤ Fintype.card K₀)
    (g : (z : Empty ⊕ κ.CT) → ε → PMF (Two Nothing (fun _ => Option K₀) z × ε)) (e : ε) (ek : κ.EK) (x : κ.CT) :
    mean (unif K₀) (fun u => mean (lawWith g (toKem T J loads F n κ q s A (ek, x, u)) e) fun r => ind r.1) ≤ (q : ℝ≥0∞) / Fintype.card K₀ := by
  simp only [toKem, mean_lawWith_sample_seq]
  refine (mean_comm ..).trans_le (mean_le _ fun k' _ => (mean_comm ..).trans_le (mean_le _ fun base _ => ?_))
  refine (mean_mono _ fun u _ => (mean_lawWith_seq ..).trans_le ((mean_mono _ fun r _ => ?_).trans_eq
    (running_eq g _ _ fun r : _ × Desk n κ N × ℕ × Prop => ending q K₀ r.2.2))).trans ?_
  · exact (mean_lawWith_sample_seq ..).trans_le ((mean_congr _ fun _ _ => mean_lawWith_pure ..).trans_le (last_le q r.1.2.2))
  refine (mean_comm ..).trans_le (mean_le _ fun K _ => (mean_comm ..).trans_le (mean_le _ fun y _ => ?_))
  simp only [mean_lawWith_serve]
  have same (u : K₀) : (fun z => (update base s (x, u) z).1) = fun z => (capAt base s x default z).1 := funext (cap_fst u)
  simp only [same]
  exact whole (base := base) (s := s) (y₀ := x) ho top (few _) _
end Guess
open Guess
theorem guesses : Guesses := fun T N J loads E F _ n K₀ _ _ κ A _ q s few => by
  have pos : (0 : ℝ) < Fintype.card K₀ := by exact_mod_cast Fintype.card_pos
  by_cases top : q ≤ Fintype.card K₀
  swap
  · exact (Env.pr_le_one ..).trans ((one_le_div pos).2 (by exact_mod_cast (not_le.1 top).le))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    accepts, Env.ofReal_pr, Env.law_true]
  exact (mean_pure ..).trans_le ((mean_lawWith_sample_seq ..).trans_le (mean_le _ fun k _ => (mean_lawWith_sample_seq ..).trans_le
    (mean_le _ fun x _ => (mean_lawWith_sample_seq ..).trans_le ((mean_congr _ fun u _ => congrArg (mean · _) (lawWith_via ..)).trans_le
      (solver_le s (fun _ _ => rfl) few top _ _ k.1 x.1)))))
end Graupel.Adaptive.Keygen.Made
