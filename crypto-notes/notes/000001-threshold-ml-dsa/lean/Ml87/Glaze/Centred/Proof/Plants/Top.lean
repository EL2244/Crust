import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Top` at the constants of ML-DSA-87.
/-! # The hops add up -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}

theorem worth_eq (j k : ℕ) (z : Stock Γ π R₀) (p : Caller π Γ) : mean (Common.unif _) (fun u => worth C z (joint (D := D) (R := R) test C U n Qr j k z u) p) =
    mean (each R fun _ => fullDraw C) fun X => mean (outcomeAt C k z (outside test C n Qr X) (start D R z).2.2 (p.serve (machine test C U n Qr j z X) (start D R z).1))
      (Sum.elim early₁ fun a => ind a.1) := by
  simp only [worth]; rw [mean_comm]
  refine congrArg _ (funext fun X => ?_)
  rw [outcomeAt, mean_bind]
  refine congrArg _ (funext fun u => ((val_serve _ _ p (fun r => ind r.1.1) _ _).symm.trans ?_))
  rw [mean_map]; exact congrArg _ (funext fun r => by cases r <;> rfl)
theorem chance_le_one (j k : ℕ) (A) : chance (D := D) (π := π) R R₀ test C U n Qr j k A ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le _ (fun _ => ind_le_one _) fun _ => ind_le_one _

theorem plants_of (pays : Pays) (costs : Costs) (follows : Follows) (locks : Locks) (forges : Forges) (clashes : Clashes) (seeds : Seeds) (roots : Roots)
    (ordered : Ordered) (sounds : Sounds) (commits : Commits) (writes : Writes) (masks : Masks) (names : Names) (sessions : Sessions) (spread : Spread) (rare : Rare)
    (folds : Folds) : Plants := by
  intro Γ π D test C U n Qr R R₀ A row lt un sub cnt
  obtain ⟨paid, few⟩ := costs Γ π D test C U n Qr R R₀ A row lt un sub cnt
  refine ⟨?_, few⟩
  have sz := Keys.sizes row
  have small : #C < Γ.ρ.T := (card_le_card sub).trans_lt (by have := sz.pos; rw [U.2]; omega)
  set Q := calls n Γ.ρ.N
  let a : ℝ≥0∞ := Q / 2 ^ 256; let b : ℝ≥0∞ := Q ^ 2 / 2 ^ 512
  let w (j k) (z : Stock Γ π R₀) := mean (Common.unif _) fun u => worth C z (joint (D := D) (R := R) test C U n Qr j k z u) (caller R R₀ test C n Qr A z)
  have safe (j z) : w j 0 z ≤ w j 5 z + (4 * a + 3 * b) ∧ w j 5 z ≤ w j 0 z + (4 * a + 3 * b) := by
    let out (k X) := outcomeAt C k z (outside (D := D) test C n Qr X) (start D R z).2.2 ((caller R R₀ test C n Qr A z).serve (machine test C U n Qr j z X) (start D R z).1)
    have near (X) : Near (4 * a + 3 * b) (out 5 X) (out 0 X) := by
      have cost := (paid z).serve (pays Γ π D test C U n Qr R R₀ j z X) (start D R z).1
      have := ((((roots Γ π R₀ C z _ _ _ _ (outside (D := D) test C n Qr X) (start D R z).2.2 _ Q sz lt small cost).trans (seeds Γ π R₀ C z _ _ _ _ _ _ _ Q sz lt small cost)).trans
        (clashes Γ π R₀ C z _ _ _ _ _ _ _ Q sz lt small cost)).trans (forges Γ π R₀ C z _ _ _ _ _ _ _ Q sz lt small cost)).trans
        (locks Γ π R₀ C z _ _ _ _ _ _ _ Q sz lt small cost)
      convert this using 1
      simp only [a, b, mul_div_assoc]; push_cast; ring
    have one (r : Bool ⊕ Prop × Mach π D R) : Sum.elim early₁ (fun a => ind a.1) r ≤ 1 := by cases r <;> exact ind_le_one _
    simp only [w, worth_eq]; rw [← mean_add_const, ← mean_add_const (each ..)]
    exact ⟨mean_mono _ fun X _ => (near X).symm _ one, mean_mono _ fun X _ => near X _ one⟩
  have mid (z) : w 0 5 z ≤ w 7 5 z + (2 * a + R * a + 9 * b) := by
    rw [← mean_add_const]
    refine mean_mono _ fun u _ => ?_
    have hop {j loss} (h : Hop j loss) := h Γ π D test C U n Qr R R₀ z u _ Q row lt un sub (paid z)
    refine (ordered Γ π D test C U n Qr R R₀ A row lt un sub cnt z u).trans ((sounds Γ π D test C U n Qr R R₀ z u _ Q row lt un sub (paid z)).trans ?_)
    refine (add_le_add_left ((hop commits).trans (add_le_add_left ((hop writes).trans (add_le_add_left ((hop masks).trans (add_le_add_left ((hop names).trans
      (add_le_add_left ((hop sessions).trans (add_le_add_left (hop (rare spread)) _)) _)) _)) _)) _)) _).trans_eq ?_
    simp only [a, b, mul_div_assoc]; ring
  have all : chance R R₀ test C U n Qr 0 0 A ≤ chance R R₀ test C U n Qr 7 0 A + (10 * a + R * a + 16 * b) := by
    rw [chance, chance, ← mean_add_const]
    refine mean_mono _ fun z _ => (safe 0 z).1.trans ((add_le_add_left ((mid z).trans (add_le_add_left (safe 7 z).2 _)) _).trans ?_)
    exact le_trans (le_add_right (le_refl _) : _ ≤ _ + b) (le_of_eq (by ring))
  have fin : 10 * a + R * a + 16 * b ≠ ⊤ := by simp only [a, b]; finiteness
  refine (follows Γ π D test C U n Qr R R₀ A row lt un sub cnt).trans ((toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one ..)) fin all).trans
    (add_le_add (folds Γ π D test C U n Qr R R₀ A row lt un sub cnt) (le_of_eq ?_)))
  rw [ENNReal.toReal_add (by simp only [a]; finiteness) (by simp only [b]; finiteness), ENNReal.toReal_add (by simp only [a]; finiteness) (by simp only [a]; finiteness)]
  have e : (n.q + 2 ^ (Γ.ρ.N + 3) * (n.qM + 1) : ℝ) = Q := by simp [Q, calls]
  simp [a, b, generationLoss, mul_div_assoc, e]

end Glaze.Game.Generated.Plants
