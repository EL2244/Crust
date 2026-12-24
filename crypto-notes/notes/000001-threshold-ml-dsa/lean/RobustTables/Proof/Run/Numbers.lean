import RobustTables.Statement.Run.Game
import Common.Tools.Law

/-! # The run for `u`: the bound in numbers -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
open MoulinCores (bits)

theorem pr_random (x : P Prop) : Pr x = (Env.random fun _ : Bytes => unif Out).Pr x := by
  rw [Pr, Env.Pr, law_eq_lazy, Env.law_random]

theorem pr_draws {α β : Type} (E : Firm.Hashing) (l : PMF α) (l' : α → PMF β) (x y : α → β → P Prop) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a b, E.Pr (x a b) ≤ E.Pr (y a b) + e) :
    E.Pr (do let a ← sample l; let b ← sample (l' a); x a b) ≤ E.Pr (do let a ← sample l; let b ← sample (l' a); y a b) + e := by
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) he ?_
  simp only [Env.law_sample_seq, ← mean_ind_true, mean_bind, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun b _ => ?_
  rw [mean_add_const, mean_ind_true, mean_ind_true, ← E.ofReal_pr, ← E.ofReal_pr, ← ENNReal.ofReal_add (E.pr_nonneg _) he]
  exact ENNReal.ofReal_le_ofReal (h a b)

set_option exponentiation.threshold 600 in
theorem price_le {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (hN : p.N ≤ 25)
    (hl : 2 ^ 256 ≤ Y.least) (hd : 2 ^ 512 ≤ Fintype.card Y.Dg) : Y.price C (2 ^ 128) (2 ^ 120) ≤ bits 123 := by
  have l : (2 : ℝ) ^ 256 ≤ Y.least := by exact_mod_cast hl
  have d : (2 : ℝ) ^ 512 ≤ Fintype.card Y.Dg := by exact_mod_cast hd
  have n : Fintype.card p.Party ≤ 25 := by simpa using hN
  have s : Fintype.card Salt = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have b : (Y.tallying C).commits.bound ⟨2 ^ 128, 2 ^ 128, 2 ^ 120, 2 ^ 120, 2 ^ 120⟩ ≤ .ofReal (2 / 2 ^ 128) := by
    have t : (Y.tallying C).commits.tries ⟨2 ^ 128, 2 ^ 128, 2 ^ 120, 2 ^ 120, 2 ^ 120⟩ ≤ 2 ^ 128 + 25 * 2 ^ 120 := by
      unfold Committing.tries; dsimp only; gcongr
    have a : (Y.tallying C).commits.all ⟨2 ^ 128, 2 ^ 128, 2 ^ 120, 2 ^ 120, 2 ^ 120⟩ ≤ 2 ^ 133 := by
      unfold Committing.all; dsimp only
      calc _ ≤ (2 ^ 128 + 25 * 2 ^ 120) + 2 ^ 120 + (25 + 1) * (2 ^ 128 + 2 ^ 120) + 2 ^ 120 := by gcongr
        _ ≤ _ := by norm_num
    unfold Committing.bound
    calc _ ≤ ((2 ^ 120 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) + (2 ^ 128 + 25 * 2 ^ 120 : ℕ) / (2 ^ 256 : ℕ) + ((2 ^ 133 : ℕ) : ℝ≥0∞) ^ 2 / (2 ^ 512 : ℕ) := by
          refine add_le_add (add_le_add (ENNReal.div_le_div le_rfl (Nat.cast_le.2 hl)) (ENNReal.div_le_div (Nat.cast_le.2 t) (Nat.cast_le.2 s.ge)))
            (ENNReal.div_le_div (pow_le_pow_left' (Nat.cast_le.2 a) 2) (Nat.cast_le.2 hd))
      _ ≤ _ := by
          rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_natCast (_ + _),
            ← ENNReal.ofReal_natCast (_ ^ 2), ← ENNReal.ofReal_natCast (2 ^ 512), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : bits 123 = 1 / 2 ^ 123 := by
    rw [bits, Real.rpow_neg (by norm_num), one_div]; norm_num
  rw [e, price]
  calc _ ≤ ((2 ^ 128 : ℕ) + (2 ^ 120 : ℕ) : ℝ) * (14 / 2 ^ 256) + 3 * ((2 ^ 128 : ℕ) + (2 ^ 120 : ℕ)) ^ 2 / 2 ^ 512 + 2 / 2 ^ 128 := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) b
    _ ≤ _ := by norm_num

end RobustTables.Run
namespace RobustTables
open Common Firm Firm.Course

theorem runNumbers_of (step : RunStep) (base : InNumbers) : RunNumbers := by
  refine ⟨fun p X Y _ _ d C U Q ε a P h h' m fine ok least fits dev cap calls => ?_, fun p X Y _ _ C => Run.price_le Y C⟩
  have one (key w) := step p X Y C U Q ε (MoulinTables.drawn 17 d) key _ (P w) (fun y W _ => forged key W.desk.book y)
    (Env.random fun _ : Bytes => unif Out) h h' m fine ok least (calls w)
  refine le_trans ?_ (add_le_add_right (base.1 p X d C U.1 Q ε a (fun w => unrun U (P w)) h h' m fine fits dev cap fun w => (one default w).2) _)
  rw [add_comm, Run.pr_random, Run.pr_random]
  exact Run.pr_draws _ _ _ _ _ (by unfold price; positivity) fun key w => (one key w).1
/-- The step for each key, summed over the key and its masked values, with the test for a forgery. -/
theorem runReduces_of (step : RunStep) : RunReduces := by
  intro p X Y _ _ C U Q ε ν P h h' m fine ok least calls
  have one (key w) := step p X Y C U Q ε ν key _ (P w) (fun y W _ => forged key W.desk.book y)
    (Env.random fun _ : Bytes => unif Out) h h' m fine ok least (calls w)
  refine ⟨?_, fun w => (one default w).2⟩
  rw [add_comm, Run.pr_random, Run.pr_random]
  exact Run.pr_draws _ _ _ _ _ (by unfold price; positivity) fun key w => (one key w).1
attribute [local irreducible] Law.Calls in
/-- The price of the run, and then the bound in lattice problems at the adversary against the ideal run. -/
theorem runToLattices_of (step : RunStep) (base : ToLattices) : RunToLattices := by
  intro p X Y _ _ d C U Q ε a P h h' m fine ok least fits dev cap calls
  have x := runReduces_of step p X Y C U Q ε (MoulinTables.drawn 17 d) P h h' m fine ok least calls
  have y := base p X d C U.1 Q ε a (fun w => unrun U (P w)) h h' m fine fits dev cap x.2
  exact ⟨x.1.trans (add_le_add_right y.1 _), y.2⟩

end RobustTables
