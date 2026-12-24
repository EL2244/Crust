import HelpedWhiteout.Proof.NonceRuns
import Flurry.Proof.PoolTop
import Flurry.Proof.HintAll
/-! # The key hides, from statistical deferral and the bridge -/
noncomputable section
namespace HelpedWhiteout.Nonces
open Common Flurry Classical Function
variable {I : Type} {ρ : Row} {π1 π2 a1 a2 : ℝ} {D : Player I Prop} {n : ℕ}

theorem pr_congr {p p' : P Prop} (e : p.Same p') : Pr p = Pr p' := by
  rw [Common.Pr, Common.Pr, law_eq_lazy, law_eq_lazy, e.lazy_eq]
variable (ρ π1 π2 D) in
/-- The player of the pool, which draws the secret itself. -/
def toPool : Pool.Player I := fun A =>
  sample (gauss₂ π1 π2) >>= fun s => Prod.fst <$> (D A (image A s)).serve (pooled ρ s) .empty
theorem pool_eq (ν : ℕ) : Pool.chance (fun _ => ρ) ν (toPool ρ π1 π2 D) = Pr (sample (unif Mat) >>= fun A =>
    sample (gauss₂ π1 π2) >>= fun s => Flurry.beside (Pool.world (fun _ => ρ) ν A)
      (Prod.fst <$> (D A (image A s)).serve (pooled ρ s) .empty) .empty) := rfl
variable (calls : ∀ A t, Law.Calls Sum.isRight (D A t) n)
include calls
theorem chance_eq : chance ρ π1 π2 D = Pool.chance (fun _ => ρ) 0 (toPool ρ π1 π2 D) :=
  (pr_congr (.right _ fun A => .right _ fun s => real_same (calls _ _) A s)).trans (pool_eq 0).symm
variable (keeps : (2 < ρ.σ1 ∧ 2 < ρ.σ2) ∧
  ρ.B / (ρ.σ1 ^ 2 - 4) < 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) < 1 / a2 ^ 2 - 1 / π2 ^ 2)
include keeps
theorem pool_machine : Pool.chance (fun _ => ρ) n (toPool ρ π1 π2 D) = (machine ρ π1 π2 a1 a2).chance True (deferred ρ D) := by
  rw [pool_eq]
  refine pr_congr (.right _ fun A => .symm ((Prog.Same.sample_bind _ _ _).trans (.right _ fun s => ?_)))
  rw [if_pos trivial]
  refine (Prog.Same.sample_bind _ _ _).trans ((Prog.Same.sample_pure _ _).trans ((Prog.Same.sample_pure _ _).trans ?_))
  rw [deferred_eq]
  exact (machine_same (calls _ _) s keeps).trans (late_same (calls _ _) A s).symm
theorem machine_ideal : (machine ρ π1 π2 a1 a2).chance False (deferred ρ D) = ideal ρ π1 π2 D := by
  refine pr_congr (.right _ fun A => ((Prog.Same.sample_bind _ _ _).trans (.trans (.right _ fun s => ?_)
    (Prog.Same.sample_swap (gauss₂ π1 π2) (unif (Vec 6 Fq)) fun s t => apart ρ D s A t))))
  rw [if_neg not_false]
  refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun t => (Prog.Same.sample_pure _ _).trans ?_)
  rw [deferred_eq, apart_eq]
  exact machine_same (calls _ _) s keeps
omit calls keeps
theorem hidden_of (smoothed : Pool.Smoothed) (bridge : Bridge) : Hidden := by
  rintro I ρ π1 π2 a1 a2 η keeps ⟨h0, s1, s2, ev, l1, l2, w1, w2⟩ D n calls
  have wide : 2 < ρ.σ1 ∧ 2 < ρ.σ2 := keeps.1.1 0
  have one := smoothed I (fun _ => ρ) η s1 s2 h0 ev l1 l2
    (fun _ => ⟨⟨two_pos.trans wide.1, w1⟩, two_pos.trans wide.2, w2⟩) (toPool ρ π1 π2 D) n
  have two := bridge _ keeps.1 (deferred ρ D) n fun A t => deferred_calls ρ (calls A t)
  rw [← pool_machine calls ⟨wide, keeps.2⟩, machine_ideal calls ⟨wide, keeps.2⟩] at two
  rw [chance_eq calls, terms, add_comm (n * η)]
  exact one.trans (mul_le_mul_of_nonneg_left (add_le_add two le_rfl) (Real.exp_pos _).le)
theorem hidden : Hidden := hidden_of Pool.smoothed Flurry.bridge
end HelpedWhiteout.Nonces
