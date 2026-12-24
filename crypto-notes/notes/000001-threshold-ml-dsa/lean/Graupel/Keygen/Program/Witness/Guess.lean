import Graupel.Keygen.Program.Main
/-! # A later protocol with a small right side

This protocol keeps one share of a MAC key, and the adversary wins if it names the share. Over the ideal engine that is a
blind guess in F, which has P ^ 3 elements, about 2 ^ 131.7. So the bound of OnNetwork has a small last term here. -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Whole
open Moulin (F)
open Moulin.Engine (soundnessError factor)
open scoped ENNReal
variable (N : ℕ) (C : Finset Party)

/-- The protocol keeps the share of the long row's MAC key that the least honest party got at the last entry. -/
def guess : Host F := ⟨Option F, Empty, Empty, Unit, Empty.elim, Empty.elim, fun x => x.elim, pure ((), none),
  fun x => x.elim, fun x _ => pure (some (x (lead N C)).2.1.1), fun a s => pure (s = some a)⟩
/-- **Over the ideal engine** no adversary names the share with a chance above 1 / |F|, in any number of sessions. -/
def Guess : Prop := ∀ N C (A : (guess N C).Adversary), everyChance (guess N C) N C A ≤ 1 / Fintype.card F
/-- **Control.** The game can be won. One session and any fixed answer win with the chance 1 / |F|. -/
def Guessed : Prop := ∀ N C (σ : Names) (a : F),
  everyChance (guess N C) N C (fun _ => .ask (.inr σ) fun _ => .ret a) = 1 / Fintype.card F
/-- **On the lattice engine** the chance is at most the engine's terms, with 1 / |F| in place of the ideal game. -/
def GuessOnNetwork : Prop := ∀ T N C R n (A : Attacker (guess N C) T N C R), Sized T N C →
  let ρ := rules T N C R n; let P := (draw (guess N C) T N C R).after layout
  (((rest (guess N C) T N C R).after layout).real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError n +
    factor n * (P.hidingTerms ρ A + 1 / Fintype.card F)

/-- The chance of a win from the state s. -/
def win (A : Prog ((guess N C).Q ⊕ Names) (Tamper.Named (guess N C).R Names) F) (s : Option F) : ℝ≥0∞ :=
  mean (lazy (guess N C).ν ((A.serve (every (guess N C) N C) s).bind fun r => (guess N C).last r.1 r.2) fun _ => none) ind
theorem chance_eq (A) : everyChance (guess N C) N C A = (win N C (A ()) none).toReal := by
  rw [everyChance, Env.Pr, Env.law_random, ← mean_ind_true]; rfl
/-- A session sets the state to the new share. -/
theorem win_named (σ k s) : win N C (.ask (.inr σ) k) s =
    mean Drawn.law fun d => win N C (k ()) (some (handed N C σ d.whole (lead N C)).2.1.1) := mean_bind ..
/-- The new share is the uniform key less the named shares. -/
theorem fresh (σ : Names) (a : F) : mean Drawn.law (fun d => ind (some (handed N C σ d.whole (lead N C)).2.1.1 = some a)) =
    (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simp only [handed, if_true, Prod.fst_sub, Prod.snd_sub, Option.some.injEq, sub_eq_iff_eq_add, Drawn.law, Drawn.whole,
    mean_bind', mean_pure', mean_const, mean_ind_eq, unif_apply]
/-- The adversary never sees the state. So the bound holds from each law μ of the state under which every guess is blind. -/
theorem hidden (A) (μ : PMF (Option F)) (h : ∀ a, mean μ (fun s => ind (s = some a)) ≤ (Fintype.card F : ℝ≥0∞)⁻¹) :
    mean μ (win N C A) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  induction A generalizing μ with
  | ret a => exact (mean_congr μ fun _ _ => mean_pure ..).trans_le (h a)
  | draw p k ih => exact ((mean_congr μ fun _ _ => mean_bind ..).trans (mean_comm ..)).trans_le (mean_le p fun b _ => ih b μ h)
  | ask x k ih =>
    rcases x with x | σ
    · exact x.elim
    refine mean_le μ fun s _ => ((win_named N C σ k s).trans (mean_map ..).symm).trans_le (ih () _ fun a => ?_)
    rw [mean_map, fresh]

theorem guess_small : Guess := fun N C A => by
  have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) ((mean_pure ..).ge.trans
    (hidden N C (A ()) (.pure none) fun a => by simp only [mean_pure, reduceCtorEq, ind_false, zero_le]))
  rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div, ← chance_eq] at this
theorem guessed : Guessed := fun N C σ a => by
  rw [chance_eq, win_named, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv, ← fresh N C σ a]
  exact congrArg _ (mean_congr _ fun _ _ => mean_pure ..)
theorem guess_on_network : GuessOnNetwork := fun T N C R n A h => (Main.on_network _ _ T N C R n A h).trans <| by
  have : 0 ≤ factor n := (Real.exp_pos _).le
  gcongr
  exact guess_small N C _
end Graupel.Keygen.Program.Witness
