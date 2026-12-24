import ExactSeeds.SlotRuns.Statement.Simulator
import ExactSeeds.Witness.Game
/-! # The game on slots can be won

A forger with no bound on its work finds a short key under the public key and signs with it. It makes no ask and no call, so the terms of
runs are 0 for it. The claims on the game count calls and no work, so they leave such a forger to the terms of the stock signer. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open ExactSeeds.Witness (someKey zeroSig zeroSig_accepts)
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_sample)
variable (H : Bytes → Out) (e : Rho → Mat) {Γ : Profile} (G : Engine Γ) (ρ : Rule)

/-- The forger that finds a short key and signs the empty message on the nonce 0. -/
def solver : G.Forger ρ (.plain H e) := fun pk => pure ([], zeroSig H pk.1 (someKey pk) [])
theorem solver_counts (pk) : Counts.Bound ⟨0, 0, 0, 0, 0⟩ (solver H e G ρ pk) := ⟨trivial, trivial, trivial, trivial, trivial⟩
theorem bound_zero (k : ℕ) : G.bound ⟨0, 0, 0, 0, 0⟩ k = 0 := by simp [Engine.bound, Engine.all, Counts.calls]
theorem solver_sure (C : Finset G.H) (cap : ℕ) (strong : Bool) :
    (World.plain H e).Pr (G.game ρ (.plain H e) C cap strong (solver H e G ρ)) = 1 := by
  have key (a : Rho × Mat) (s : Pair) (hs : s ∈ Stock.key.support) :
      (accepts (fixedHash H) 55 (.of a (image a.2 s)) [] (zeroSig H a (someKey (a, image a.2 s)) []) : Plain Prop) = pure True := by
    have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image a.2 s' = image a.2 s := ⟨s, Stock.key_short hs, rfl⟩
    have e : someKey (a, image a.2 s) = h.choose := dif_pos h
    have := zeroSig_accepts H a [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← e] at this
  have : law (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s => sample (unif G.Streams) >>= fun _ =>
      (accepts (fixedHash H) 55 (.of (rho, e rho) (image (e rho) s)) []
        (zeroSig H (rho, e rho) (someKey ((rho, e rho), image (e rho) s)) []) : Plain Prop) >>= fun v =>
          pure (v ∧ if strong then (([] : Bytes), (zeroSig H (rho, e rho) (someKey ((rho, e rho), image (e rho) s)) [])) ∉
            ([] : List (Bytes × Sig)) else ([] : Bytes) ∉ ([] : List Bytes))) True = 1 := by
    rw [← mean_ind_true, law_bind, law_sample, mean_bind]
    refine (mean_congr _ fun rho _ => ?_).trans (mean_const _ _)
    rw [law_bind, law_sample, mean_bind]
    refine (mean_congr _ fun s hs => ?_).trans (mean_const _ _)
    rw [law_bind, law_sample, mean_bind]
    refine (mean_congr _ fun _ _ => ?_).trans (mean_const _ _)
    rw [key (rho, e rho) s hs, LowerBounds.Exact.prog_pure_bind, law_pure, mean_pure]
    exact ind_pos (by cases strong <;> simp)
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_one
/-- **The game on slots can be won.** For every hash, ExpandA, profile, engine, rule and corrupt set, the forger keeps to the counts 0, at
which the terms of runs are 0, and it wins the ordinary and the strong game with chance 1. -/
theorem solver_wins (C : Finset G.H) (cap k : ℕ) (strong : Bool) :
    (∀ pk, Counts.Bound ⟨0, 0, 0, 0, 0⟩ (solver H e G ρ pk)) ∧ G.bound ⟨0, 0, 0, 0, 0⟩ k = 0 ∧
      (World.plain H e).Pr (G.game ρ (.plain H e) C cap strong (solver H e G ρ)) = 1 :=
  ⟨solver_counts H e G ρ, bound_zero G k, solver_sure H e G ρ C cap strong⟩
end ExactSeeds.SlotRuns.Witness
