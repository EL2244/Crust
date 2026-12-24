import Gyre.Band.Circuit.Released.Proof.Top
import Gyre.Band.Circuit.Proof.Reduce
import Gyre.Circuit.Released.Proof.Cover
/-! # Wide masks: a win in the strong box game is a win when only finished attempts count -/
noncomputable section
namespace Gyre.Band.Circuit.Released
open Common hiding law
open Gyre.Circuit (keyPrepare keyFinish Circ)
open Gyre.Online (law_ret law_bind law_sample)
open LowerBounds.Exact (law)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run

theorem covers_box : Covers := fun H E 𝒜 => by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  show law (Circuit.game H E true 𝒜) True ≤ law (game H E 𝒜) True
  rw [game_eq, Reduce.game_eq, ← mean_ind_true, law_bind, law_sample, mean_bind]
  refine mean_mono _ fun κ _ => ?_
  cases (keyPrepare κ).run.2 with
  | none => exact ((congrArg (mean · ind) (law_ret _)).trans ((mean_pure _ _).trans (ind_neg id))).le
  | some k =>
    simp only [Option.elim, Reduce.rest, keyed]
    generalize (keyFinish E k).run.2 = x
    exact Gyre.Circuit.Released.cover_keyed H (prepare (E x.1)) (completion H (x.1, E x.1) x.2 k.s1) _ _
end Gyre.Band.Circuit.Released
