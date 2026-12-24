import MoulinHelped.Adaptive.Proof.PatchSource
import MoulinHelped.Adaptive.Static.Proof.Redraw.Law
/-! # The patch keeps mass -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

theorem coinLaw_mass (ω : Coins G) : coinLaw G ω = unif (Table G) ω.T * ((∏ i, ∏ c, dither (G.roundingRow (G.committee i)) (ω.dith i c)) *
    ((∏ i, each 1301 (fun _ => Moulin.Sampler.wide (13, 0)) (ω.wide i)) * (unif (Table G) ω.π * (unif (Fin 3 → Fin 2968 → Twin) ω.u *
      (each G.n (fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) ω.R *
        unif (Party G → Fin 32 → Fin 4 → Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)) ω.round))))) := by
  let := Bad.of (G := G) ∅
  have law : coinLaw G = (pair (unif (Table G)) (pair (each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j)))
      (pair (each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) (pair (unif (Table G)) (pair (unif (Fin 3 → Fin 2968 → Twin))
        (pair (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess)
          (unif (Party G → Fin 32 → Fin 4 → Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin))))))))).map
      fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2⟩ : Coins G) := by
    simp only [coinLaw, pair, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  rw [law, PMF.map_apply, tsum_eq_single (ω.T, ω.dith, ω.wide, ω.π, ω.u, ω.R, ω.round) fun x hx => if_neg fun e => hx (by rw [e]), if_pos rfl]
  simp only [pair_mass]
  rw [each_apply, each_apply]
  simp only [each_apply (n := 64)]
theorem turned_mass (H : Due D j X) (e : Party G → Fin 64 → Pair) :
    ∏ i, ∏ c, dither (G.roundingRow (G.committee i)) (turned D j X.d e i c) = ∏ i, ∏ c, dither (G.roundingRow (G.committee i)) (e i c) := by
  rw [prod_comm, prod_comm (f := fun i c => dither (G.roundingRow (G.committee i)) (e i c))]
  refine prod_congr rfl fun c _ => ?_
  unfold turned
  split_ifs
  · exact Fintype.prod_bijective _ (source_bij H) _ _ fun i => by rw [source_home H]
  · rfl
theorem patched_mass (H : Due D j X) (y : Moved G) (ω : Coins G) : coinLaw G (patched D j X.crew X.d X.κ h δ y ω) = coinLaw G ω := by
  rw [coinLaw_mass, coinLaw_mass]
  simp only [patched, turned_mass H, PMF.uniformOfFintype_apply]
  congr 3
  split_ifs
  · exact Equiv.prod_comp (Equiv.swap j h) fun i => each 1301 (fun _ => Moulin.Sampler.wide (13, 0)) (ω.wide i)
  · rfl
end MoulinHelped.Adaptive.Patch
