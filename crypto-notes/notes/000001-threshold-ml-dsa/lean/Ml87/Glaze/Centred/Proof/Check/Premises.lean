import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.Centred.Proof.Check.Deal
import Ml87.Glaze.Centred.Proof.Check.Table
import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
-- A copy of `Glaze.Centred.Proof.Check.Premises` at the constants of ML-DSA-87.
/-! # The premises of the honest runs can be met -/
noncomputable section
namespace Glaze.Game.Generated
open Common Function Gyre.Links

/-- Toy primitives: a public key is one of 25 values, each signature passes, and a ciphertext is its key. -/
def toy : Primitives where
  sig := ⟨Fin 25, Unit, Unit, sample (Common.unif _), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  kem := ⟨Fin 25, Unit, Key, sample (Common.unif _), fun _ => (fun k => (k, k)) <$> sample (Common.unif Key), fun _ c => pure c⟩
  checks _ _ _ := True
  opens _ c := c
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
theorem toy_sure : Sure toy := by
  refine ⟨fun k _ m s hs => ?_, by simp [Primitives.failure, pr_closed, toy, dist_map, dist_bind, mean_map, mean_bind, ind]⟩
  rw [Env.closed, Env.law_fixed] at hs
  exact ⟨(), (PMF.mem_support_pure_iff ..).1 hs, trivial⟩
theorem toy_apart (N : ℕ) (h : N ≤ 25) : 0 < apartRate toy N := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  let v : Fin N → Fin 25 × Unit := fun i => (i.castLE h, ())
  have m : v ∈ (dist (each N fun _ => sample (Common.unif (Fin 25 × Unit)))).support := by
    rw [dist_each, PMF.mem_support_iff, each_apply]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [dist_sample]; exact PMF.mem_support_uniformOfFintype _
  rw [← PMF.mem_support_iff, apart, Env.closed, Env.law_fixed]
  show True ∈ (dist _).support
  rw [dist_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨v, m, ?_⟩
  rw [dist_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨v, m, (PMF.mem_support_pure_iff ..).2
    (eq_true ⟨Fin.castLE_injective h, Fin.castLE_injective h⟩).symm⟩
theorem premisesMet_of (h : Centred.CheckDecides) : PremisesMet :=
  ⟨⟨toy, ⟨(0 : Key)⟩, ⟨()⟩, toy_sure, toy_apart⟩, fun ρ hρ L => Centred.deal_pos fun i S r _ _ _ =>
    (congrArg (ρ.passes r) (Centred.rest_zero (Centred.weightsServe ρ hρ).2.2 S i)).mpr (h _ (Centred.sized_mem hρ r)).1⟩

end Glaze.Game.Generated
