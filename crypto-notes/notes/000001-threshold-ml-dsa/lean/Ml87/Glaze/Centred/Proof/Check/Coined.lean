import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Centred.Common.Potential
-- A copy of `Glaze.Centred.Proof.Check.Coined` at the constants of ML-DSA-87.
/-! # Primitives that are functions of their coins -/
noncomputable section
namespace Glaze.Game.Generated
open Common Function Gyre.Links

/-- Toy primitives: a key is its coins, each signature passes, and each ciphertext holds the key zero. -/
def plainKeys : Primitives where
  sig := ⟨B32, B32, Unit, (fun x => (x, x)) <$> sample (Common.unif B32), fun _ _ => (fun _ => some ()) <$> sample (Common.unif B32), fun _ _ _ => pure True⟩
  kem := ⟨Dig, Dig, Unit, (fun x => (x, x)) <$> sample (Common.unif Dig), fun _ => (fun _ => ((), 0)) <$> sample (Common.unif B32), fun _ _ => pure 0⟩
  checks _ _ _ := True
  opens _ _ := 0
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
theorem each_mem {α : Type} [Fintype α] [Nonempty α] {N : ℕ} (v : Fin N → α) :
    (fun i => (v i, v i)) ∈ (dist (each N fun _ => (fun x => (x, x)) <$> sample (Common.unif α))).support := by
  rw [dist_each, PMF.mem_support_iff, each_apply]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [dist_map, dist_sample]
  exact (PMF.mem_support_map_iff ..).2 ⟨v i, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem coinedMet : CoinedMet := by
  refine ⟨{ plainKeys with
    idKey x := (x, x), kemKey x := (x, x), encapsAt _ _ := ((), 0), signAt _ _ _ := some ()
    id_eq := by simp only [plainKeys]; rw [Env.law_map, Env.law_sample]
    kem_eq := by simp only [plainKeys]; rw [Env.law_map, Env.law_sample]
    encaps_eq k := by simp only [plainKeys]; rw [Env.law_map, Env.law_sample]
    sign_eq k m := by simp only [plainKeys]; rw [Env.law_map, Env.law_sample] }, ⟨()⟩, ⟨()⟩, ⟨fun k _ m s hs => ?_, ?_⟩, fun N h => ?_⟩
  · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((Env.closed.law_map (fun _ => some ()) (sample (Common.unif B32))).subst (motive := fun p => s ∈ p.support) hs)
    exact ⟨(), rfl, trivial⟩
  · simp [Primitives.failure, pr_closed, plainKeys, dist_map, dist_bind, mean_map, mean_bind, ind]
  · refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    have inj {n : ℕ} [NeZero n] : Injective fun (i : Fin N) (_ : Fin n) => (i.castLE (by omega) : Fin 256) := fun i j e => Fin.castLE_injective _ (congrFun e 0)
    rw [← PMF.mem_support_iff, apart]
    refine (Env.law_fixed _ _).symm.subst (motive := fun p : PMF Prop => True ∈ p.support) ?_
    show True ∈ (Gyre.Links.dist _).support
    rw [dist_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, each_mem (α := B32) fun i _ => i.castLE (by omega), ?_⟩
    rw [dist_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, each_mem (α := Dig) fun i _ => i.castLE (by omega), (PMF.mem_support_pure_iff ..).2 (eq_true ⟨inj, inj⟩).symm⟩

end Glaze.Game.Generated
