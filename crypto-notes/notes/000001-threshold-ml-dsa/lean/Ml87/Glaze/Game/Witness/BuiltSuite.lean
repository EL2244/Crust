import Ml87.Glaze.Game.Generated.Main
import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
/-! # A suite of primitives that never fail -/
noncomputable section
namespace Ml87.Glaze.Witness
open Common Function Gyre.Links _root_.Glaze.Game _root_.Glaze.Game.Generated

/-- Toy primitives: a key is its coins, each signature passes, and each ciphertext holds the key zero. -/
def coinKeys : Primitives where
  sig := ⟨B32, B32, Unit, (fun x => (x, x)) <$> sample (Common.unif B32), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  kem := ⟨B32, B32, Unit, (fun x => (x, x)) <$> sample (Common.unif B32), fun _ => pure ((), 0), fun _ _ => pure 0⟩
  checks _ _ _ := True
  opens _ _ := 0
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
theorem keys_drawn {N : ℕ} (v : Fin N → B32) :
    (fun i => (v i, v i)) ∈ (dist (each N fun _ => (fun x => (x, x)) <$> sample (Common.unif B32))).support := by
  rw [dist_each, PMF.mem_support_iff, each_apply]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [dist_map, dist_sample]
  exact (PMF.mem_support_map_iff ..).2 ⟨v i, PMF.mem_support_uniformOfFintype _, rfl⟩
/-- In each setting some suite never fails, and for up to 256 parties its keys can all differ. Its primitives hide nothing. -/
theorem suite_built (Γ : Setting) : ∃ π : Suite Γ.ρ, π.Sure ∧ (Γ.ρ.N ≤ 256 → π.clash < 1) := by
  have : Countable coinKeys.kem.CT := inferInstanceAs (Countable Unit)
  have : Nonempty coinKeys.kem.CT := ⟨()⟩
  obtain ⟨⟨p, text, enc, dec, inj, back⟩, rfl⟩ := Generated.Main.coded Γ.ρ coinKeys
  refine ⟨⟨coinKeys, text, enc, dec, inj, back⟩, ⟨fun k _ m s hs => ?_, ?_⟩, fun h => ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ((Env.closed.law_pure (some ())).subst (motive := fun p => s ∈ p.support) hs)
    exact ⟨(), rfl, trivial⟩
  · rw [Primitives.failure, pr_closed, dist_bind, mean_bind]
    simp [coinKeys, show Gyre.Links.dist (.ret False) = .pure False from rfl, ind]
  · have apart : Injective fun (i : Fin Γ.ρ.N) (_ : Fin 32) => (i.castLE h : Fin 256) := fun i j e => Fin.castLE_injective _ (congrFun e 0)
    have lt (l : PMF Prop) (m : False ∈ l.support) : (l True).toReal < 1 :=
      ENNReal.toReal_lt_of_lt_ofReal <| ENNReal.ofReal_one ▸ (l.coe_le_one _).lt_of_ne fun e => by simp [(l.apply_eq_one_iff _).1 e] at m
    refine lt _ ((Env.law_fixed _ _).symm.subst (motive := fun l : PMF Prop => False ∈ l.support) ?_)
    show False ∈ (Gyre.Links.dist _).support
    rw [dist_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, keys_drawn fun i _ => i.castLE h, ?_⟩
    rw [dist_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, keys_drawn fun i _ => i.castLE h, (PMF.mem_support_pure_iff ..).2 (eq_false (not_not_intro ⟨apart, apart⟩)).symm⟩

end Ml87.Glaze.Witness
