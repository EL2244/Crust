import Nilas.Proof.SharedTwins
import Nilas.Proof.SharedCounts
import Nilas.Proof.Steps.All
import Nilas.Proof.Steps.Chance
import Nilas.Proof.UAll
/-! # Nilas in the common game: the claims from the steps -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan

theorem carries_of (hS : Simulates) : Carries := by
  intro P I _ n qS U w qI M A v hI hA hv v'
  obtain ⟨mv, -, pass⟩ := counts P I n qS U w M A hA
  exact ⟨mv, pass v hv, (hS P I n M A).trans
    (add_le_add (Steps.chance_le P I n _) (apart P I n qS U w qI _ v'.toGains ⟨hI, mv⟩ (pass v hv).1))⟩
theorem carriesCounted_of (hS : Simulates) : CarriesCounted := by
  intro P I _ n q qS U w qI M A hI hA hq q'
  obtain ⟨mv, cq, -⟩ := counts P I n qS U w M A hA
  have hv : (Rules.counted q').Bounds Move.isOracle (toGame M A) :=
    (Hop.rulesMeet _ _ _ _ Move.isOracle).1 _ q' fun i => (cq q hq i).law
  refine ⟨fun i => ⟨cq q hq i, mv i⟩, (hS P I n M A).trans (add_le_add (Steps.chance_le P I n _)
    ((apart P I n qS U w qI _ (Rules.counted q').toGains ⟨hI, mv⟩ hv.1).trans ?_))⟩
  have e : (calls P n q' qS w qI : ℝ) = ((1 : ℕ) : ℝ) * q' + (own P n qS w qI : ℕ) := by
    unfold calls own; push_cast; ring
  show (((1 : ℕ) : ℝ) * q' + (own P n qS w qI : ℕ)) * (((1 : ℕ) : ℝ) * q' + (own P n qS w qI : ℕ) - 1) / 2 * (1 / 2 ^ 512) ≤ _
  rw [← e, show (513 : ℕ) = 512 + 1 from rfl, pow_succ (2 : ℝ) 512]
  have hN : (0 : ℝ) ≤ calls P n q' qS w qI := Nat.cast_nonneg _
  have hc : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (calls P n q' qS w qI : ℝ) = N at hN ⊢
  generalize (2 : ℝ) ^ 512 = c at hc ⊢
  rw [div_mul_div_comm, mul_one, mul_comm 2 c]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
theorem bound_of (hS : Simulates) : Bound := by
  intro P I _ _ W eS μ n q qS U w qI M A fit hI hA hq q' twins
  obtain ⟨cnt, le⟩ := carriesCounted_of hS P I n q qS U w qI M A hI hA hq
  exact ⟨le.trans (add_le_add (Steps.bound_all P I W eS μ n q' qS U w qI _ fit hI cnt) le_rfl), fun σ0 sp nd =>
    le.trans (add_le_add (Nilas.U.bound_all P I W σ0 eS μ n 1 q' qS U w qI _ fit sp hI cnt fun i =>
      Hop.leaves_bind (leaves_served (nd _) _ _) fun _ h _ k => List.nodup_iff_count_le_one.1 h k) le_rfl)⟩
theorem boundRules_of (hS : Simulates) : BoundRules := by
  intro P I _ _ W eS μ n qS U w qI M A v fit hI hA hv v'
  obtain ⟨mv, pass, le⟩ := carries_of hS P I n qS U w qI M A v hI hA hv
  exact le.trans (add_le_add (Steps.boundRules_all P I W eS μ n qS U w qI _ v' fit hI mv pass) le_rfl)
end Nilas.Shared
