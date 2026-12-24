import Consensus.Proof.Cost
import Consensus.Proof.Bytes
import Consensus.Statement.Standard
/-! The suite of the standards: its checks are ML-DSA.Verify, and a forger against it is a forger against ML-DSA-65. -/
noncomputable section
namespace Consensus
open Common Classical Fips204
open scoped ENNReal

variable (b : Bound) (rnd : PMF Bytes)

@[simp] theorem unformat_format (M : Bytes) : unformat (0 :: 0 :: M) = some ([], M) := by simp [unformat]

theorem stock_verifier : StockVerifier := fun b rnd test T j s sig => by
  rewrite [show T.domain (standard b rnd) = T.domain ((standard b rnd).afterTest test) from rfl]
  simp [Signs, Suite.afterTest, standard, message, plain]

theorem other_uses : OtherUses := fun S domain j kind rest hk T j' s e => by
  simp only [message, plain, List.cons.injEq, true_and, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨_, e⟩ := List.append_inj e (by simp [domain.2, (T.domain S).2])
  obtain ⟨_, e⟩ := List.append_inj e (by simp [length_be])
  cases s <;> simp only [Subject.body] at e <;> obtain ⟨rfl, _⟩ := e <;> exact absurd hk (by decide)

theorem euf_afterTest (S : Suite) (test : Bytes → Bool) (B) : (S.afterTest test).euf B ≤ S.euf B := by
  refine (euf_eq _ B).trans_le (le_of_le_of_eq ?_ (euf_eq _ _).symm)
  refine ENNReal.toReal_mono (wins_ne_top _ _) (ENNReal.tsum_le_tsum fun k => ?_)
  exact mul_le_mul_right (ex_mono _ fun r => ind_mono fun h => ⟨(Bool.and_eq_true_iff.1 h.1).2, h.2⟩) _

theorem standard_of_safety (h : Safety) : StandardSafety := by
  intro b rnd test G n A hS hL
  obtain ⟨S0, L, v⟩ := G
  change S0 = _ at hS
  subst hS
  exact (h _ n A hL).trans (add_le_add (Finset.sum_le_sum fun i _ => euf_afterTest _ _ _) le_rfl)

end Consensus
