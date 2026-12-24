import Block.Proof.Core.Coin
import Block.Sets.Statement
import Block.Sets.Proof.Core.Local
import Block.Sets.Proof.Core.Blocks
/-! # The call `coin` -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ}

theorem setOf_mem (sid : ℕ) : setOf sid ∈ U.D.sets := by
  unfold setOf; cases U.D <;> dsimp only <;> (try split_ifs) <;> simp [BlockSigner.KeySet.sets]
/-- The state after the coin `k` is drawn. -/
def Joint.tossed (J : Joint) (sid : ℕ) (k : lines18.Pub) : Joint :=
  ⟨J.p.toss sid k, J.n, J.s, { J.box with coins := J.box.coins ++ [(named sid, k)] }⟩
theorem real_coin {p : Public} (h : Sets.Core.Tosses p sid) (u : Secrets) :
    real O Q (.coin sid) (p, u) = (unif lines18.Pub).map fun k => (some k, p.toss sid k, u) := by
  simp only [real, answer, if_pos h, fix_map, fix_sample]
theorem real_coin_no {p : Public} (h : ¬ Sets.Core.Tosses p sid) (u : Secrets) : real O Q (.coin sid) (p, u) = PMF.pure (none, p, u) := by
  simp only [real, answer, if_neg h]; rfl
theorem both_coin_no (h : ¬ Sets.Core.Tosses J.p sid) : both O Q (.coin sid) J = PMF.pure (none, J) := by
  simp only [both_eq, simulate, if_neg h]; exact PMF.pure_map ..
theorem both_coin (F : J.Facts O Q) (h : Sets.Core.Tosses J.p sid) :
    both O Q (.coin sid) J = (unif lines18.Pub).map fun k => (some k, J.tossed sid k) := by
  have d : J.box.Draws U.D (signer Q) (named sid) := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.1
    exact ⟨by rw [F.key k hk]; rfl, by rw [F.coins]; exact (lookup_named ..).trans h.2.1, setOf_mem sid, by rw [F.coins, List.countP_map]; exact h.2.2⟩
  have e : srv O Q J.s (call (BlockSigner.Call.coin (named sid))) J.box =
      (unif lines18.Pub).map fun k => (some k, { J.box with coins := J.box.coins ++ [(named sid, k)] }) := by
    rw [srv_call]
    simp only [BlockSigner.answer, if_pos d, fix_bind, fix_sample]; rfl
  rw [both_eq]
  simp only [simulate, if_pos h]
  rw [srv_bind, e, PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun k => PMF.pure_map ..)
theorem Joint.Facts.tossed (F : J.Facts O Q) (k : lines18.Pub) : (J.tossed sid k).Facts O Q :=
  have e : (J.tossed sid k).box.coins = (J.tossed sid k).p.coins.map fun e => (named e.1, e.2) := by
    simp only [Joint.tossed, Public.toss, F.coins, List.map_append]; rfl
  { F with coins := e }

theorem step_coin : Step (.coin sid) := fun O Q => by
  refine ⟨fun J F ν G fair => ?_, fun J F r m => ?_, fun p u u' a G fair => ?_⟩
  · by_cases h : Sets.Core.Tosses J.p sid
    · rw [both_coin F h, mean_map]
      simp only [real_coin h, mean_map]
      rw [mean_comm]
      exact le_trans (mean_mono _ fun k _ => le_after O fair ν sid (some k, J.tossed sid k)) le_self_add
    · exact couples_of_refused O Q J ν fair none (real_coin_no h) (both_coin_no h)
  · rw [show cost Q J.p (.coin sid) = 0 from rfl, add_zero]
    by_cases h : Sets.Core.Tosses J.p sid
    · rw [both_coin F h] at m
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      exact ⟨F.tossed k, le_rfl⟩
    · rw [both_coin_no h] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨F, le_rfl⟩
  · by_cases h : Sets.Core.Tosses p sid
    · rw [real_coin h, real_coin h, mean_map, mean_map]
      exact congrArg _ (funext fun k => fair.agree _ _ _ _ ⟨a.s, a.keying, a.batch, a.wide⟩)
    · rw [real_coin_no h, real_coin_no h, mean_pure, mean_pure]; exact fair.agree _ _ _ _ a
end Block.Sets.Core
