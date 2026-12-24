import RobustTools.Proof.FormsRounds
import RobustTools.Witness.FormsNamed
/-! # Accounts: controls on the order of coins and on the weights

The coin `ϑ` must follow `x`, and each row needs a pair of weights of its own. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Checks Proof.Form
open scoped ENNReal

/-- **A prover that knows `ϑ` picks `x`.** In a ring with products, after all levels, each coin `ϑ` that differs from `Y` by a unit has a
last part that makes `Δ` zero, whatever the rows are. -/
theorem earlyCoin {G : Checks} (S : G.Statement) (t : G.Talk) (c : G.Rg) (h : G.Held c) (a : G.Coins) (p : ¬ (S c).Plain)
    (hl : t.length = depth S + 1) (u : IsUnit ((a c).2 - (folded S t c h (S c).blocks.length).Y () 0)) :
    ∃ e, delta S (t ++ [(e, a)]) c h = 0 := by
  have := le_depth S c
  set D := folded S t c h (S c).blocks.length
  refine ⟨update 0 c fun _ => D.X () 0 + D.error (len S c (S c).blocks.length) * Ring.inverse ((a c).2 - D.Y () 0), ?_⟩
  rw [delta_eq, if_neg p, folded_append h (by omega), ← hl, said_last, coin_last, update_self]
  linear_combination -(D.error (len S c (S c).blocks.length)) * Ring.mul_inverse_cancel _ u

local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
namespace Late
/-- The statement that the product of both points is 1, with one level of two blocks. -/
def unit : checks.Statement := fun _ => ⟨[], 0, [⟨[((·.1.1), (·.1.2))], fun _ => -1⟩], [2]⟩
theorem unit_depth : depth unit = 1 := by simp [depth, unit]
theorem unit_folds : ¬ (unit ()).Plain := by simp [Claim.Plain, Claim.products, Claim.all, unit]
theorem unit_valid : Valid unit := fun _ => ⟨by simp [Claim.all, unit], by
  rw [if_neg unit_folds]; simp [Claim.products, Claim.all, unit]⟩
/-- The same ring, with one pair of weights for all rows. -/
abbrev onePair : Checks := { checks with pair := fun _ _ => (0, ()) }
end Late
open Late

/-- **Control: `ϑ` before `x`.** Modulo 8380417, on the false statement that two points 0 multiply to 1, any two first parts and any coin
`ϑ` other than zero have a last part on which the account is fooled. -/
theorem thetaFirst (t : checks.Talk) (hl : t.length = 2) (a : checks.Coins) (ha : (a ()).2 ≠ 0) :
    ∃ e, Fooled unit (t ++ [(e, a)]) 0 := by
  have y : (folded unit t () 0 (unit ()).blocks.length).Y () 0 = 0 := by
    simp [unit, folded, SeedEngine.Triple.next, SeedEngine.fold, Claim.start, Claim.products, Claim.all, Claim.wires, sum_range_succ]
  obtain ⟨e, he⟩ := earlyCoin unit t () 0 a unit_folds (by rw [hl, unit_depth]) (by rw [y, sub_zero]; exact Ne.isUnit (G₀ := ZMod 8380417) ha)
  refine ⟨e, unit_valid, by simp [hl, unit_depth], (), fun k => ?_, he⟩
  exact one_ne_zero (α := ZMod 8380417) (by
    simpa [Quad.eval, Claim.wires] using k (⟨[((·.1.1), (·.1.2))], fun _ => -1⟩, 0) (by simp [Claim.all, unit]))

/-- **Control: one pair of weights for two rows.** On the points 1 and -1 both rows are false, and the first call frees the account on
all coins. So the bound `14/k` for a call fails without a pair of weights for each row. -/
theorem onePairFails : let S : onePair.Statement := both
    let h : onePair.Hand := fun _ => ((1, -1), 0)
    Valid S ∧ Caught S [] h ∧ onePair.perCall < mean (unif onePair.Coins) fun a => ind (¬ Caught S ([] ++ [(0, a)]) h) := by
  intro S h
  have plain : (S ()).Plain := rfl
  have v : Valid S := fun _ => ⟨le_rfl, by rw [if_pos plain]; rfl⟩
  have free (a : onePair.Coins) : ¬ Caught S ([] ++ [(0, a)]) h := fun k => (k.resolve_left (by simp)) ()
    (fun z => one_ne_zero (α := ZMod 8380417) (z (⟨[], (·.1.1)⟩, 0) (by simp [Claim.all, S, both]) ▸ by simp [Quad.eval, Claim.wires, h])) (by
    rw [gap_early _ (by simp), show min _ (S ()).blocks.length = 0 from Nat.min_zero _, first_error v]
    simp [S, both, Claim.all, Quad.eval, Claim.wires, Checks.omega, h])
  refine ⟨v, .inl rfl, ?_⟩
  rw [mean_congr _ fun a _ => ind_pos (free a), mean_const, show onePair.perCall = 14 / 8380417 from perCall_eq]
  exact ENNReal.div_lt_of_lt_mul (by norm_num)

end RobustTools.Witness
