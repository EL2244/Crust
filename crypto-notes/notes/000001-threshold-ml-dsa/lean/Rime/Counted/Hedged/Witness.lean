import Cost.Proof.LogicParts
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Hedged.Claim
import Rime.Counted.Proof.Library.Field.Prime
import Rime.Counted.Proof.Library.Run.Lawful
import Rime.Counted.Proof.Library.Witness.KeysSpec
import Rime.Counted.Witness.Proof.Lay
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
/-! # Witness: the codes and shapes of the hedged forger's game

The hypotheses are those of Rime.Counted.Claim, which Rime.Counted.Witness.Stocked meets. -/
open Cost Rime.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted.Hedged.Witness
open Classical Common Rime Cost.Val Cost.Circuit Rime.Counted Rime.Counted.Witness
open Common (Bytes)
open Rime.Shake (Hash)
open Cost.Data (code)
/-- The codes are one to one, the lent shapes hold the replies of both functions, and the pass back of the layout holds. -/
def Claims : Prop := ∀ x : Caps, (Met.Inj (Hash ⊕ Bytes) ∧ (∀ z, Met.Inj (Hedges x.L z)) ∧ Met.Inj (Bytes × Bytes)) ∧
  ∀ D y, (lends x 0).Fits (Hedges x.L) (library x D y 0) (2 ^ 23) ∧ Follows (lends x 0) (Hedges x.L) (library x D y 0) (2 ^ 23)
theorem hedges (x : Caps) (t u) (hu : (lends x 0).out none t = some u) (z : Hash ⊕ Bytes) (hz : t.Holds (code z)) (r : Hedges x.L z) :
    u.Holds (code r) := by
  rcases z with z | z
  · exact signs x t u hu (.inl z) hz r
  · exact signs x t u hu (.inr (([], []), 0)) (by
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hu
      dsimp only at hj
      split at hj
      · contradiction
      · rename_i n _ h0 h1
        cases value_eq h0 (parts_hold hz).1
      · cases hj) r
theorem claims : Claims := fun x =>
  have a := (Witness.apart x).2.1
  ⟨⟨Faithful.inj, fun | .inl z => a.2.2.1 (.inl z) | .inr _ => a.2.2.1 (.inr (([], []), 0)), Faithful.inj⟩, fun D y =>
    have F : (lends x 0).Fits (Hedges x.L) (library x D y 0) (2 ^ 23) := ⟨fun t u e z hz r _ => hedges x t u e z hz r, Witness.laws x D y 0⟩
    ⟨F, run_back F (full x 0)⟩⟩
end Rime.Counted.Hedged.Witness
