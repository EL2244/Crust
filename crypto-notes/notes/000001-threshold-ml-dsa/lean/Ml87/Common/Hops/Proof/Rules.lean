import Common.Hops.Statement.Rules
import Common.Hops.Proof.PassTop
import Ml87.Common.Hops.Proof.PassMeets
-- A copy of `Common.Hops.Proof.Rules` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rules pass through a layer, and classical and quantum adversaries meet them -/
noncomputable section
namespace Common.Hop
open Classical
open Pass (relay run_relay fits_layer bounds_layer)
theorem rules_pass : RulesPass := by
  intro I Q α I' Q' α' R R' L o o' c h ⟨s⟩ A v n₀ u hv
  refine ⟨bounds_layer s h u hv.1, fun k n m μ hμ X S Y _ _ W f sets ms => ?_⟩
  have e : W.run (framed (L.run A)) = ((relay L s).comp W).run (framed A) := by rw [run_comp, run_relay]
  rw [e] at sets ms ⊢
  exact hv.2 (c k) (n + k * n₀) m μ hμ X S Y _ (fits_layer s h u W f) sets ms
theorem rules_meet : RulesMeet := by
  intro I Q α R o
  refine ⟨fun A q h => ⟨(Pass.meets _ _ _ _ o).1 A q h, fun k n m μ hμ => ?_⟩,
    fun A q d h hA => ⟨(Pass.meets _ _ _ _ o).2 A q d h hA, fun k n m μ hμ => ?_⟩⟩
  · exact (counted.2.2 _ _ _ _ q k n m 0 μ (relayed.2 _ _ _ _ A o q h)).1 hμ
  · obtain ⟨⟨-, -, -, -, fr, -⟩, -, -, ⟨set, -⟩, -⟩ := Quantum.allClaims
    obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
    rw [← e]
    simpa [Rules.quantum] using set _ _ _ _ 1 q d h (caps hA) k n m μ hμ
end Common.Hop
