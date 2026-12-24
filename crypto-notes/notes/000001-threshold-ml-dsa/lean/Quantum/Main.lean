import Quantum.Statement.All
import Quantum.Proof.RulesAll
import Quantum.Proof.CoreAll
import Quantum.Proof.HideAll
import Quantum.Proof.RangeDepthTop
import Quantum.Proof.LooksTop
import Quantum.Proof.IndependentTop
/-! # The claims on the model and on the rules hold -/
namespace Quantum
theorem allClaims : AllClaims := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := model
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hiding_rules
  obtain ⟨l1, l2, l3, l4, -⟩ := chain_rules
  exact ⟨⟨m1, m2, m3, m4, m5, m6, m7, m8, closer⟩, core_all.2.2.2, ⟨h1, h2, h3, h4, h5, h6, h7, telling_rules.1, telling_rules.2⟩,
    ⟨reprogramRule, reprogramManyRule, smallRangeRule, smallRangeDepthRule⟩, l1, l2, l3, l4, looks_rules.1, looks_rules.2.1, looks_rules.2.2.1⟩
theorem independent : WiseServes ∧ Polys ∧ NeedsTwo := wise_all
theorem examples : Wit.Finds ∧ Wit.Grover ∧ Wit.Deutsch := quantum_behaviour
theorem reprogramming_examples :
    ReprogramWit.Gains ∧ ReprogramWit.GainsFresh ∧ ReprogramWit.NeedsClassical ∧ ReprogramWit.NeedsDepth := reprogram_all.2.2
end Quantum
