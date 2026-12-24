import Ml87.Quantum.Statement.All
import Quantum.Proof.CoreTop
import Ml87.Quantum.Proof.HideTop
import Ml87.Quantum.Proof.SearchTop
import Quantum.Proof.ReprogramAll
import Quantum.Proof.RangeTop
import Quantum.Witness.Range
import Quantum.Proof.ChainAll
import Quantum.Witness.HideRelay
import Ml87.Quantum.Proof.SquaredTop
import Quantum.Proof.CoreAll
import Ml87.Quantum.Proof.HideAll
import Ml87.Quantum.Proof.RangeDepthTop
import Quantum.Proof.LooksTop
import Quantum.Proof.IndependentTop
-- A copy of `Quantum.Main` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The claims on the model and on the rules hold -/
namespace Quantum
theorem allClaims : AllClaims := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := model
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hiding_rules
  obtain ⟨l1, l2, l3, l4, -⟩ := chain_rules
  exact ⟨⟨m1, m2, m3, m4, m5, m6, m7, m8, closer⟩, core_all.2.2.2, ⟨h1, h2, h3, h4, h5, h6, h7, telling_rules.1, telling_rules.2⟩,
    ⟨reprogramRule, reprogramManyRule, smallRangeRule, smallRangeDepthRule⟩, l1, l2, l3, l4, looks_rules.1, looks_rules.2.1, looks_rules.2.2.1⟩
end Quantum
