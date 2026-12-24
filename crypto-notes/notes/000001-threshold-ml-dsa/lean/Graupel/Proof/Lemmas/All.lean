import Graupel.Proof.Lemmas.All.Spec
import Quantum.Proof.ChainTop
import Quantum.Proof.CoreAll
import Quantum.Proof.HideAll
import Quantum.Proof.LooksTop
import Quantum.Proof.RangeDepthTop
import Quantum.Proof.RangeTop
import Quantum.Proof.ReprogramTop
namespace Quantum
theorem allClaims'' : AllClaims'' := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := model
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hiding_rules
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := chain_rules
  exact ⟨⟨m1, m2, m3, m4, m5, m6, m7, m8, closer⟩, core_all.2.2.2, ⟨h1, h2, h3, h4, h5, h6, h7, telling_rules.1, telling_rules.2⟩,
    ⟨reprogramRule, reprogramManyRule, smallRangeRule, smallRangeDepthRule⟩, l1, l2, l3, l4, l5, l6, looks_rules.1, looks_rules.2.1, looks_rules.2.2.1⟩
end Quantum
