import OneOracleAdaptive.Priced
import OneOracle.Stmt
/-! At the forms with two oracles, the three implications give the priced statements. -/
namespace Threshold.Moulin.OneOracle
example {code red} (h : Secure dual code red) : Priced code red := fun W A q n k r g _ hW hγ hq hn a b c d h0 h1 h2 h3 h4 => by
  have t := priced (h W A q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn h0 h1 h2 h3 h4) rfl hq hn a b c d
  dsimp only [dual] at t; exact t
example {code red} (h : SecureQ dualQ code red) : PricedQ code red := fun G W A q n k r g _ hW hγ hq hn a b hA h0 h1 h2 h3 h4 => by
  have t := pricedQ (h G W A q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn hA h0 h1 h2 h3 h4) rfl hq hn a b
  dsimp only [dualQ] at t; exact t
example {code red} (h : SecureA dual code red) : PricedA code red := fun W A z _ hW hq u a b c d => by
  have t := pricedA (h W A z _ _ hW) hq hW.2.2.2.1 u a b c d
  dsimp only [dual] at t; exact t
end Threshold.Moulin.OneOracle
