import Refine.Ogive.Proof.Apart
/-! # The text of key generation and of pools keeps its hash inputs apart -/
namespace Refine.Ogive.Main
theorem apart : Framed ∧ KeysApart ∧ PoolsApart := ⟨Apart.framed, Apart.keys, Apart.pools⟩
end Refine.Ogive.Main
