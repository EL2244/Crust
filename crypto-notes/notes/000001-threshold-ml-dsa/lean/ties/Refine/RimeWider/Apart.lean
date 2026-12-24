import Refine.RimeWider.Proof.Apart
/-! # The text of rime-wider keeps its hash inputs apart -/
namespace Refine.RimeWider.Main
/-- Inputs, pieces and keys, sessions, key generation and the dealer. -/
theorem apart : Parted ∧ SharesApart ∧ SessionApart ∧ ViewsApart ∧ SecretsApart ∧ DealApart :=
  ⟨Apart.parted, Apart.shares, Apart.session, Apart.views, Apart.secrets, Apart.dealt⟩
end Refine.RimeWider.Main
