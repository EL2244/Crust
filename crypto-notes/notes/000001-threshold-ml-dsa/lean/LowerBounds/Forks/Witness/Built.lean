import LowerBounds.Forks.Statement.Price
/-! # Sharings exist under each rule -/
namespace LowerBounds.Forks.Witness
open Polynomial Price

/-- Under each rule, each key and each family of nonces have a sharing. -/
theorem shares_built (F I B : Type) [Field F] (R : Rule B) (key : F) (nonce : I → F) :
    ∃ s : Shares F I R, s.S.eval 0 = key ∧ ∀ i, (s.Y i).eval 0 = nonce i :=
  ⟨⟨fun i => C (nonce i), C key, fun _ _ => 0, by simp, by simp, by simp, by simp⟩, by simp, by simp⟩

end LowerBounds.Forks.Witness
