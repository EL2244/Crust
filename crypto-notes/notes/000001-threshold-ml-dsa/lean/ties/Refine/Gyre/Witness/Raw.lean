import Refine.Gyre.Proof.Raw
import Refine.Gyre.Witness.Many
/-! # Witness: the premises of the bound on the bytes of the hash can be met together -/
noncomputable section
namespace Refine.Gyre.Witness.Many
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Many

/-- The premises of `Raw.ToStandard` but the word size hold in the setting of `joint`, for each adversary on bytes within the caps. -/
theorem raw (wide : Bool) (enc₀) (he : Function.Injective enc₀) (𝒜 : Raw.Attacker (setup wide)) (h : Raw.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    Stock stock ∧ (∃ X : Party.Table → gyre.Ext, ∀ g, Answers (X := X g) (oracles stock g)) ∧
    Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ (decoded (Raw.plain 𝒜)) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) Mldsa.used.tries :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, _⟩ := joint wide enc₀ he _ (Raw.counts _ 𝒜 _ _ _ _ h)
  ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, by decide⟩
end Refine.Gyre.Witness.Many
