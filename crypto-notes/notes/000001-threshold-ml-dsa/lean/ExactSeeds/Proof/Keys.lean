import ExactSeeds.Proof.KeysReduce
import ExactSeeds.Proof.GameAsks
/-! # The bounds for the protocol and for many keys, from the reduction to the online game and the bounds there -/
noncomputable section
namespace ExactSeeds.Proof
open Common

theorem protocolUnforgeable_of (reduces : Protocol.Reduces) (plain : Online.Unforgeable) (strong : Online.StrongUnforgeable) :
    Protocol.Unforgeable := fun H expandA Γ ρ C Q L B valid few small =>
  ⟨(reduces H expandA Γ ρ C Q false B valid few).trans (plain H expandA Γ.setting Q L _ (bounded _ Γ ρ C Q B) small),
    (reduces H expandA Γ ρ C Q true B valid few).trans (strong H expandA Γ.setting Q L _ (bounded _ Γ ρ C Q B) small)⟩
theorem keysUnforgeable_of_one (one : Protocol.Unforgeable) : Keys.Unforgeable :=
  fun H expandA Γ ρ C Q n L B valid few small runs =>
    have h := one H expandA Γ ρ C Q L (Keys.guess _ Γ ρ C Q n B) valid few small
    ⟨(keysReduces H expandA Γ ρ C Q n false B runs).trans (mul_le_mul_of_nonneg_left h.1 (by positivity)),
      (keysReduces H expandA Γ ρ C Q n true B runs).trans (mul_le_mul_of_nonneg_left h.2 (by positivity))⟩
theorem keysUnforgeable_of (reduces : Protocol.Reduces) (plain : Online.Unforgeable) (strong : Online.StrongUnforgeable) :
    Keys.Unforgeable := keysUnforgeable_of_one (protocolUnforgeable_of reduces plain strong)
theorem keysAsks : Keys.Asks := fun W Γ ρ C Q _ L _ pk =>
  asks W Γ.setting L Q _ (bounded W Γ ρ C Q _) pk
end ExactSeeds.Proof
