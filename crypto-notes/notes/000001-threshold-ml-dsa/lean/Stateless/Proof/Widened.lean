import Stateless.Statement
import Stateless.Proof.Widens
import Common.Ladder.Main
/-! # Each mask term is a term of ML-DSA-65's own MLWE instance -/
noncomputable section
namespace Stateless
open Classical Finset Common Common.Regularity
open scoped BigOperators

theorem Listed.bound_eq (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Listed.Forger) (L : ℕ) :
    Listed.bound H expandA J N B L = Listed.bound65 H expandA J N B L := by
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  simp only [Listed.bound, Listed.bound65, e]

theorem Sessions.unique65_of (h : Sessions.Unique) : Sessions.Unique65 := by
  intro H expandA J N n L B hn hL
  rw [← Listed.bound_eq]
  exact h H expandA J N n L B hn hL

theorem Sessions.uniqueTail65_of (h : Sessions.UniqueTail) : Sessions.UniqueTail65 := by
  intro H expandA J N n L B hn hL
  rw [← Listed.bound_eq]
  exact h H expandA J N n L B hn hL

theorem Sessions.uniqueAll65_of (h : Sessions.UniqueAll) : Sessions.UniqueAll65 := by
  intro H expandA J m n L B hn hm hL
  rw [← Listed.bound_eq]
  exact h H expandA J m n L B hn hm hL
end Stateless
