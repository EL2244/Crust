import MoulinMajority.Proof.KemChain
import MoulinMajority.Proof.KemRinged
noncomputable section
namespace MoulinMajority.Linking
open Classical Finset

theorem ringed : Ringed := fun G k B => by
  have h1 := KemHyb.ring_hop k B
  have h2 := KemHyb.uniform_le (k := k) B
  have e : (k.m : ℝ) * #{h | k.host h = h} * (k.K.fail + k.m * k.K.clash) =
      k.m * #{h | k.host h = h} * k.K.fail + k.m ^ 2 * #{h | k.host h = h} * k.K.clash := by ring
  rw [e]
  linarith
end MoulinMajority.Linking
