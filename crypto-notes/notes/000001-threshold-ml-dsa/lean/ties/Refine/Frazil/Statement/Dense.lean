import Refine.Frazil.Statement.Joined
/-! # The engine does not run dry on dense streams -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine
open Refine.SeedEngine.Batch (Aligns Reached)

/-- A good string follows place i, and within 1,024 bytes if i lies under 2^56. So the pads of a round end within 2^56 bytes. -/
def Soon (i : ℕ) (a : Option (ℕ × ℕ)) : Prop := ∃ x ∈ a, i < 2 ^ 56 → x.2 ≤ i + 1024
/-- This holds at each place for q, 1021, 43253760 q + 1 and 60392640 q + 1. -/
def DenseTape (t : Tape) : Prop := ∀ i, Soon i (belowQ t i) ∧ Soon i (belowWide t i) ∧ Soon i (Large.belowP t i) ∧ Soon i (belowP t i)
/-- Each stream of the two hash functions is dense. Rich asks good strings for
Commit, lists and the coordinator's rounds, and Dense for the engine. Neither is proved of the hashes. Dense asks the gap for all keys,
labels and inputs, so it is false of a random oracle. It is plausible of the sponge by a count alone: a state of 1,600 bits gives at most
136 · 2^1600 windows, and each misses with chance under 2^-2006 if its strings are independent, which gives under 2^-398 misses. Short cycles of the permutation repeat strings and add about 2^-263 in all. -/
def Dense : Prop := ∀ key label x, DenseTape (prf key label x) ∧ DenseTape (oracle label x)

variable [X : Ext]
/-- **On dense streams** the machine of the engine finds its strings on plans with no link, and so in each batch and key generation that is
reached. Some stream is dense. -/
def Wets : Prop := DenseTape (fun _ => 0) ∧ (Dense → ∀ aes, Real X aes → Aligns X.toSeedEngine → ∀ k,
  (∀ x, Reached aes x → x.plan.link = none → x.send aes k ≠ .error .dry ∧ ∀ b, x.take aes k b ≠ .error .dry) ∧
  (Either k → (∀ sh B b, ShareOn Eleven sh → MadeOn sh k → Reaches aes sh k B → Wet aes sh k B b) ∧ ∀ K b, Makes aes k K → KeyWet aes k K b))

end Refine.Frazil.Joined
