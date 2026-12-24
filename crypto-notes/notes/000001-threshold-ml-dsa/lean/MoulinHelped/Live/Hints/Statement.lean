import MoulinHelped.Live.Hints.Fails
import MoulinHelped.Live.Reach
/-! # An honest network reaches a signature, with no computed premise

The network is that of Live/Reach, with at most 256 runs of key generation and 8 to 32 attempts in a batch, or 4 after a batch
that ended by chance. The claims rest on a proved
chance of 2^-16 that one attempt succeeds. They are a second and weaker result: HintsFit stays unproved, and the figure of
Live/Reach at 32 batches still rests on it.

*The count of batches is an artefact of the proof. It is no rate and no cost.* The proof counts one attempt of each batch, and of
that attempt only the runs in which the first challenge passes the filter and one offset alone has a very low score. The computed
chance of success is near 0.58 an attempt (MoulinMajority/Live/Reach), some 38,000 times the proved one. The bound is above 1/2 below about 45,000
batches, and never under 2^-11.2.

*What counts as a loss of the run.* More than k batches end by chance before their commit point. A batch commits with void attempts
alone. All 256 runs of key generation fail. A matrix or key of these runs lies among the share ε. Dithers are not typical. The third and
fourth make the floor: 2^-13 + 2^-14 for each ρ and ε, and 256 ε.

*Where the bound has content.* It needs the caps of Figure, and is void from ε = 1/256, from k = n and from n = 2^53. The 256 runs need a
cap of 256 keys or more, for which the bounds on forgery pay. The term n/2^53 rests on the network calling each ended session signed,
which ends the batches of 4 attempts. The specification ends them at a signature alone. No goal names the message or the committee,
so these are read from the printed network. OpensWith and FigureWith are steps, which Proof/Reach and Proof/ReachOf prove.

*Limits, as in Live/Reach.* Corrupt parties follow the protocol, but add no wide mask. They join key generation alone and never sign or
help, and the coordinator is told whom to leave out. Batches are not packed and have max(T, 2 f + 1) honest parties, which needs f < 3
or T ≤ 2 f + 2 and room to leave all corrupt members out, so N ≥ 3 f + 1 if f are corrupt. All phases have six rounds, or all have four on true sums that the network forms, and the rule of Fallback is not run.
The message is fixed in advance. The network differs from Model/Coordinator as Live/Reach says, and runs all n batches. The row is the
small one, channels and pads are ideal and the oracles are random. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Shared.Games Moulin.Proof Common Common.Threshold MoulinHelped.Threshold
open scoped ENNReal

/-- The bound on the chance of no signature in n batches, for each k: it pays for more than k batches that end by chance. An attempt fails with chance at most ρ,
for all but a share ε of matrices and keys. M bounds the moves of the network. The terms 2^-14 and 2^-13 are those of key generation. -/
def failure (G : Setup) (n k : ℕ) (ρ ε : ℝ) : ℝ := let M : ℝ := 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2)
  samplerFactor G * ((ρ + (M + 1) / 2 ^ 368) ^ (n - k) + (256 + n) * G.n / 2 ^ 82 + 256 * (ε + 1 / 2 ^ 198 + M / 2 ^ 241) + 1 / 2 ^ 14) +
    n / ((k + 1) * 2 ^ (22.88 : ℝ)) + n / 2 ^ 53 + 1 / 2 ^ 13 + 4 * checkError G + G.maxKeys / 2 ^ 146
/-- **In the scheme's own game**, the network's values give a valid signature on a phase of the named kind that each honest signer joined. -/
def OpensWith : Prop := ∀ (G : Setup) c attempts (search : Search G) m late fast n k (ρ ε : ℝ) o₀, G.Ok → Room G c 256 n → Choice G c late →
  (G.members c).Nonempty → attempts ∈ [8, 12, 16, 20, 24, 28, 32] → 0 < ρ → 0 ≤ ε → FailsFit (.ofReal ρ) (.ofReal ε) →
  1 - failure G n k ρ ε ≤ (game (opensAs fast)).chance (signer (oneSession c 256 attempts search m late fast) n o₀)
/-- **In the common game**, the network reaches a signature. -/
def ReachesWith : Prop := ∀ (G : Setup) c attempts (search : Search G) m late fast n k (ρ ε : ℝ) o₀ i, G.Ok → Room G c 256 n → Choice G c late →
  (G.members c).Nonempty → attempts ∈ [8, 12, 16, 20, 24, 28, 32] → 0 < ρ → 0 ≤ ε → FailsFit (.ofReal ρ) (.ofReal ε) →
  (coordinated G).Reaches (.random Box.Ora.law) G.corrupt (Threshold.relay i (signer (oneSession c 256 attempts search m late fast) n o₀)) (failure G n k ρ ε)
/-- **The figure**, for a chance of success p. With n = 1024 k batches and p (n - k) ≥ x, within the caps of the bounds on forgery,
for up to 1,023 parties. -/
def FigureWith : Prop := ∀ (G : Setup) (k : ℕ) (p ε x : ℝ), Clean.Sizes G G.maxRuns → G.n ≤ 1023 → 1024 * k ≤ 2 ^ 50 → p ≤ 1 →
  0 ≤ ε → x ≤ 1023 * k * p → failure G (1024 * k) k (1 - p) ε ≤ 1.002 * (Real.exp (-x) + 256 * ε) + 1024 * k / 2 ^ 53 + 1 / 2 ^ 11
/-- The premises on the setup hold within those caps for 25 parties with T = 9, of which f = 8 are corrupt, up to 2^50 batches. -/
def RoomForMany : Prop := ∃ G : Setup, G.Ok ∧ (∀ n ≤ 2 ^ 50, Room G 0 256 n) ∧ Choice G 0 G.corrupt ∧ Clean.Sizes G G.maxRuns ∧ G.n = 25 ∧
  (G.members 0).card = 25 ∧ G.threshold 0 = 9 ∧ G.f 0 = 8 ∧ (G.members 0 ∩ G.corrupt).card = 8
/-- In one setup within those caps, with 9 of 25 parties and 8 corrupt, the network of either kind reaches a signature in n batches but for the chance η. -/
def ReachesAt (n : ℕ) (η : ℝ) : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧
  (G.members 0).card = 25 ∧ G.threshold 0 = 9 ∧ G.f 0 = 8 ∧ (G.members 0 ∩ G.corrupt).card = 8 ∧ ∀ attempts ∈ [8, 12, 16, 20, 24, 28, 32], ∀ search m fast o₀ i,
    (coordinated G).Reaches (.random Box.Ora.law) G.corrupt (Threshold.relay i (signer (oneSession 0 256 attempts search m G.corrupt fast) n o₀)) η

/-! ## The claims with no computed premise -/
/-- **One attempt**, on the draws of Live/Attempt. Under a key that passes the test it finds a pick, is accepted and is short
with chance at least 2^-16, unless matrix and key lie among a share 1.001 · 2^-20 of all matrices and keys. -/
def OneChance : Prop := FailsFit (.ofReal (1 - 1 / 2 ^ 16)) (.ofReal (1.001 / 2 ^ 20))
/-- **In the scheme's own game.** -/
def Opens : Prop := ∀ (G : Setup) c attempts (search : Search G) m late fast n k o₀, G.Ok → Room G c 256 n → Choice G c late → (G.members c).Nonempty →
  attempts ∈ [8, 12, 16, 20, 24, 28, 32] → 1 - failure G n k (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ (game (opensAs fast)).chance (signer (oneSession c 256 attempts search m late fast) n o₀)
/-- **In the common game.** -/
def Reaches : Prop := ∀ (G : Setup) c attempts (search : Search G) m late fast n k o₀ i, G.Ok → Room G c 256 n → Choice G c late → (G.members c).Nonempty →
  attempts ∈ [8, 12, 16, 20, 24, 28, 32] → (coordinated G).Reaches (.random Box.Ora.law) G.corrupt (Threshold.relay i (signer (oneSession c 256 attempts search m late fast) n o₀))
    (failure G n k (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20))
/-- **The figure.** With 2^20 batches and k = 2^10, the bound is at most 2^-10. -/
def Figure : Prop := ∀ G : Setup, Clean.Sizes G G.maxRuns → G.n ≤ 1023 → failure G (2 ^ 20) (2 ^ 10) (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ 1 / 2 ^ 10
/-- **The claims joined**, at 9 of 25 parties with 8 corrupt. -/
def AtCaps : Prop := ReachesAt (2 ^ 20) (1 / 2 ^ 10)
/-- **The claims joined in the scheme's own game**, which names the kind of phase. -/
def OpensAtCaps : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧ (G.members 0).card = 25 ∧ G.threshold 0 = 9 ∧ G.f 0 = 8 ∧ (G.members 0 ∩ G.corrupt).card = 8 ∧
  ∀ attempts ∈ [8, 12, 16, 20, 24, 28, 32], ∀ search m fast o₀,
    1 - (1 / 2 ^ 10 : ℝ) ≤ (game (opensAs fast)).chance (signer (oneSession 0 256 attempts search m G.corrupt fast) (2 ^ 20) o₀)
end MoulinHelped.Live.Hints
