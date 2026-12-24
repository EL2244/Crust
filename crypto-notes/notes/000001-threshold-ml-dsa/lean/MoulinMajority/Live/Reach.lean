import MoulinMajority.Live.Attempt
import MoulinMajority.Live.Network
import MoulinMajority.Threshold.Relay
/-! # An honest network reaches a signature

The first rule of Common.Threshold asks each claim to print a network that reaches a signature beside as many corrupt parties as the
committee bears. The network here runs key generation with all parties until it ends well, at most 2,048 times, where the corrupt
parties take the protocol's steps (Live/Faithful). A coordinator (Live/Coordinator, Live/Network) then leaves out the parties that
the driver names as late and runs n batches among T of the others, each with one online phase on one message m, which is fixed in
advance. It hands the values of its first valid outcome to an honest signer, which forms the signature as the coordinator of
Threshold/Relay. The claims bound the chance that no signature comes out.

What is proved and what is not.
* One premise is not proved: `HintsFit δ ε` (Live/Attempt). It says that an attempt needs more than 55 hints with chance at most δ, for all
but a share ε of matrices and keys, whatever the other honest dithers are within their typical size. The bound is void from δ = 0.378
and from ε = 1/2,048. A model gives δ = 0.05 with ε under 2^-50 (code/calc/moulin/majority-hints.py). It takes a uniform commitment and normal
dithers, and gets ε from a tail bound on the norm of t₀, not from sampled keys.
* The bound is no rate. The proof counts one attempt of each batch, which fails with chance at most 0.622 + δ, against a computed 0.42,
and it counts each batch that ends by chance as a loss of the whole run. So the bound is never under 2^-18, and at δ = 0.05 it is least
near n = 38. A fresh key passes its test with a proved chance of 1/13, against a computed 0.96. The 2,048 runs need a cap of 2,048 keys
or more, at which the bounds on forgery pay for that many keys.
* `Choice` asks that the batches are not packed and that their T signers are honest. So no corrupt party signs, N - T is at least the
number of corrupt members, and the network, which knows the corrupt set, tells the coordinator whom to leave out. The coordinator of
Model/Coordinator starts from an empty list. That case is covered only where it does not pack and the least T parties are honest.
* The network differs from Model/Coordinator in more points, and no claim ties these to it: it stops after n batches, its code for key
generation is its own, it reads the key from the public log, and it calls each session that ends signed. In key generation the corrupt
parties add no wide mask.
* Channels, samplers of public coins and oracles are those of Model/Game. -/
noncomputable section
namespace MoulinMajority.Live
open Classical Shared.Games Moulin.Proof Common Common.Threshold MoulinMajority.Threshold
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- What the network hands to the coordinator for one outcome: the rounded commitment, and the response, formed from the public part of the nonce and the last lists,
less the offset, which the coordinator adds again. -/
def Outcome.values (o : Outcome G) : X (Digits × Vec 5 Fq) := do
  let A ← call (Ora.a o.phase.key.rho); let wt := (o.phase.digits A o.phase.τ).getD 0
  let p ← pickOffset o.phase.d.task.row hash A (← digest hash (o.phase.key.pk A) o.phase.msg) wt
  pure (wt, o.z - p.elim 0 (Correct.offset ·.k))
/-- The phase of an outcome, with these values. -/
def Outcome.opened (o : Outcome G) (x : Digits × Vec 5 Fq) : Option (Threshold.Opened G) := match o.phase.d.task, o.phase.d.sid with
  | .batch S key K, some sid => some ⟨S, key, K, o.phase.attempts, o.phase.msg, o.phase.d.past.tail, sid, x⟩
  | _, _ => none
/-- The network of Live/Network, which then names its first valid outcome. The value o₀ stands in where it has none. -/
def signer (D : Driver G) (n : ℕ) (o₀ : Threshold.Opened G) : Adversary G (Threshold.Opened G) := fun u => do
  let y ← network D n u
  let some o := y.2.2.find? (·.valid) | pure o₀
  (fun x => (o.opened x).getD o₀) <$> o.values.via fun z => call (Move.online (.ora z))

/-- The bound on the chance of no signature. M bounds the moves of the network. -/
def failure (G : Setup) (n : ℕ) (δ ε : ℝ) : ℝ := let M : ℝ := 2 ^ 24 * (G.n + 1) ^ 2 * (2048 + n ^ 2)
  samplerFactor G * ((0.622 + δ + (M + 1) / 2 ^ 368) ^ n + (2048 + n) * G.n / 2 ^ 82 + 2048 * (ε + 1 / 2 ^ 198 + M / 2 ^ 241) + 1 / 2 ^ 90) +
    (n + 1) / 2 ^ (22.88 : ℝ) + n / 2 ^ 31 + 1 / 2 ^ 89 + 6 * checkError G + G.maxKeys / 2 ^ 145
/-- **In the scheme's own game**, the network's values give a valid signature on a phase that each honest signer joined. -/
def OpensSignature : Prop := ∀ (G : Setup) ρ attempts (search : Search G) m late n (δ ε : ℝ) o₀, G.Ok → Room G ρ 2048 n → Choice G ρ late →
  (G.members ρ).Nonempty → 0 ≤ δ → 0 ≤ ε → HintsFit (.ofReal δ) (.ofReal ε) →
  1 - failure G n δ ε ≤ (game opens).chance (signer (oneSession ρ 2048 attempts search m late) n o₀)
/-- **In the common game**, the network reaches a signature. -/
def ReachesSignature : Prop := ∀ (G : Setup) ρ attempts (search : Search G) m late n (δ ε : ℝ) o₀ i, G.Ok → Room G ρ 2048 n → Choice G ρ late →
  (G.members ρ).Nonempty → 0 ≤ δ → 0 ≤ ε → HintsFit (.ofReal δ) (.ofReal ε) →
  (coordinated G).Reaches (.random Ora.law) G.corrupt (Threshold.relay i (signer (oneSession ρ 2048 attempts search m late) n o₀)) (failure G n δ ε)
/-- **The figure.** With 32 batches, δ = 0.05 and ε = 2^-40, the bound is at most 2^-17 within the caps of the bounds on forgery, for up
to 1,023 parties in all committees and 2^90 runs. -/
def FailureFigure : Prop := ∀ G : Setup, Clean.Sizes G G.maxRuns → G.n ≤ 1023 → failure G 32 0.05 (1 / 2 ^ 40) ≤ 1 / 2 ^ 17
/-- A committee with at most N - T corrupt members can leave them all out. -/
def CanChoose : Prop := ∀ (G : Setup) ρ, G.Ok → (G.members ρ ∩ G.corrupt).card + G.threshold ρ ≤ (G.members ρ).card → ∃ late, Choice G ρ late
/-- The premises on the setup hold at those caps for 25 parties with T = 17, of which f = 8 are corrupt. -/
def RoomAtCaps : Prop := ∃ G : Setup, G.Ok ∧ Room G 0 2048 32 ∧ Choice G 0 G.corrupt ∧ Clean.Sizes G G.maxRuns ∧ G.n = 25 ∧ G.maxBatches = 2 ^ 64 ∧
  (G.members 0).card = 25 ∧ G.threshold 0 = 17 ∧ (G.members 0 ∩ G.corrupt).card = 8 ∧ G.f 0 = 8
/-- **The claims joined.** Under the premise at δ = 0.05 and ε = 2^-40, the network reaches a signature at 17 of 25 parties with 8 corrupt,
but for 2^-17. -/
def ReachesAtCaps : Prop := HintsFit (.ofReal 0.05) (.ofReal (1 / 2 ^ 40)) → ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧
  (G.members 0).card = 25 ∧ G.threshold 0 = 17 ∧ (G.members 0 ∩ G.corrupt).card = 8 ∧ ∀ attempts search m o₀ i,
    (coordinated G).Reaches (.random Ora.law) G.corrupt (Threshold.relay i (signer (oneSession 0 2048 attempts search m G.corrupt) 32 o₀)) (1 / 2 ^ 17)
end MoulinMajority.Live
