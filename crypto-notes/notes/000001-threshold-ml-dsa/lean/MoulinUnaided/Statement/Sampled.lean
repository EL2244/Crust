import MoulinUnaided.Statement.Composed
import Moulin.IdealSigner.Statement.Masks
/-! # The wide masks from the parties' sampler, and the added terms at larger caps

In `Prep` the wide masks of `i₀` are exact discrete Gaussians. Here they come from the chain of 13 weights that a party runs,
1,301 values in each key generation or resharing. All else is the scheme of `Scheme`, with its ideal parts and its limits. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)

/-- `Keying.law` with masks from the sampler. -/
def Keying.sampledLaw (M : PMF Auth) : PMF Keying := do
  let (mb, sd, κ, Δ) ← unif (_ × _ × _ × KeyingKeys)
  pure ⟨← M, mb, sd, κ, Δ, ← IdealSigner.sampled _, ← IdealSigner.sampled _⟩
def sampledTotals (s : Pair) : Task → PMF Totals
  | .keygen _ => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.sampledLaw (authOf s <$> unif F)
  | .reshare .. => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.sampledLaw (unif Auth)
  | t => totals s t
@[reducible] def sampledProtocol (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds :=
  { protocol Q with
    ideal := fun bad => Prep.answer Q bad fun _ t N s => do
      pure (deliver bad t N (← sample (sampledTotals s t)) (← sample (Extra.law t.size)), s) }
abbrev sampledScheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := (sampledProtocol Q).onBoard
/-- The two schemes have the same moves. -/
def toSampled (Q : Caps) : (x : Move (scheme Q)) → Prog (Move (sampledScheme Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := sampledScheme Q) z)
  | .step i n x => call (Move.step (S := sampledScheme Q) i n x)
  | .corrupt i => call (Move.corrupt (S := sampledScheme Q) i)
  | .ideal c x => call (Move.ideal (S := sampledScheme Q) c x)
/-- The chance of a forgery with masks from the sampler, in the model and at the level of `forgery`. -/
def sampledForgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  let M := capped (sampledScheme Q) Q; M.adv (.random Oracle.law) C (M.unanswered 4) fun w => (A w).via (toSampled Q)
/-- The factor for one key generation and `Q.resharings` resharings. -/
def Caps.sampler (Q : Caps) : ℝ := Real.exp ((1 + Q.resharings) / 2 ^ 88)
/-- **The sampler costs a factor** `exp(2^-88)` for each share conversion, against every adversary. -/
def SamplerCost : Prop := ∀ Q C A, sampledForgery Q C A ≤ Q.sampler * forgery Q C A
/-- **The bounds of `Secure` with masks from the sampler.** -/
def SampledSecure : Prop := ∀ Q C A α n M, Within Q A α n M → let B := reduction Q C A
  let bound := IdealSigner.bound Q.resharings Q.attempts α
  sampledForgery Q C A ≤ Q.sampler * (bound (IdealSigner.toLattices Q.signer B) + Q.extra n M) ∧
  sampledForgery Q C A ≤ Q.sampler * (bound (IdealSigner.toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M)
/-- The same, given the bound on the ideal signer. -/
def SampledComposes : Prop := IdealSigner.Classical → SampledSecure
/-- **The sampler is not the exact Gaussian**, so the two schemes differ. -/
def SamplerDiffers : Prop := Sampler.wide (13, 0) ≠ gauss wideWidth
/-- **In numbers, at larger caps.** At `2^61` batches, `2^60` attempts, `2^30` resharings and `2^180` calls and moves, the added terms
stay below `2^-69` and the sampler's factor below `1 + 2^-57`. `Within` allows more calls and any number of resharings. The factor
`exp((1 + Q_rs) α/10^12)` inside `IdealSigner.bound` is not part of this figure. At the order `2^12` it is 1.02 at `2^22` resharings
and 81 at `2^30`, and a lower order serves more. -/
def SmallInRange : Prop := ∀ (Q : Caps) n M, Q.names = 1 → Q.resharings ≤ 2 ^ 30 → Q.batches ≤ 2 ^ 61 → Q.attempts ≤ 2 ^ 60 →
  n + M ≤ 2 ^ 180 → Q.extra n M ≤ 1 / 2 ^ 69 ∧ Q.sampler ≤ 1 + 1 / 2 ^ 57
/-- **The figure is tight.** At the end of that range the terms for the checks pass `2^-70`, so the figure of `Small` fails there. -/
def RangeNeeded : Prop := 1 / 2 ^ 70 < (⟨0, 2 ^ 61, 2 ^ 60, 1⟩ : Caps).extra 0 0
end MoulinUnaided
