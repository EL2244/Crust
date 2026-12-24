import Gyre.Async.Statement.Game.Approval
import Gyre.Async.Statement.Game.Strong
/-! # Gyre without a synchronous network: the claims in short form

The game is that of `Statement/Game/Digests`. Honest processes run key generation, resharing and signing. The
adversary holds a set of corrupt parties that is fixed before the run, schedules every step and writes the logs.

*Oracles.* The protocol's own hash and all honest draws are uniform tables on finite sets `S` of inputs, and each
claim holds for all large enough sets. The hash that gives the seed `rho` from `ω` is a uniform function, and the
adversary reads it by counted calls. FIPS 204's hash `H` and ExpandA `Ex` are arbitrary fixed functions.

*Assumptions that the terms name.* Forgery against the stock ML-DSA-65 signer whose public key shows all of `t` (the
second claim takes the standard key); ML-DSA-65's own MLWE; and, for the commitments, MLWE with six rows and a binary
opening of 3,584 bits, which is another instance than ML-DSA-65's. The term on `fine` is small when ExpandA is taken
as uniform (`Gyre.Online.Small`). The stock games draw the seed, the key and the nonces ideally, and the standard's
instance has `passes ≥ 814`. The solvers are written with each table drawn whole; `Statement/Solvers` counts their reads.

*Ideal or left out.* Identity signatures, private and authentic frames, fresh lives, digests and the pads of stored
shares are ideal. Adaptive corruption, erasure, time, progress and several deployments are left out. `GUIDE.md` has
the full lists and a reading order. -/
open Gyre.Async.Approval Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin
noncomputable section
namespace Gyre.Async.Claim
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Classical
open scoped BigOperators
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
/-- The answers to the adversary's calls: those of the game, and a seed for a value of `ω`. -/
abbrev Reply {L : Type} [Field L] : Call₂ (V L) ⊕ Omega → Type
  | .inl x => x.Reply
  | .inr _ => Game.Rho
/-- An adversary gets the commitment matrix and ExpandA, and calls the game and the hash on `ω`. -/
abbrev Adversary : Type := Com × (Game.Rho → Arith.Mat) → Coin.Prog (Call₂ (V L) ⊕ Omega) Reply Forgery
variable {L} in
/-- The adversary in the game, with its calls of the hash on `ω` answered from the function that the game draws. -/
def seeded (𝒜 : Adversary L) : Adv L := fun u => Prod.fst <$> (𝒜 (u.1, u.2.2)).serve (fun
  | .inl x, _ => (·, ()) <$> Coin.call x
  | .inr ω, _ => pure (u.2.1 ω, ())) ()
variable {L} in
/-- The constants lie in their ranges, the hash of a DEAL reads digests alone, the bound on soundness errors is at most
2^e q^4 in units of q^-16, and the adversary makes at most `n` calls of hashes and `a` actions. The value `e = 38`
serves every committee (`Serves`). A call of a stream gives one value, so a block of 136 bytes of the specification's
hash costs up to 46 calls. -/
def Premises (p : Game.Setup L) (𝒜 : Adversary L) (e n a : ℕ) : Prop :=
  p.Ok ∧ Blind p ∧ p.eps ≤ 2 ^ e * q ^ 4 ∧
    ∀ v, (𝒜 v).Calls (fun x => !(x matches .inl (.old (.act _)))) n ∧ (𝒜 v).Calls (· matches .inl (.old (.act _))) a
/-- The chance of a lucky pass or of a guessed key or salt. At `e = 38` it is below `(n + a) / 2 ^ 230`. -/
def luck (e n a : ℕ) : ℝ := (n + a) * 2 ^ e / 2 ^ 269 + n / 2 ^ 256
/-- **Unforgeability.** The first clause bounds a valid signature on a message that is not backed by approvals, and the
second a valid signature that no accepted attempt gave. Each bound holds the terms of the online game's theorem for
each of `NG` keys, one MLWE term for each of `NC` commitments, and two small terms. The stock signer makes at most
`passes` runs of its loop, and each forger asks it for at most `N` signatures. -/
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adversary L) (e n a passes : ℕ), Premises p 𝒜 e n a → 6 ≤ passes →
  let small : ℝ := luck e n a + 1 / 2 ^ 137
  let ℬ := wrap p (seeded 𝒜)
  (∀ᶠ S in Filter.atTop,
    Coin.Pr (fails p H Ex S (seeded 𝒜) (Backed p)) ≤ terms p H Ex (p.sim H S ℬ) passes
           + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (p.sim H S ℬ) forged j) + small ∧
    Coin.Pr (Strong.real p H Ex S (seeded 𝒜)) ≤ Strong.terms p H Ex (p.sim H S ℬ) passes
           + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (Strong.marker p H S ℬ) Strong.marked j) + small) ∧
  ∀ S i pk, (Gyre.Online.toStock _ passes (forger H Ex (p.sim H S ℬ) i) pk).Calls Sum.isRight p.N
/-- **The ordinary form against the standard key.** Each forger of the stock signer sees `t₁` alone. It learns `t₀` from
`m` more signatures on random messages, at the loss `low` for each key. The term `cone m` is small only from about
2^38 signatures on, and the share of atypical keys is a premise on `H` and `Ex`. The solver `Z`
of linear programs has no count. -/
def FromHighBits : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adversary L) (e n a passes m : ℕ) pre (Z : Common.LowBits.Solver),
  Premises p 𝒜 e n a → 6 ≤ passes →
  let W := Common.World.plain H Ex
  let low : ℝ := Common.LowBits.atypical W pre Common.Stock.key passes + Common.LowBits.cone m + m / 2 ^ 512
  (∀ S i pk, (LowBits.reduce W pre Z m (Gyre.Online.toStock W passes
    (Ordinary.forger H Ex (p.sim H S (wrap p (seeded 𝒜))) i)) pk).Calls Sum.isRight (p.N + m)) ∧
  ∀ᶠ S in Filter.atTop, let 𝒮 := p.sim H S (wrap p (seeded 𝒜))
    Coin.Pr (fails p H Ex S (seeded 𝒜) (Backed p)) ≤ ∑ i ∈ Finset.range p.NG,
             (W.euf65 false passes (Common.LowBits.reduce W pre Z m (Gyre.Online.toStock W passes (forger H Ex 𝒮 i)))
               + ∑ r ∈ Finset.range p.N, W.mlwe65 (Gyre.Online.toMlwe W false passes (forger H Ex 𝒮 i) r)
               + (p.N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (Ex rho))) + p.N / 2 ^ 299) + low)
           + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex 𝒮 forged j) + (luck e n a + 1 / 2 ^ 137)
variable {L} in
/-- A sound state. No honest party is named, by a member or by an outside reader. Each joined session has fit committees.
Honest holders hold one decision, digest and proof, each echoed first by enough members, and points leave only after
the holds, in the order of the attempts. An honest party deals once for each session and number, attempts of a session
read distinct wires, and each meets one message and one challenge. Honest processes take one value of each step. The
openings of new shares are bits, each held output holds true shares that fix its values, and all outputs from one
blank output hold one key. -/
def Sound (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : Prop :=
  c.NeverFails σ ∧ c.NeverNamed .none σ ∧ c.JoinedOk σ ∧ σ.OneDecision ∧ σ.OneDigest ∧ σ.OneProof ∧ c.EchoedFirst σ ∧
    σ.AfterHold ∧ c.AttemptsInTurn .none σ ∧ σ.OneDealing ∧ c.PlanUse .none σ ∧ σ.OneChallenge ∧ σ.OneOutcome ∧ c.BitsOk ∧
    c.OutputsTrue .none σ ∧ c.OneKey σ ∧ c.SeedsFixKey .none σ
/-- **Safety of the last state.** The last state is sound, outside a lucky pass and a commitment matrix that does not
bind. That two sessions share no value rests on fresh draws, which are ideal. The range [-4, 4] of the key's values is
not part of the claim. The game here shows the adversary the leaves that digests hide. -/
def Safe : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adversary L) (e n a : ℕ), Premises p 𝒜 e n a → ∀ᶠ S in Filter.atTop,
  Coin.Pr (p.run H Ex S (seeded 𝒜) fun _ c σ _ => pure (decide ¬ Sound c σ)) ≤ luck e n a + 1 / 2 ^ 138
/-- The bound 2^38 q^4 on soundness errors serves every committee of up to 128 positions. -/
def Serves : Prop := ∀ r : Committee ℕ, r.n ≤ 128 → 2 * r.f + 1 ≤ r.t → r.t ≤ r.n →
  Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ 2 ^ 38 * q ^ 4
end Gyre.Async.Claim
