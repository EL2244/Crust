import Gyre.Party.Many.Statement.Each
import Refine.Gyre.Statement.Raw
/-! # The bounds on the code with many records, under a cap for each process

The claims of `Many` and `Raw` under the premises of `Gyre.Party.Many.Each`: each process gets fewer than `2 ^ 64` deliveries, so that the counter of calls in
member.rs does not wrap, and the count of all moves has no such cap. -/
noncomputable section
namespace Refine.Gyre.Each
open Common Classical gyre
open _root_.Gyre _root_.Gyre.Party.Many

/-- **Unforgeability of the code**, as `Many.Unforgeable`. -/
def Unforgeable : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ 𝒜 (NG N Q a F G L : ℕ),
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) →
  (Each.Premises false p κ K Many.decoder enc₀ 𝒜 Q a F G L → game p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) false H E NG N 𝒜 ≤
    bound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L) ∧
  (Each.Premises true p κ K Many.decoder enc₀ 𝒜 Q a F G L → game p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) true H E NG N 𝒜 ≤
    wideBound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L)
/-- **Against the signer with `t₁` alone**, as `Many.HighBits`. -/
def HighBits : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ 𝒜 wide (NG N Q a F G L n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Each.Premises wide p κ K Many.decoder enc₀ 𝒜 Q a F G L →
  game p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) wide H E NG N 𝒜 ≤ highBound p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L n pre R ∧
  ∀ g pk, (LowBits.reduce (.plain H E) pre R n (forger p κ K H E Ends enc₀ 𝒜 wide N L g) pk).Calls Sum.isRight (N + n)
/-- **Down to FIPS 204 as written**, as `Many.ToStandard`. -/
def ToStandard : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ (𝒜 : Attacker p) wide (NG N Q a F G n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Each.Premises wide p κ K Many.decoder enc₀ (decoded 𝒜) Q a F G Mldsa.used.tries →
  let B := forger p κ K H E Ends enc₀ (decoded 𝒜) wide N Mldsa.used.tries
  onBytes p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) wide Fips204.real Mldsa.used NG N 𝒜 ≤
    ∑ g ∈ Finset.range NG, Standard.forging Fips204.real Mldsa.used pre R n false (B g) N + NG * Fips204.matrixFails Fips204.real.G Mldsa.used +
      others p κ K H E Ends enc₀ (decoded 𝒜) wide NG N Q a F G Mldsa.used.tries ∧
  ∀ g, Standard.Requests Fips204.real Mldsa.used pre R n (B g) N
/-- The adversary on a table makes the deliveries of the adversary on bytes. -/
def RawSpread : Prop := ∀ (p : Engine.Setup) (𝒜 : Raw.Attacker p), (∀ k n, (𝒜 k).Calls (Sum.elim (Move.feeds n) fun _ => false) (2 ^ 64 - 1)) →
  Spread (decoded (Raw.plain 𝒜))
/-- **Against an adversary that reads the bytes of the hash**, as `Raw.ToStandard`. -/
def RawStandard : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ (𝒜 : Raw.Attacker p) wide (NG N Q a F G n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Each.Premises wide p κ K Many.decoder enc₀ (decoded (Raw.plain 𝒜)) Q a F G Mldsa.used.tries →
  let B := forger p κ K H E Ends enc₀ (decoded (Raw.plain 𝒜)) wide N Mldsa.used.tries
  Raw.game p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) wide Fips204.real Mldsa.used NG N 𝒜 ≤
    ∑ g ∈ Finset.range NG, Standard.forging Fips204.real Mldsa.used pre R n false (B g) N + NG * Fips204.matrixFails Fips204.real.G Mldsa.used +
      others p κ K H E Ends enc₀ (decoded (Raw.plain 𝒜)) wide NG N Q a F G Mldsa.used.tries
end Refine.Gyre.Each
