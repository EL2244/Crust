import Fips204.Proof.Claims
import Fips204.Proof.Transform
import Fips204.Proof.Canonical
import Fips204.Proof.RoundTrips
import Fips204.Proof.Interface
import Fips204.Proof.Succeeds
import Fips204.Proof.Derived.Size
import Fips204.Proof.Model
import Fips204.Proof.Fixed.Top
import Fips204.Proof.SamplersBall
import Fips204.Proof.SamplersRates
import Fips204.Proof.SamplersTable
import Fips204.Proof.Derived.TopQuantum
import Fips204.Proof.Typical
import Fips204.Proof.Lattices
import Fips204.Proof.Derived.Top
/-! # The claims on the definitions of FIPS 204

Each theorem below proves a claim of Fips204.Statement, with no premise.

Fips204.Witness holds kernel witnesses on published answers: KeyGen, Sign and Verify at the three sets, cSHAKE256,
KMACXOF256 and one-block TurboSHAKE, and a forger that wins the standard's game with positive chance (at full = false).

Open, and not claimed here: witnesses for the refusal of malformed inputs beyond those in Fips204.Witness and for
TurboSHAKE on more than one block; a form of Derived in which G is a counted random oracle; the mean that carries a bound for
each World.plain H to World.rom; a rate at which an attempt of the signer passes; and, in FromLattices, counts of the
solvers' calls of H, which stand in Common's claims but are not chained there. -/
namespace Fips204.Main
open Fips204

theorem lengths : Lengths := lengths_hold
theorem monotone : Monotone := Fips204.monotone
theorem transform : Transform := transform_holds
theorem roundTrips : RoundTrips := roundTrips_hold
theorem canonical : Canonical := canonical_holds
theorem ranges : Ranges := Fips204.ranges
theorem correct : Correct := Fips204.correct
theorem checks : Checks := Fips204.checks
theorem assembleSound : AssembleSound := Fips204.assembleSound
theorem assembleComplete : AssembleComplete := Fips204.assembleComplete
theorem assembleSucceeds : AssembleSucceeds := Fips204.assembleSucceeds
theorem agrees : Agrees := Fips204.agrees
theorem ballExact : BallExact := Count.ballExact
theorem nttExact : NttExact := Count.nttExact
theorem boundedExact : BoundedExact := Count.boundedExact
theorem maskExact : MaskExact := Count.maskExact
theorem rare : Rare := Count.rare
theorem expands : Expands := Count.expands
theorem derivedQuantum : DerivedQuantum := Fips204.derivedQuantum
theorem derivedBackQuantum : DerivedBackQuantum := Fips204.derivedBackQuantum
theorem quantumSize : QuantumSize := Fips204.quantumSize
theorem derived : Derived := Fips204.derived
theorem derivedBack : DerivedBack := Fips204.derivedBack
theorem fromLattices : FromLattices := Fips204.fromLattices_of Fips204.derivedBack
theorem typicalExpand : TypicalExpand := Fips204.typicalExpand
theorem lossSize : LossSize := Fips204.lossSize
theorem fixedForward : Fixed.Forward := Fixed.forward
theorem fixedBack : Fixed.Back := Fixed.back
end Fips204.Main
