import Fips204.Witness.Vectors
import Fips204.Statement.Derived
/-! # Witnesses: the definitions give the published values

Each claim is one run of the definitions at SHAKE256 and SHAKE128, under the least bounds of Appendix C, and Lean's kernel
checks it. So the premises of the theorems on KeyGen, Sign and Verify can be met at each parameter set. -/
namespace Fips204.Witness
open Keccak

/-- KeyGen gives the published keys. -/
def KeyCase.Holds (c : KeyCase) (p : Params) : Prop :=
  ∃ pk sk, keyGen p real .least c.seed = some (pk, sk) ∧ sha3 32 pk = c.pkSum ∧ sha3 32 sk = c.skSum
/-- Under the key from the seed, deterministic Sign gives the published signature, and Verify accepts it. -/
def SignCase.Holds (c : SignCase) (p : Params) : Prop :=
  ∃ pk sk s, keyGen p real .least c.seed = some (pk, sk) ∧ sign p real .least sk c.msg [] (.replicate 32 0) = some (some s) ∧
    sha3 32 s = c.sigSum ∧ verify p real .least pk c.msg s [] = some (some true)
/-- Verify gives the verdict v on the message M. -/
def VerifyCase.Gives (c : VerifyCase) (p : Params) (M : Bytes) (v : Bool) : Prop :=
  verify p real .least c.pk M c.sig c.ctx = some (some v)
/-- HashML-DSA.Sign gives the published signature. -/
def HashCase.Holds (c : HashCase) (p : Params) : Prop :=
  ∃ s, hashSign p real .least c.sk c.ctx (hashOid c.n) c.digest c.rnd = some (some s) ∧ sha3 32 s = c.sigSum

def KeyGens : Prop := key44.Holds ml44 ∧ key65.Holds ml65 ∧ key87.Holds ml87
def Signs : Prop := sign44.Holds ml44 ∧ sign65.Holds ml65 ∧ sign87.Holds ml87 ∧ hashed65.Holds ml65
def Accepts : Prop :=
  verify44.Gives ml44 verify44.msg true ∧ verify65.Gives ml65 verify65.msg true ∧ verify87.Gives ml87 verify87.msg true
/-- Verify refuses a valid signature on another message, and a signature that lacks its last byte. A context of 256 bytes gives
the error value. -/
def Refuses : Prop := verify65.Gives ml65 (0 :: verify65.msg) false ∧
  verify ml65 real .least verify65.pk verify65.msg verify65.sig.dropLast verify65.ctx = some (some false) ∧
  verify ml65 real .least verify65.pk verify65.msg verify65.sig (.replicate 256 0) = some none

/-! ## cSHAKE256 and KMACXOF256 -/

/-- The bytes that a string of hexadecimal digits (lower case) writes, two digits a byte. -/
def unhex (s : String) : Bytes :=
  let d (c : Char) : ℕ := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Bytes | a :: b :: r => Fin.ofNat 256 (16 * d a + d b) :: go r | _ => []
  go s.toList
/-- The inputs of NIST's samples: "Email Signature", "My Tagged Application", the key 40 41 ... 5F and the bytes 00 ... C7. -/
def email : Bytes := unhex "456d61696c205369676e6174757265"
def tagged : Bytes := unhex "4d7920546167676564204170706c69636174696f6e"
def key40 : Bytes := (List.range 32).map fun i => Fin.ofNat 256 (0x40 + i)
def upTo200 : Bytes := (List.range 200).map (Fin.ofNat 256)
/-- The first 64 bytes of cSHAKE256 (samples 3 and 4 of SP 800-185, with N empty) and of KMACXOF256 (samples 4 to 6) are
NIST's. The values are those of the tests of the crate tiny-keccak 2.0.2 (tests/cshake.rs and tests/kmac.rs), which carry
NIST's samples; the crate sha3 0.10.9 carries the same two cSHAKE256 answers. -/
def Xofs : Prop :=
  (List.range 64).map (cshake256 email [0, 1, 2, 3]) = unhex
    "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd164020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c" ∧
  (List.range 64).map (cshake256 email upTo200) = unhex
    "07dc27b11e51fbac75bc7b3c1d983e8b4b85fb1defaf218912ac86430273091727f42b17ed1df63e8ec118f04b23633c1dfb1574c8fb55cb45da8e25afb092bb" ∧
  (List.range 64).map (kmacXof256 key40 [0, 1, 2, 3] tagged) = unhex
    "1755133f1534752aad0748f2c706fb5c784512cab835cd15676b16c0c6647fa96faa7af634a0bf8ff6df39374fa00fad9a39e322a7c92065a64eb1fb0801eb2b" ∧
  (List.range 64).map (kmacXof256 key40 upTo200 []) = unhex
    "ff7b171f1e8a2b24683eed37830ee797538ba8dc563f6da1e667391a75edc02ca633079f81ce12a25f45615ec89972031d18337331d24ceb8f8ca8e6a19fd98b" ∧
  (List.range 64).map (kmacXof256 key40 upTo200 tagged) = unhex
    "d5be731c954ed7732846bb59dbe3a8e30f83e77a4bff4459f2f1c2b4ecebb8ce67ba01c62e8ab8578d2d499bd1bb276768781190020a306a97de281dcc30305d"

/-- TurboSHAKE128 (32 bytes) and TurboSHAKE256 (64 bytes) on the empty message with the domain byte 0x07 give the answers
that the crate sha3 0.10.9 carries as its first known answers (tests/data/turboshake128.blb and turboshake256.blb). -/
def Turbos : Prop :=
  (List.range 32).map (turboShake128 0x07 []) = unhex "5a223ad30b3b8c66a243048cfced430f54e7529287d15150b973133adfac6a2f" ∧
  (List.range 64).map (turboShake256 0x07 []) = unhex
    "4a555b06ecf8f1538ccf5c9515d0d04970181563a62381c7f0c807a6d1bd9e8197804bfde2428bf72961eb52b4189c391cef6fee663a3c1ce78b88255bc1acc3"

/-- The standard's game of Fips204.Derived, under a uniformly random H with G = SHAKE128 at the least bounds of Appendix C,
can be won with positive chance, in the existential and in the strong form. A forger that asks nothing and hands in a
published signature wins when the seed and the needed answers of H are the published ones. -/
def PositiveChance : Prop := ∀ strong : Bool, ∃ B' : RealForger, 0 < realChance strong false shake128 Bound.least B'

end Fips204.Witness
