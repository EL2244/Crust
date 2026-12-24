import Sponge.BinKit
import Sponge.SignerPlace
import OnBinary.Carried
/-! The binaries run over any permutation. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- What the code of the hash functions shows. -/
def binSponge : Bool → Dom → List Nat → List (List Nat)
  | false => BinX64.data.spongeOn srcBin (OnBinary.place false)
  | true => BinA64.data.spongeOn srcBin (OnBinary.place true)
/-- What the code of Keccak-f shows. -/
def binKeccak : Bool → List Nat → List (List Nat)
  | false => BinX64.data.keccak srcBin (OnBinary.place false)
  | true => BinA64.data.keccak srcBin (OnBinary.place true)
theorem look : srcBin.H.lookup kf = some Kp.keccak_f := by kernel_rfl
theorem placeX : BinX64.data.permOk srcBin (OnBinary.place false) = true := by decide +kernel
theorem placeA : BinA64.data.permOk srcBin (OnBinary.place true) = true := by decide +kernel
theorem on_of {ε : Type} {code : ε → Proc} (he : ∀ e, code e ∈ binEntries) : ∀ i,
    Sponged (OnBinary.place i) (signer code i) code (binSponge i) ∧ Permutes (OnBinary.place i) (signer code i) code (binKeccak i)
  | false => carried_on (wide_lowers (BinX64.data.cfg fun _ => none) _) BinSrc.ok BinX64.ok (Data.permOk_of look placeX) BinX64.places
      (BinSrc.entries ▸ he) X64.fast_eq
  | true => carried_on (wide_lowers (BinA64.data.cfg fun _ => none) _) BinSrc.ok BinA64.ok (Data.permOk_of look placeA) BinA64.places
      (BinSrc.entries ▸ he) A64.fast_eq
end Small
