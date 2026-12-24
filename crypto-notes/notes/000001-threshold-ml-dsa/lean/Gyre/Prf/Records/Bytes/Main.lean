import Gyre.Prf.Records.Bytes.Proof.Top
/-! # The party on bytes with many records at keyed families and at one named PRF: the theorems -/
namespace Gyre.Prf.Records.Main

theorem bytesOnFamilies : BytesOnFamilies := Records.bytesOnFamilies
theorem onBytes : OnBytes := Records.onBytes
theorem sized : Sized := Records.sized
theorem totalOnBytes : TotalOnBytes := Records.totalOnBytes
theorem bytesClaim : BytesClaim := ⟨bytesOnFamilies, onBytes, sized, totalOnBytes⟩
end Gyre.Prf.Records.Main
