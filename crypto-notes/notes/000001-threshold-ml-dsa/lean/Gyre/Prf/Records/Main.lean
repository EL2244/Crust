import Gyre.Prf.Records.Proof.Words
/-! # The typed party with many records at keyed families and at one named PRF: the theorems -/
namespace Gyre.Prf.Records.Main

theorem serves : Serves := Records.serves
theorem onFamilies : OnFamilies := Records.onFamilies
theorem coded : Coded := Records.coded
theorem share : Share := shares
theorem onTypes : OnTypes := Records.onTypes
theorem total : Total := Records.total
theorem wider : Wider := fun _ => Gyre.Records.Typed.Givers.wider _
theorem claim : Claim := ⟨serves, onFamilies, coded, share, onTypes, total, wider⟩
end Gyre.Prf.Records.Main
