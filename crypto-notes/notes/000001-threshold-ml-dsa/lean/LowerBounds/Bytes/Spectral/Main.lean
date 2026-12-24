import LowerBounds.Bytes.Spectral.Proof.Numbers
/-! # A key-free simulation needs many possible responses: the theorems -/
namespace LowerBounds.Bytes.Spectral.Main
theorem core : Core := Spectral.core
theorem keyFree : KeyFree := Spectral.keyFree
theorem mldsa65 : Mldsa65 := Spectral.mldsa65
end LowerBounds.Bytes.Spectral.Main
