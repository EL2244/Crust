import Refine.MoulinCore.Statement.Readings.Fips
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Shared.Games.Signatures.Standard
open Common Shared.Games.Strong.HintBytes Shared.GamesMoulin.Strong
/-! # A signature decodes from its bytes -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Finset Shared.Games Shared.Games.Strong Shared.Games.Strong.Format

theorem sigEncode_length {s : Sig} (h : s.ct.length = 48) : (sigEncode s).length = 3309 := SigBytes.encode_length h ..
theorem sigEncode_eq {s : Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : sigEncode s = SigBytes.sigBytes s := SigBytes.encode_eq h hz hc
/-- Decoding reads the bytes of a signature back. -/
theorem sigOf_sigEncode {s : Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : sigOf (sigEncode s) = some s := sigEncode_eq h hz hc ▸ SigBytes.decode_sigBytes h hz hc
end Refine.Moulin
