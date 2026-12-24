import Prog.Code.Pack
/-! A challenge modulo q as bytes modulo 256, and back. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

/-- A challenge modulo q as bytes modulo 256, and back. -/
proc narrow (d : mut u8[256]) (c : u32[256]) { for k in 0..256 { d[k] := (c[k] & 1) + 255 * (c[k] >> 22); } }
proc widen (c : mut u32[256]) (d : u8[256]) { for k in 0..256 { c[k] := (d[k] & 1) + 8380415 * (d[k] >> 7); } }
end Threshold.Code
