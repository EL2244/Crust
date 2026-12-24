import Lang.Notation
/-! A small entry for the controls of the printer and of the erased run. -/
namespace MlDsa.Lang.Demo
open MlDsa.Lang MlDsa.Lang.Notation

proc copy8 (d : mut u8[]) (s : u8[]) {
  for i in 0..len(d) { d[i] := s[i]; }
}

/-- Hashes its inputs, reveals a bit of the hash and, if the bit is 1, half of the hash. -/
proc tiny (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[128]) {
  local h : u8[64];
  local key : u8[32];
  local out : pub u8[33];
  if len(inp) != 1 || len(priv) != 32 { reply(out[0 :+ 0]); stop; }
  if inp[0] == 255 { reply(out[0 :+ 1]); stop; } else if inp[0] == 0 { skip; }
  xof shake256 h (inp, priv, coins[0 :+ 64], msg);
  copy8(key, h[0 :+ 32]);
  let b : u8 := reveal(h[32] & 1);
  if b == 1 { reveal out[1 :+ 32] := h[32 :+ 32]; }
  out[0] := ~b;
  reply(out, key);
}

end MlDsa.Lang.Demo
