import CallerProg.Base
/-! The test of a naming. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Caller

/-- The place after the first line feed in t from o on; 0 if there is none, or a zero byte before it. -/
proc c_next (t : pub u8[]) (o : pub u64) : u64 {
  let r : u64 := 0;
  let on : u64 := 1;
  for i in o..len(t) {
    if on == 1 { if t[i] == 10 { r := i + 1; on := 0; } else if t[i] == 0 { on := 0; } }
  }
  return r;
}
/-- The place after the line at p, if it starts with the n bytes of c_words from o on, else 0. -/
proc c_headed (t : pub u8[]) (p o n : pub u64) : u64 {
  let r : u64 := 0;
  if c_starts(t[p :+ len(t) - p], o, n) == 1 { r := c_next(t, p); }
  return r;
}
/-- The length of the three fixed lines if t is a naming for the number d, else 0. -/
proc c_named (t : pub u8[]) (d : pub u64) : u64 {
  local a : pub u8[28];
  let p : u64 := 0;
  if len(t) < 32768 { p := c_headed(t, 0, 0, 6); }
  if p != 0 { p := c_headed(t, p, 6, 4); }
  if p != 0 { p := c_headed(t, p, 10, 7); }
  if p != 0 {
    c_word(a[0 :+ 7], 23);
    let l : u64 := c_dec(a[7 :+ 20], d);
    a[7 + l] := 10;
    if p + l + 8 <= len(t) { if c_same(t[p :+ l + 8], a[0 :+ l + 8]) == 0 { p := 0; } } else { p := 0; }
  }
  return p;
}
end Threshold.CCode
