import CallerProg.Base
/-! The test of a naming. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Caller

def c_heads : Table := ⟨"c_heads", .u8, #[0, 6, 10, 17, 23, 30, 34]⟩

/-- The least size of a run under a head, and 1 if the head is in range. -/
proc c_least (h : pub u8[4]) : u64 {
  let g : u64 := 1;
  if 192 <= h[1] { g := 2 * (h[1] - 192) + 1; }
  return sel(h[0] < g, g, h[0]);
}
proc c_fit (h : pub u8[4]) : u64 {
  let m : u64 := c_least(h);
  let g : u64 := h[1];
  return (193 <= g) & (g < h[0] + 192) & (m <= h[2]) & (h[2] <= 128) & (g < h[3] + 192) & (h[3] <= m);
}
/-- The starts of the lines of t, and after them its end; the result is their number, or 0 if t is not plain text of at most 134 lines. -/
proc c_lines (s : mut pub u64[135]) (t : pub u8[]) : u64 {
  let c : u64 := 0;
  let ok : u64 := 0;
  if len(t) != 0 { ok := t[len(t) - 1] == 10; }
  s[0] := 0;
  if ok == 1 {
    for i in 0..len(t) {
      if t[i] == 10 { if c < 134 { c := c + 1; s[c] := i + 1; } else { ok := 0; } }
      else { ok := ok & (32 <= t[i]) & (t[i] <= 126) & ((t[i] != 32) | (32 < t[i + 1])); }
    }
  }
  return sel(ok, c, 0);
}
/-- The numbers in s, cut off at 255: the first 64 go to u, and the result is their count. -/
proc c_numbers (u : mut pub u8[64]) (s : pub u8[]) : u64 {
  let n : u64 := 0;
  let v : u64 := 0;
  let on : u64 := 0;
  for i in 0..len(s) + 1 {
    let x : u64 := 0;
    if i < len(s) { x := s[i]; }
    if 48 <= x && x <= 57 { v := 10 * v + x - 48; v := sel(v < 255, v, 255); on := 1; }
    else if on == 1 {
      if n < 64 { u[n] := v; }
      n := n + 1; v := 0; on := 0;
    }
  }
  return n;
}
/-- The first n numbers of u as text, in groups of four; the result is the length. -/
proc c_render (a : mut pub u8[340]) (u : pub u8[64]) (n : pub u64) : u64 {
  let l : u64 := 0;
  for i in 0..n {
    if i != 0 {
      if i % 4 == 0 { a[l] := 44; l := l + 1; }
      a[l] := 32; l := l + 1;
    }
    let w : u64 := c_dec(a[l :+ 20], u[i]);
    l := l + w;
  }
  return l;
}
/-- The groups of sizes in s, as heads; the result is their number, or 0 if s is not of the form. -/
proc c_sizes (g : mut pub u8[64]) (s : pub u8[]) : u64 {
  local a : pub u8[340];
  local u : pub u8[64];
  let n : u64 := c_numbers(u, s);
  let k : u64 := 0;
  if n % 4 == 0 && n <= 64 {
    let l : u64 := c_render(a, u, n);
    let ok : u64 := c_equal(s, a[0 :+ l]);
    for i in 0..n / 4 {
      c_copy(g[4 * i :+ 4], u[4 * i :+ 4]);
      if u[4 * i + 1] < 64 { g[4 * i + 1] := u[4 * i + 1] + 192; ok := ok & c_fit(g[4 * i :+ 4]); } else { ok := 0; }
    }
    k := sel(ok, n / 4, 0);
  }
  return k;
}
/-- 1 if the first six lines are short and start with their words. -/
proc c_tops (t : pub u8[]) (s : pub u64[135]) : u64 {
  let ok : u64 := 1;
  for i in 0..6 { ok := ok & (s[i + 1] - s[i] <= 401) & c_starts(t[s[i] :+ s[i + 1] - 1 - s[i]], c_heads[i], c_heads[i + 1] - c_heads[i]); }
  return ok;
}
/-- 1 if k is - or has 128 hexadecimal digits. -/
proc c_keyed (k : pub u8[]) : u64 {
  let ok : u64 := len(k) == 128;
  for i in 0..len(k) { let x : u8 := k[i]; ok := ok & ((48 <= x) & (x <= 57) | (97 <= x) & (x <= 102)); }
  if len(k) == 1 { ok := k[0] == 45; }
  return ok;
}
/-- 1 if the n lines of operators are short and start with their indices; p gets place and length of each operator. -/
proc c_rows (p : mut pub u64[260]) (t : pub u8[]) (s : pub u64[135]) (n : pub u64) : u64 {
  local a : pub u8[21];
  let ok : u64 := 1;
  for i in 0..n {
    let l : u64 := c_dec(a[0 :+ 20], i);
    a[l] := 32;
    let w : u64 := s[7 + i] - 1 - s[6 + i];
    if l + 1 <= w && w <= 100 {
      ok := ok & c_same(t[s[6 + i] :+ l + 1], a[0 :+ l + 1]);
      p[4 + 2 * i] := s[6 + i] + l + 1;
      p[5 + 2 * i] := w - l - 1;
    } else { ok := 0; }
  }
  return ok;
}
/-- 1 if operator i is none of those before; 1 if the n operators are distinct. -/
proc c_first (p : pub u64[260]) (t : pub u8[]) (i : pub u64) : u64 {
  let ok : u64 := 1;
  for j in 0..i { ok := ok & (c_equal(t[p[4 + 2 * i] :+ p[5 + 2 * i]], t[p[4 + 2 * j] :+ p[5 + 2 * j]]) ^ 1); }
  return ok;
}
proc c_distinct (p : pub u64[260]) (t : pub u8[]) (n : pub u64) : u64 {
  let ok : u64 := 1;
  for i in 0..n { ok := ok & c_first(p, t, i); }
  return ok;
}
/-- 1 if t is a naming for the number d. Then hd is its head; p holds the length of the fixed lines, place and length of the key, and from
word 4 on place and length of each operator. -/
proc c_named (p : mut pub u64[260]) (hd : mut pub u8[4]) (t : pub u8[]) (d : pub u64) : u64 {
  local s : pub u64[135];
  local g : pub u8[64];
  local a : pub u8[20];
  let c : u64 := c_lines(s, t);
  let ok : u64 := 0;
  if 6 <= c { ok := c_tops(t, s); }
  if ok == 1 { ok := c_rows(p, t, s, c - 6); }
  if ok == 1 { ok := c_distinct(p, t, c - 6); }
  if ok == 1 {
    let k : u64 := c_sizes(g, t[s[3] + 6 :+ s[4] - s[3] - 7]);
    let l : u64 := c_dec(a, d);
    ok := 0;
    if k != 0 {
      c_copy(hd, g[4 * (d % k) :+ 4]);
      ok := c_equal(t[s[4] + 7 :+ s[5] - s[4] - 8], a[0 :+ l]) & c_keyed(t[s[5] + 4 :+ s[6] - s[5] - 5]) & (c - 6 == hd[2]);
    }
    p[0] := s[4];
    p[1] := s[5] + 4;
    p[2] := s[6] - s[5] - 5;
  }
  return ok;
}
end Threshold.CCode
