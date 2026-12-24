import Caller.Sizes
import Lang.KeccakProg
/-! Procedures and entries that the tests of all calling programs share. They ask no oracle: the hash functions are the sponge itself. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Lang.Kp Threshold.Caller

def c_words : Table := ⟨"c_words", .u8, ("owner use family sizes number key keygenleavejointest of sharing".toList.map Char.toNat).toArray⟩

proc c_copy (a : mut u8[]) (b : u8[]) { for i in 0..len(a) { a[i] := b[i]; } }
/-- 1 if the strings, which have one length, are equal. The time depends on the length only. -/
proc c_same (a b : u8[]) : u64 {
  let d : u8 := 0;
  for i in 0..len(a) { d := d | (a[i] ^ b[i]); }
  return d == 0;
}
/-- 1 if the strings are equal, lengths too. -/
proc c_equal (a b : pub u8[]) : u64 {
  let r : u64 := 0;
  if len(a) == len(b) { r := c_same(a, b); }
  return r;
}
/-- The number in at most 8 bytes, and back. -/
proc c_num (a : pub u8[]) : u64 {
  let x : u64 := 0;
  for i in 0..len(a) { x := x + (a[i] << 8 * i); }
  return x;
}
proc c_le (a : mut pub u8[]) (x : pub u64) { for i in 0..len(a) { a[i] := low8(x >> 8 * i); } }
/-- len(a) bytes of c_words from o on; 1 if a starts with the n bytes of c_words from o on. -/
proc c_word (a : mut pub u8[]) (o : pub u64) { for i in 0..len(a) { a[i] := c_words[o + i]; } }
proc c_starts (a : pub u8[]) (o n : pub u64) : u64 {
  let r : u64 := 0;
  if n <= len(a) {
    r := 1;
    for i in 0..n { r := r & (a[i] == c_words[o + i]); }
  }
  return r;
}
/-- x in decimal at the start of a, which has 20 bytes or more; the result is the number of digits. -/
proc c_dec (a : mut pub u8[]) (x : pub u64) : u64 {
  let n : u64 := 1;
  let y : u64 := x / 10;
  for i in 0..19 { if y != 0 { n := n + 1; y := y / 10; } }
  y := x;
  for i in 0..n { a[n - 1 - i] := 48 + y % 10; y := y / 10; }
  return n;
}
proc c_hex (a : mut pub u8[]) (b : pub u8[]) {
  for i in 0..len(b) {
    let h : u8 := b[i] >> 4;
    let l : u8 := b[i] & 15;
    a[2 * i] := h + sel(h < 10, 48, 87);
    a[2 * i + 1] := l + sel(l < 10, 48, 87);
  }
}
/-- The numbers in b, in decimal with commas, at the start of a, which has 4 len(b) + 20 bytes or more; the result is the length. -/
proc c_list (a : mut pub u8[]) (b : pub u8[]) : u64 {
  let n : u64 := 0;
  for i in 0..len(b) {
    if i != 0 { a[n] := 44; n := n + 1; }
    let l : u64 := c_dec(a[n :+ 20], b[i]);
    n := n + l;
  }
  return n;
}

/-- 64 bytes of the sponge with this rate and suffix, on a followed by b. -/
proc c_sponge (out : mut u8[64]) (a b : u8[]) (rate d : pub u64) {
  local st : u64[25];
  let p : u64 := sponge_absorb(0, rate, st, a);
  p := sponge_absorb(p, rate, st, b);
  sponge_squeeze(p, rate, d, st, out);
}
proc c_sha3 (out : mut u8[64]) (a b : u8[]) { c_sponge(out, a, b, 72, 6); }
proc c_hmac (out : mut sec u8[64]) (key : sec u8[64]) (m : sec u8[]) {
  local k : sec u8[72];
  local h : sec u8[64];
  c_copy(k[0 :+ 64], key);
  for i in 0..72 { k[i] := k[i] ^ 54; }
  c_sha3(h, k, m);
  for i in 0..72 { k[i] := k[i] ^ 106; }
  c_sha3(out, k, h);
}
/-- The closing hash of b, with the mark m if k is 1. -/
proc c_closing (out : mut u8[64]) (b : u8[]) (m : pub u8[ML]) (k : pub u64) {
  local h : u8[64];
  c_sha3(h, b, b[0 :+ 0]);
  if k == 1 { c_sha3(out, m, h); } else { c_copy(out, h); }
}
/-- 1 if f is a whole file of n bytes and its closing hash; f has n + 64 bytes. -/
proc c_whole (f : u8[]) (n : pub u64) (m : pub u8[ML]) (k : pub u64) : u64 {
  local h : u8[64];
  c_closing(h, f[0 :+ n], m, k);
  return c_same(h, f[n :+ 64]);
}
/-- The length of the file at place o of the sheet, plus 1; 0 if it is missing. A file that is longer than max counts as empty. -/
proc c_file (pub : pub u8[]) (o max : pub u64) : u64 {
  let n : u64 := c_num(pub[o :+ 8]);
  if max + 1 < n { n := 1; }
  return n;
}
/-- 1 if the file at o is whole, with n bytes and no mark. -/
proc c_opens (pub : pub u8[]) (o n : pub u64) : u64 {
  let r : u64 := 0;
  if c_num(pub[o :+ 8]) == n + 65 { r := c_whole(pub[o + 8 :+ n + 64], n, pub[0 :+ ML], 0); }
  return r;
}
proc c_bound (pub : pub u8[]) (o : pub u64) (h : pub u8[64]) : u64 { return c_opens(pub, o, 64) & c_same(pub[o + 8 :+ 64], h); }
proc c_later (pub : pub u8[]) (o now : pub u64) : u64 {
  let r : u64 := 1;
  if c_num(pub[o :+ 8]) != 0 { r := c_opens(pub, o, 8) & (c_num(pub[o + 8 :+ 8]) < now); }
  return r;
}

proc c_key (k : pub u8[EK]) : u64 {
  let ok : u64 := 1;
  for b in 0..(EK - 32) / 48 {
    let any : u64 := 0;
    for j in 0..16 {
      let v : u64 := c_num(k[48 * b + 3 * j :+ 3]);
      ok := ok & (v % 4096 < 3329) & (v / 4096 < 3329);
      any := any | v;
    }
    ok := ok & (any != 0);
  }
  return ok;
}
/-- 1 if the n keys in b are valid; 1 if k is none of them; 1 if they are distinct. -/
proc c_keys (b : pub u8[]) (n : pub u64) : u64 {
  let ok : u64 := 1;
  for i in 0..n { ok := ok & c_key(b[EK * i :+ EK]); }
  return ok;
}
proc c_new (b : pub u8[]) (n : pub u64) (k : pub u8[EK]) : u64 {
  let ok : u64 := 1;
  for i in 0..n { ok := ok & (c_same(b[EK * i :+ EK], k) ^ 1); }
  return ok;
}
proc c_apart (b : pub u8[]) (n : pub u64) : u64 {
  let ok : u64 := 1;
  for i in 0..n { ok := ok & c_new(b, i, b[EK * i :+ EK]); }
  return ok;
}
/-- 1 if f is a whole secret with the mark m; then s holds key, index, hash of the naming and mark. -/
proc c_secret (s : mut pub u8[EK + 65 + ML]) (f : sec u8[]) (m : pub u8[ML]) : u64 {
  let ok : u64 := 0;
  if len(f) == EK + SK + 129 + ML {
    ok := reveal(c_whole(f, EK + SK + 65 + ML, m, 0));
    if ok == 1 {
      reveal s[0 :+ EK] := f[0 :+ EK];
      reveal s[EK :+ 65 + ML] := f[EK + SK :+ 65 + ML];
      ok := c_same(s[EK + 65 :+ ML], m);
    }
  }
  return ok;
}
/-- The line of an approval, from the entry, both numbers, the name, three hashes and the mark; the result is its length. -/
proc c_line (a : mut pub u8[700]) (e d other : pub u64) (name : pub u8[]) (h : pub u8[192]) (m : pub u8[ML]) : u64 {
  let n : u64 := 4;
  if e == 1 { n := 6; c_word(a[0 :+ 6], 34); } else if e == 3 { n := 5; c_word(a[0 :+ 5], 40); } else { c_word(a[0 :+ 4], 45); }
  a[n] := 32;
  let l : u64 := c_dec(a[n + 1 :+ 20], d);
  n := n + 1 + l;
  a[n] := 32;
  l := c_dec(a[n + 1 :+ 20], other);
  n := n + 1 + l;
  a[n] := 32;
  if e == 1 { a[n + 1] := 45; n := n + 2; } else { c_hex(a[n + 1 :+ 128], name[0 :+ 64]); n := n + 129; }
  for i in 0..3 { a[n + 129 * i] := 32; c_hex(a[n + 129 * i + 1 :+ 128], h[64 * i :+ 64]); }
  a[n + 387] := 32;
  c_copy(a[n + 388 :+ ML], m);
  a[n + 388 + ML] := 10;
  return n + 389 + ML;
}
/-- 1 if M is the line on which a sharing is tested. -/
proc c_tested (M : pub u8[]) (d : pub u64) (name text : pub u8[64]) : u64 {
  local a : pub u8[300];
  c_word(a[0 :+ 15], 49);
  a[15] := 32;
  let n : u64 := c_dec(a[16 :+ 20], d);
  n := n + 16;
  a[n] := 32;
  c_hex(a[n + 1 :+ 128], name);
  a[n + 129] := 32;
  c_hex(a[n + 130 :+ 128], text);
  a[n + 258] := 10;
  return c_equal(M, a[0 :+ n + 259]);
}

proc c_hash (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[64];
  local b : sec u8[64];
  c_sha3(a, inp, msg);
  c_sha3(b, priv, coins);
  commit(pub, sec); reply(a, b); stop;
}
proc c_ending (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1];
  local h : sec u8[64];
  a[0] := 16;
  if len(pub) < ML || len(inp) != 1 { commit(pub, sec); reply(a); stop; }
  if 1 < inp[0] { commit(pub, sec); reply(a); stop; }
  c_closing(h, priv, pub[0 :+ ML], inp[0]);
  let s : sec u64 := 0;
  if len(coins) == 64 { s := c_same(h, coins); }
  let r : u64 := reveal(s);
  a[0] := r;
  commit(pub, sec); reply(a, h); stop;
}
proc c_place (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[EK + 66 + ML];
  a[0] := 16;
  if len(pub) < ML { commit(pub, sec); reply(a[0 :+ 1]); stop; }
  let ok : u64 := c_secret(a[1 :+ EK + 65 + ML], priv, pub[0 :+ ML]);
  if ok == 0 { commit(pub, sec); reply(a[0 :+ 1]); stop; }
  a[0] := 1;
  commit(pub, sec); reply(a[0 :+ EK + 66]); stop;
}
proc c_valid (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1];
  a[0] := 16;
  if len(msg) % EK == 0 && len(msg) <= 128 * EK { if c_keys(msg, len(msg) / EK) == 1 { a[0] := 1; } }
  commit(pub, sec); reply(a); stop;
}
proc c_young (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local a : pub u8[1];
  a[0] := 16;
  if len(inp) == 40 {
    let t : u64 := c_num(inp[0 :+ 8]);
    let u : u64 := c_num(inp[8 :+ 8]);
    let life : u64 := c_num(inp[16 :+ 8]);
    let b : u64 := c_num(inp[24 :+ 8]);
    let w : u64 := c_num(inp[32 :+ 8]);
    if life <= 1073741824 && b <= u && w <= t {
      if u - b < life { if t - w < life * 1000000000 && (t - w) / 1000000000 <= u - b + 1 + (u - b) / 1024 { a[0] := 1; } }
    }
  }
  commit(pub, sec); reply(a); stop;
}
end Threshold.CCode
