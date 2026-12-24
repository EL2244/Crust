import MoulinProg.OPhaseCode
import CoordinatorProg.SiftCode
/-! The coordinator of a phase: answers. All data are public.
pub: 0 hd | 512 st | 1024 challenges | 2560 offsets | 3072 signature | 8192 pk | 12288 commitments | 40960 y^pub | 65536 lists.
hd: 0 a sheet stands, 1 T, 2 f, 3 t, 4 w, 5 n, 6 p, 8 items, 16 U, 32 A, 64 rid, 128 th_1, 192 th_2, 256 mu, 384 holders.
st: 0 challenge, 1 done, 2 void, 3 refused, 4 over, 5 signed, 6 number of challenges, 7 deadlines up to 9, 8 + k list k is known.
sec has 2^18 bytes for each position: 0 open call, 1 call to send, 2 last call, 3 lk, 4 position of check, 5 named, 6 late, 7 ended,
8 key sent, 9 message 1, 10 sum, 11 number of keys, 12 z, 16 + k entry k stand | 128 gave | 256 said | 1024 passed | 2048 sum | 2112 keys,
after ten zeros | 2560, 2688, 4096 entries | 98304 tags | 106496 tickets | 118784 message 1 | 131584 z | 145920 message 3. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc r_part (hd : pub u8[512]) : u64 { let g : u64 := hd[4] - 1 - hd[2]; return 11 + 30 * g; }
proc r_partat (hd : pub u8[512]) (j : pub u64) : u64 { let l : u64 := j_lenp(r_part(hd)); return l + (64 + l) * (j - 1); }
proc r_lockat (hd : pub u8[512]) (lk g : pub u64) : u64 {
  let y : u64 := r_partat(hd, hd[5]);
  for u in 0..g { y := y + 64 + 5376 * ((lk >> u) & 1); }
  return y;
}
proc r_size (hd : pub u8[512]) (k : pub u64) : u64 {
  let n : u64 := 1;
  if k == 0 { n := 10; } else if k == 1 { n := 2 * hd[5]; }
  return n;
}
proc r_entat (k : pub u64) : u64 {
  let y : u64 := 2560 + 128 * k;
  if 2 <= k { y := 30720 * k - 57344; }
  return y;
}
/-- The place of position b among the peers of position a. -/
proc r_slot (a b : pub u64) : u64 { return b - (a < b); }
proc r_nil (s : pub u8[]) : u64 {
  let d : u64 := 0;
  for i in 0..len(s) { d := d | s[i]; }
  return d == 0;
}
/-- 1 if position i with the positions marked in m is a quorum for A. -/
proc r_wide (hd : pub u8[512]) (m : pub u8[128]) (i : pub u64) : u64 {
  let c : u64 := 0;
  let d : u64 := 0;
  for k in 0..hd[4] { if k == i || m[k] == 1 { c := c + 1; d := d + j_bit(hd[32 :+ 16], hd[384 + k]); } }
  return (hd[3] <= c) & (hd[1] <= d);
}
/-- The sum of the view tags for i from those in U; 1 if all have come. -/
proc r_sumu (x : mut pub u8[64]) (sec : pub u8[]) (hd : pub u8[512]) (i : pub u64) : u64 {
  let all : u64 := 1;
  bzero(x);
  for k in 0..hd[4] {
    let b : u64 := j_bit(hd[16 :+ 16], hd[384 + k]);
    if k != i && b == 1 {
      let y : u64 := 262144 * k + 118784 + 64 * r_slot(k, i);
      all := all & sec[262144 * k + 9];
      for t in 0..64 { x[t] := x[t] ^ sec[y + t]; }
    }
  }
  return all;
}
proc r_unlock (h : mut pub u8[262144]) (hd : pub u8[512]) (x : pub u8[64]) (i : pub u64) : u64 {
  local z : pub u8[4224];
  local c : pub u8[5];
  let r : u64 := 0;
  if h[9] == 1 {
    let g : u64 := hd[4] - 1;
    c[0] := 82;
    c[3] := hd[384 + i];
    c[4] := 2;
    xof cshake z[0 :+ 4096] (c[0 :+ 3], x, hd[128 :+ 64], c[3 :+ 2]);
    c[1] := 1;
    xof cshake z[4096 :+ 128] (c[0 :+ 3], x, hd[128 :+ 64], c[3 :+ 2]);
    for k in 0..32 * g + 109 { z[k] := z[k] ^ h[118784 + 64 * g + k]; }
    r := r_nil(z[0 :+ 64]);
    if r == 1 {
      bcopy(h[2048 :+ 64], x);
      h[10] := 1;
      if j_valid(z[64 :+ 45], 10, P) == 1 {
        j_unpackw(h[2560 :+ 80], z[64 :+ 45], P);
        h[16] := 1;
        bcopy(h[98304 :+ 32 * g], z[109 :+ 32 * g]);
      } else { h[5] := 1; }
    }
  }
  return r;
}
/-- The encrypted response t of challenge g is opened with the last key. -/
proc r_content (h : mut pub u8[262144]) (t : mut pub u8[5440]) (g : pub u64) {
  local key : pub u64[10];
  j_ld(key, h[2112 + 80 * h[11] :+ 80]);
  j_shut(t, key, 254 - g);
  if j_valid(t[64 :+ 5376], 1792, q) == 1 { j_unpackw(h[131584 :+ 14336], t[64 :+ 5376], q); h[12] := 1; } else { h[5] := 1; }
}
/-- v marks the positions in the mask a; 1 if it names peers of i only. -/
proc r_marked (v : mut pub u8[128]) (hd : pub u8[512]) (a : pub u8[16]) (i : pub u64) : u64 {
  let ok : u64 := 1;
  for k in 0..hd[4] { v[k] := j_bit(a, hd[384 + k]); }
  for j in 0..128 {
    let hit : u64 := j_bit(a, j) ^ 1;
    for k in 0..hd[4] { hit := hit | ((hd[384 + k] == j) & (k != i)); }
    ok := ok & hit;
  }
  return ok;
}
/-- 1 if all peers of i in U are marked in v and in u. -/
proc r_covers (hd : pub u8[512]) (v u : pub u8[128]) (i : pub u64) : u64 {
  let all : u64 := 1;
  for k in 0..hd[4] {
    let b : u64 := j_bit(hd[16 :+ 16], hd[384 + k]);
    if k != i && b == 1 { all := all & v[k] & u[k]; }
  }
  return all;
}
proc r_unsealed (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) (su : pub u8[64]) (i : pub u64) {
  local v : pub u8[128];
  let go : u64 := 0;
  if len(a) == 16 || len(a) == 80 {
    go := r_marked(v, hd, a[0 :+ 16], i);
    go := go & (r_wide(hd, v, i) == (len(a) == 80));
  }
  if go == 1 && len(a) == 80 {
    if r_covers(hd, v, h[128 :+ 128], i) == 1 && same(a[16 :+ 64], su) == 0 { go := 0; }
    else if h[10] == 1 { go := same(a[16 :+ 64], h[2048 :+ 64]); }
    else { go := r_unlock(h, hd, a[16 :+ 64], i); }
  }
  if go == 1 { for k in 0..hd[4] { h[256 + k] := h[256 + k] | (h[128 + k] & (v[k] ^ 1)); } } else { h[5] := 1; }
}
proc r_checked (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) (i : pub u64) {
  let j : u64 := h[4];
  for u in 0..hd[4] {
    if h[128 + u] == 1 {
      let y : u64 := 32 * r_slot(i, u);
      if r_nil(a[y :+ 32]) == 1 { h[1024 + 128 * j + u] := 1; } else { h[640 + 128 * j + u] := 1; }
      bcopy(h[106496 + 4096 * j + 32 * u :+ 32], a[y :+ 32]);
    }
  }
}
/-- Messages 2 and 3. -/
proc r_second (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) {
  let n : u64 := hd[5];
  let g : u64 := hd[4] - 1;
  let ok : u64 := 0;
  if len(a) == 9 * n + 32 * g { ok := j_valid(a[0 :+ 9 * n], 2 * n, P); }
  if ok == 1 { j_unpackw(h[2688 :+ 16 * n], a[0 :+ 9 * n], P); h[17] := 1; bcopy(h[102400 :+ 32 * g], a[9 * n :+ 32 * g]); } else { h[5] := 1; }
}
proc r_third (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) {
  let c : u64 := r_part(hd);
  let l : u64 := j_lenp(c);
  let m : u64 := r_lockat(hd, h[3], 2 * hd[5]);
  let ok : u64 := 0;
  if len(a) == m { ok := j_valid(a[0 :+ l], c, P); }
  if ok == 1 { j_unpackw(h[4096 :+ 8 * c], a[0 :+ l], P); h[18] := 1; bcopy(h[145920 :+ m], a); } else { h[5] := 1; }
}
proc r_locked (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) (chalIx : pub u64) {
  local t : pub u8[5440];
  let y : u64 := 145920 + r_lockat(hd, h[3], chalIx);
  let ok : u64 := 0;
  if len(a) == 5440 { ok := same(a[0 :+ 64], h[y :+ 64]); }
  if ok == 1 { bcopy(t, a); r_content(h, t, chalIx); } else { h[5] := 1; }
}
proc r_answer (h : mut pub u8[262144]) (hd : pub u8[512]) (a : pub u8[]) (su : pub u8[64]) (i chalIx : pub u64) {
  let k : u64 := h[0];
  let g : u64 := hd[4] - 1;
  h[0] := 0;
  if len(a) == 0 {
    if k == 3 || k == 4 { j_move(h, 128 * k, 128, 128); } else { h[6] := 1; if k == 1 { h[7] := 1; } }
  }
  else if k == 1 { if len(a) == 96 * g + 109 { bcopy(h[118784 :+ 96 * g + 109], a); h[9] := 1; } else { h[5] := 1; } }
  else if k == 2 { r_unsealed(h, hd, a, su, i); }
  else if k == 3 { r_second(h, hd, a); }
  else if k == 4 { r_third(h, hd, a); }
  else if k == 5 { if len(a) == 32 * g { r_checked(h, hd, a, i); } else { h[5] := 1; } }
  else { r_locked(h, hd, a, chalIx); }
}
proc r_take (pub sec : mut pub u8[]) (inp msg priv coins : pub u8[]) {
  local su : pub u8[64];
  let i : u64 := msg[0];
  if pub[0] == 1 && i < pub[4] && pub[516] == 0 {
    if sec[262144 * i] != 0 && sec[262144 * i + 5] == 0 {
      let all : u64 := r_sumu(su, sec, pub[0 :+ 512], i);
      r_answer(sec[262144 * i :+ 262144], pub[0 :+ 512], inp, su, i, pub[512]);
    }
  }
  commit(pub, sec);
  reply(inp[0 :+ 0]);
  stop;
}
end Threshold.JCode
