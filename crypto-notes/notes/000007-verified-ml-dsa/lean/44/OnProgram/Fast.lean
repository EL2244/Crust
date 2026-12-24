import Routines.Code.Ntt
import Routines.Code.Pack
/-! Faster arithmetic: products in the form of Montgomery, sums that are reduced late, and loops in a form that runs in lanes. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Lang.Notation MlDsa.Code

/-- 2^32 times the entries of zetas, modulo q. -/
def twiddles : Table := ⟨"twiddles", .u32, #[
  4193792, 25847, 5771523, 7861508, 237124, 7602457, 7504169, 466468, 1826347, 2353451, 8021166, 6288512,
  3119733, 5495562, 3111497, 2680103, 2725464, 1024112, 7300517, 3585928, 7830929, 7260833, 2619752, 6271868,
  6262231, 4520680, 6980856, 5102745, 1757237, 8360995, 4010497, 280005, 2706023, 95776, 3077325, 3530437,
  6718724, 4788269, 5842901, 3915439, 4519302, 5336701, 3574422, 5512770, 3539968, 8079950, 2348700, 7841118,
  6681150, 6736599, 3505694, 4558682, 3507263, 6239768, 6779997, 3699596, 811944, 531354, 954230, 3881043,
  3900724, 5823537, 2071892, 5582638, 4450022, 6851714, 4702672, 5339162, 6927966, 3475950, 2176455, 6795196,
  7122806, 1939314, 4296819, 7380215, 5190273, 5223087, 4747489, 126922, 3412210, 7396998, 2147896, 2715295,
  5412772, 4686924, 7969390, 5903370, 7709315, 7151892, 8357436, 7072248, 7998430, 1349076, 1852771, 6949987,
  5037034, 264944, 508951, 3097992, 44288, 7280319, 904516, 3958618, 4656075, 8371839, 1653064, 5130689,
  2389356, 8169440, 759969, 7063561, 189548, 4827145, 3159746, 6529015, 5971092, 8202977, 1315589, 1341330,
  1285669, 6795489, 7567685, 6940675, 5361315, 4499357, 4751448, 3839961, 2091667, 3407706, 2316500, 3817976,
  5037939, 2244091, 5933984, 4817955, 266997, 2434439, 7144689, 3513181, 4860065, 4621053, 7183191, 5187039,
  900702, 1859098, 909542, 819034, 495491, 6767243, 8337157, 7857917, 7725090, 5257975, 2031748, 3207046,
  4823422, 7855319, 7611795, 4784579, 342297, 286988, 5942594, 4108315, 3437287, 5038140, 1735879, 203044,
  2842341, 2691481, 5790267, 1265009, 4055324, 1247620, 2486353, 1595974, 4613401, 1250494, 2635921, 4832145,
  5386378, 1869119, 1903435, 7329447, 7047359, 1237275, 5062207, 6950192, 7929317, 1312455, 3306115, 6417775,
  7100756, 1917081, 5834105, 7005614, 1500165, 777191, 2235880, 3406031, 7838005, 5548557, 6709241, 6533464,
  5796124, 4656147, 594136, 4603424, 6366809, 2432395, 2454455, 8215696, 1957272, 3369112, 185531, 7173032,
  5196991, 162844, 1616392, 3014001, 810149, 1652634, 4686184, 6581310, 5341501, 3523897, 3866901, 269760,
  2213111, 7404533, 1717735, 472078, 7953734, 1723600, 6577327, 1910376, 6712985, 7276084, 8119771, 4546524,
  5441381, 6144432, 7959518, 6094090, 183443, 7403526, 1612842, 4834730, 7826001, 3919660, 8332111, 7018208,
  3937738, 1400424, 7534263, 1976782]⟩
/-- A value below 2q that is p / 2^32 modulo q, for p < 2^32 q. -/
proc mont (p : u64) : u32 {
  let m : u32 := low32(p) *% 4236238847;
  return (p + m * q) >> 32;
}
/-- a := a mod q, for values below 2q. -/
proc lower (a : mut u32[]) { for i in 0..len(a) { a[i] := (a[i] -% q) +% (q & (0 -% ((a[i] -% q) >> 30))); } }
/-- Values below 2^28 go below 2q. -/
proc fold (a : mut u32[]) { for i in 0..len(a) { a[i] := (a[i] & 8388607) + ((a[i] >> 23) << 13) - (a[i] >> 23); } }
proc plus (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := a[i] + b[i]; } }
proc minus (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := a[i] + q - b[i]; } }
proc turn (a : mut u32[]) (x : u32) { for i in 0..len(a) { a[i] := x + q - a[i]; } }
proc fadd (a : mut u32[]) (b : u32[]) { plus(a, b); lower(a); }
proc ffrom (a : mut u32[]) (x : u32) { turn(a, x); lower(a); }
/-- Algorithm 41, two layers at a time; values below q grow to values below 17 q. -/
proc forth (a : mut u32[256]) {
  for l in 0..4 {
    let h : u64 := 64 >> (2 * l);
    let nb : u64 := 1 << (2 * l);
    for b in 0..nb {
      let z : u32 := twiddles[nb + b];
      let y : u32 := twiddles[2 * (nb + b)];
      let x : u32 := twiddles[2 * (nb + b) + 1];
      let s : u64 := 4 * h * b;
      for j in s..s + h {
        let r : u32 := mont(z * a[j + 2 * h]);
        let t : u32 := mont(z * a[j + 3 * h]);
        let u : u32 := a[j];
        let v : u32 := a[j + h];
        let e : u32 := v + t;
        e := mont(y * e);
        let f : u32 := v + 16760834 - t;
        f := mont(x * f);
        a[j] := u + r + e;
        a[j + h] := u + r + 16760834 - e;
        a[j + 2 * h] := u + 16760834 - r + f;
        a[j + 3 * h] := u + 33521668 - r - f;
      }
    }
  }
}
proc fntt (a : mut u32[256]) { forth(a); fold(a); lower(a); }
proc fntts (a : mut u32[]) { for i in 0..len(a) >> 8 { fntt(a[256 * i :+ _]); } }
/-- 2^32 times Algorithm 42, on values below 2q, two layers at a time. -/
proc backward (a : mut u32[256]) {
  for l in 0..3 {
    let h : u64 := 1 << (2 * l);
    let top : u64 := (128 >> (2 * l)) - 1;
    for b in 0..64 >> (2 * l) {
      let z : u32 := twiddles[top - b];
      let y : u32 := twiddles[2 * (top - b) + 1];
      let x : u32 := twiddles[2 * (top - b)];
      let s : u64 := 4 * h * b;
      for j in s..s + h {
        let r : u32 := a[j];
        let t : u32 := a[j + h];
        let u : u32 := a[j + 2 * h];
        let v : u32 := a[j + 3 * h];
        let e : u32 := t + 1072693376 - r;
        e := mont(y * e);
        let f : u32 := v + 1072693376 - u;
        f := mont(x * f);
        a[j] := r + t + u + v;
        a[j + h] := e + f;
        u := u + v + 2145386752 - r - t;
        a[j + 2 * h] := mont(z * u);
        f := f + 16760834 - e;
        a[j + 3 * h] := mont(z * f);
      }
    }
  }
  for j in 0..64 {
    let r : u32 := a[j];
    let t : u32 := a[j + 64];
    let u : u32 := a[j + 128];
    let v : u32 := a[j + 192];
    let e : u32 := t + 1072693376 - r;
    e := mont(5356017 * e);
    let f : u32 := v + 1072693376 - u;
    f := mont(1225192 * f);
    let g : u32 := r + t + u + v;
    a[j] := mont(41978 * g);
    a[j + 64] := e + f;
    u := u + v + 2145386752 - r - t;
    a[j + 128] := mont(4404704 * u);
    f := f + 16760834 - e;
    a[j + 192] := mont(25847 * f);
  }
  fold(a);
  lower(a);
}
/-- One row of Â ∘ ŷ, divided by 2^32. -/
proc frow (w : mut u32[256]) (A : u32[1024]) (y : u32[1024]) {
  for j in 0..256 {
    w[j] := mont(A[j] * y[j] + A[256 + j] * y[256 + j] + A[512 + j] * y[512 + j] + A[768 + j] * y[768 + j]);
  }
}
proc famul (w : mut u32[1024]) (A : u32[4096]) (y : u32[1024]) {
  local t : u32[1024];
  vcopy(t, y);
  for i in 0..4 { forth(t[256 * i :+ _]); }
  for r in 0..4 {
    frow(w[256 * r :+ _], A[1024 * r :+ _], t);
    backward(w[256 * r :+ _]);
  }
}
proc fabar (w : mut u32[1024]) (A : u32[4096]) (y : u32[2048]) {
  famul(w, A, y[0 :+ _]);
  fadd(w, y[1024 :+ 1024]);
}
proc fcmul (v : mut u32[]) (s : u32[]) (c : u32[256]) {
  for i in 0..len(v) >> 8 {
    for j in 0..256 { v[256 * i + j] := mont(c[j] * s[256 * i + j]); }
    backward(v[256 * i :+ _]);
  }
}
/-- w := A z - c t with one inverse transform for each row. -/
proc fback (w : mut u32[1024]) (A : u32[4096]) (z : u32[1024]) (c : u32[256]) (t : u32[1024]) {
  local y : u32[1024];
  local u : u32[256];
  vcopy(y, z);
  for i in 0..4 { forth(y[256 * i :+ _]); }
  for r in 0..4 {
    vcopy(u, t[256 * r :+ 256]);
    forth(u);
    frow(w[256 * r :+ _], A[1024 * r :+ _], y);
    for j in 0..256 {
      let x : u32 := w[256 * r + j] + 16760834 - mont(c[j] * u[j]);
      w[256 * r + j] := mont(4193792 * x);
    }
    backward(w[256 * r :+ _]);
  }
}
proc unpack18 (a : mut u32[]) (o : u8[]) {
  for i in 0..len(a) >> 2 {
    let x : u64 := load64(o[9 * i :+ 8]);
    a[4 * i] := x & 262143;
    a[4 * i + 1] := (x >> 18) & 262143;
    a[4 * i + 2] := (x >> 36) & 262143;
    a[4 * i + 3] := load32(o[9 * i + 5 :+ 4]) >> 14;
  }
}
proc unpack3 (a : mut u32[]) (o : u8[]) { unpack(a, o, 3); }
/-- The low four bits, modulo 5. -/
proc fifth (a : mut u32[256]) { for i in 0..256 { a[i] := (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10); } }
proc unpack10 (a : mut u32[]) (o : u8[]) {
  for i in 0..len(a) >> 2 {
    let x : u32 := load32(o[5 * i :+ 4]);
    a[4 * i] := x & 1023;
    a[4 * i + 1] := (x >> 10) & 1023;
    a[4 * i + 2] := (x >> 20) & 1023;
    a[4 * i + 3] := load32(o[5 * i + 1 :+ 4]) >> 22;
  }
}
proc unpack13 (a : mut u32[]) (o : u8[]) {
  for i in 0..len(a) >> 3 {
    let x : u64 := load64(o[13 * i :+ 8]);
    let y : u64 := load64(o[13 * i + 5 :+ 8]);
    a[8 * i] := x & 8191;
    a[8 * i + 1] := (x >> 13) & 8191;
    a[8 * i + 2] := (x >> 26) & 8191;
    a[8 * i + 3] := (x >> 39) & 8191;
    a[8 * i + 4] := (y >> 12) & 8191;
    a[8 * i + 5] := (y >> 25) & 8191;
    a[8 * i + 6] := (y >> 38) & 8191;
    a[8 * i + 7] := y >> 51;
  }
}
/-- q + x + 2048 y from a = 2 - y and b = 2 - x. -/
proc joint (a : mut u32[1024]) (b : u32[1024]) { for i in 0..1024 { a[i] := 8384515 - b[i] - (a[i] << 11); } }
/-- lift11 gives v = 1024 + x + 2048 (1024 + y). Then low11 sets z := q + γ₁ - z - x, and high11 w := w + q - y. -/
proc lift11 (a : mut u32[1024]) { for i in 0..1024 { a[i] := a[i] + 2098176; } }
proc low11 (z : mut u32[1024]) (v : u32[1024]) { for i in 0..1024 { z[i] := 8512513 - z[i] - (v[i] & 2047); } }
proc high11 (w : mut u32[1024]) (v : u32[1024]) { for i in 0..1024 { w[i] := w[i] + 8381441 - (v[i] >> 11); } }
proc load24 (s : u8[3]) : u32 { return s[0] + (s[1] << 8) + (s[2] << 16); }
/-- pick16 is entry j of d, and put16 writes v at place j; r holds 0, 1, 2, ... -/
proc pick16 (d r : u16[256]) (j : u16) : u16 {
  let old : u16 := 0;
  for k in 0..256 { old := old + (d[k] & (((r[k] ^ j) -% 1) >> 9)); }
  return old;
}
proc put16 (d : mut u16[256]) (r : u16[256]) (j v : u16) { for k in 0..256 { d[k] := d[k] ^ ((d[k] ^ v) & (((r[k] ^ j) -% 1) >> 9)); } }
proc take16 (p : mut u16[64]) (r : u16[64]) (j d : u16) { for k in 0..64 { p[k] := p[k] - (d & (((r[k] ^ j) -% 1) >> 7)); } }
/-- The accepted bytes of SampleInBall, in order; 256 where the stream has run out. -/
proc fplaces (pos : mut u16[64]) (s : u8[256]) (r : u16[256]) {
  for k in 0..64 { pos[k] := 256; }
  let n : u16 := 0;
  for t in 8..256 {
    let j : u16 := s[t];
    let take : u16 := n < 39 && j <= n + 217;
    take16(pos, r[0 :+ _], n + 64 * (1 - take), 256 - j);
    n := n + take;
  }
}
/-- Three times the number of entries outside [lo, hi]. -/
proc out5 (z : u32[1024]) (lo hi : u32) : u32 {
  let f : u32 := 0;
  for n in 0..1024 { f := f + (((z[n] -% lo) | (hi -% z[n])) >> 30); }
  return f;
}
proc ftop (a : u32) : u32 {
  let x : u32 := (a + 127) >> 7;
  return ((x << 13) + (x << 11) + (x << 10) + (x << 3) + (x << 1) + x + 8388608) >> 24;
}
/-- Three times the number of entries that fail the test on LowBits. -/
proc lowfails (w : u32[1024]) : u32 {
  let f : u32 := 0;
  for n in 0..1024 {
    let u : u32 := ftop(w[n]);
    let x : u32 := w[n] + 95153 + (u << 12) + (u << 11) -% ((u << 17) + (u << 16) + ((u + 20) >> 6));
    f := f + ((x | (190306 -% x)) >> 30);
  }
  return f;
}
/-- Three times the number of entries at a distance of γ₂ or more from 0. -/
proc far (v : u32[1024]) : u32 {
  let f : u32 := 0;
  for n in 0..1024 { f := f + (((95231 -% v[n]) & (v[n] -% 8285186)) >> 30); }
  return f;
}
proc tops (a : mut u32[1024]) (b : u32[1024]) {
  for n in 0..1024 { a[n] := ftop(b[n]); }
}
/-- 44 becomes 0, for values up to 44. -/
proc wrap44 (a : mut u32[1024]) { for n in 0..1024 { a[n] := a[n] & ((a[n] -% 44) >> 26); } }
proc differ (a : mut u32[1024]) (b : u32[1024]) { for n in 0..1024 { a[n] := (((a[n] ^ b[n]) & 63) + 63) >> 6; } }
proc total (a : u32[1024]) : u32 {
  let f : u32 := 0;
  for n in 0..1024 { f := f + a[n]; }
  return f;
}
end MlDsa.PCode
