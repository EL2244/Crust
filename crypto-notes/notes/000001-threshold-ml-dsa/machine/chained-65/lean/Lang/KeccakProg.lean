import Lang.Notation
/-! Keccak-f[1600] and the sponge as procedures. -/
namespace Threshold.Lang.Kp
open Threshold.Lang Threshold.Lang.Notation

def keccak_rc : Table := ⟨"keccak_rc", .u64, #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]⟩
/-- The state of cSHAKE256 after its fixed first block. -/
def cshake_start : Table := ⟨"cshake_start", .u64, #[
  0xff38d6bc983825ac, 0xb0e56fbf676462f3, 0x540022f437c3e151, 0xbfabec797b994081, 0x65135bd9e0dcae75, 0xf6a1d3a833120b9d,
  0xd3167e8247fc6bf6, 0xfce847c3f9d4a25b, 0xd06ecfba7166e635, 0x67c757ada272be76, 0x6c916f5041f3bf10, 0xce6104a67650f087,
  0x66890cfb961cca15, 0x88e28d4a9886af56, 0x646c9fa761c69f46, 0xf38b224653395571, 0x6d167cfd9f8c024a, 0xfc72b4d8478e2f3c,
  0xf15bdbf95ec705a0, 0x28e816347c4866d8, 0x4ea351e45f7de5a3, 0x511f8ae967e46e84, 0xb6a12bf0e1e234d8, 0x6e996b5e712b486b,
  0x58d6e4e46e3a8d68]⟩

/-- Two rounds in each pass: from the lanes a to the lanes e, and back. -/
proc keccak_f (a : mut u64[25]) {
  let a0 : u64 := a[0];
  let a1 : u64 := a[1];
  let a2 : u64 := a[2];
  let a3 : u64 := a[3];
  let a4 : u64 := a[4];
  let a5 : u64 := a[5];
  let a6 : u64 := a[6];
  let a7 : u64 := a[7];
  let a8 : u64 := a[8];
  let a9 : u64 := a[9];
  let a10 : u64 := a[10];
  let a11 : u64 := a[11];
  let a12 : u64 := a[12];
  let a13 : u64 := a[13];
  let a14 : u64 := a[14];
  let a15 : u64 := a[15];
  let a16 : u64 := a[16];
  let a17 : u64 := a[17];
  let a18 : u64 := a[18];
  let a19 : u64 := a[19];
  let a20 : u64 := a[20];
  let a21 : u64 := a[21];
  let a22 : u64 := a[22];
  let a23 : u64 := a[23];
  let a24 : u64 := a[24];
  for r in 0..12 {
    let c0 := a0 ^ a5 ^ a10 ^ a15 ^ a20;
    let c1 := a1 ^ a6 ^ a11 ^ a16 ^ a21;
    let c2 := a2 ^ a7 ^ a12 ^ a17 ^ a22;
    let c3 := a3 ^ a8 ^ a13 ^ a18 ^ a23;
    let c4 := a4 ^ a9 ^ a14 ^ a19 ^ a24;
    let d0 := c4 ^ rotl(c1, 1);
    let d1 := c0 ^ rotl(c2, 1);
    let d2 := c1 ^ rotl(c3, 1);
    let d3 := c2 ^ rotl(c4, 1);
    let d4 := c3 ^ rotl(c0, 1);
    let b0 := rotl(a0 ^ d0, 0);
    let b1 := rotl(a6 ^ d1, 44);
    let b2 := rotl(a12 ^ d2, 43);
    let b3 := rotl(a18 ^ d3, 21);
    let b4 := rotl(a24 ^ d4, 14);
    let e0 := b0 ^ (~b1 & b2) ^ keccak_rc[2 * r];
    let e1 := b1 ^ (~b2 & b3);
    let e2 := b2 ^ (~b3 & b4);
    let e3 := b3 ^ (~b4 & b0);
    let e4 := b4 ^ (~b0 & b1);
    let b5 := rotl(a3 ^ d3, 28);
    let b6 := rotl(a9 ^ d4, 20);
    let b7 := rotl(a10 ^ d0, 3);
    let b8 := rotl(a16 ^ d1, 45);
    let b9 := rotl(a22 ^ d2, 61);
    let e5 := b5 ^ (~b6 & b7);
    let e6 := b6 ^ (~b7 & b8);
    let e7 := b7 ^ (~b8 & b9);
    let e8 := b8 ^ (~b9 & b5);
    let e9 := b9 ^ (~b5 & b6);
    let b10 := rotl(a1 ^ d1, 1);
    let b11 := rotl(a7 ^ d2, 6);
    let b12 := rotl(a13 ^ d3, 25);
    let b13 := rotl(a19 ^ d4, 8);
    let b14 := rotl(a20 ^ d0, 18);
    let e10 := b10 ^ (~b11 & b12);
    let e11 := b11 ^ (~b12 & b13);
    let e12 := b12 ^ (~b13 & b14);
    let e13 := b13 ^ (~b14 & b10);
    let e14 := b14 ^ (~b10 & b11);
    let b15 := rotl(a4 ^ d4, 27);
    let b16 := rotl(a5 ^ d0, 36);
    let b17 := rotl(a11 ^ d1, 10);
    let b18 := rotl(a17 ^ d2, 15);
    let b19 := rotl(a23 ^ d3, 56);
    let e15 := b15 ^ (~b16 & b17);
    let e16 := b16 ^ (~b17 & b18);
    let e17 := b17 ^ (~b18 & b19);
    let e18 := b18 ^ (~b19 & b15);
    let e19 := b19 ^ (~b15 & b16);
    let b20 := rotl(a2 ^ d2, 62);
    let b21 := rotl(a8 ^ d3, 55);
    let b22 := rotl(a14 ^ d4, 39);
    let b23 := rotl(a15 ^ d0, 41);
    let b24 := rotl(a21 ^ d1, 2);
    let e20 := b20 ^ (~b21 & b22);
    let e21 := b21 ^ (~b22 & b23);
    let e22 := b22 ^ (~b23 & b24);
    let e23 := b23 ^ (~b24 & b20);
    let e24 := b24 ^ (~b20 & b21);
    let cx0 := e0 ^ e5 ^ e10 ^ e15 ^ e20;
    let cx1 := e1 ^ e6 ^ e11 ^ e16 ^ e21;
    let cx2 := e2 ^ e7 ^ e12 ^ e17 ^ e22;
    let cx3 := e3 ^ e8 ^ e13 ^ e18 ^ e23;
    let cx4 := e4 ^ e9 ^ e14 ^ e19 ^ e24;
    let dx0 := cx4 ^ rotl(cx1, 1);
    let dx1 := cx0 ^ rotl(cx2, 1);
    let dx2 := cx1 ^ rotl(cx3, 1);
    let dx3 := cx2 ^ rotl(cx4, 1);
    let dx4 := cx3 ^ rotl(cx0, 1);
    let bx0 := rotl(e0 ^ dx0, 0);
    let bx1 := rotl(e6 ^ dx1, 44);
    let bx2 := rotl(e12 ^ dx2, 43);
    let bx3 := rotl(e18 ^ dx3, 21);
    let bx4 := rotl(e24 ^ dx4, 14);
    a0 := bx0 ^ (~bx1 & bx2) ^ keccak_rc[2 * r + 1];
    a1 := bx1 ^ (~bx2 & bx3);
    a2 := bx2 ^ (~bx3 & bx4);
    a3 := bx3 ^ (~bx4 & bx0);
    a4 := bx4 ^ (~bx0 & bx1);
    let bx5 := rotl(e3 ^ dx3, 28);
    let bx6 := rotl(e9 ^ dx4, 20);
    let bx7 := rotl(e10 ^ dx0, 3);
    let bx8 := rotl(e16 ^ dx1, 45);
    let bx9 := rotl(e22 ^ dx2, 61);
    a5 := bx5 ^ (~bx6 & bx7);
    a6 := bx6 ^ (~bx7 & bx8);
    a7 := bx7 ^ (~bx8 & bx9);
    a8 := bx8 ^ (~bx9 & bx5);
    a9 := bx9 ^ (~bx5 & bx6);
    let bx10 := rotl(e1 ^ dx1, 1);
    let bx11 := rotl(e7 ^ dx2, 6);
    let bx12 := rotl(e13 ^ dx3, 25);
    let bx13 := rotl(e19 ^ dx4, 8);
    let bx14 := rotl(e20 ^ dx0, 18);
    a10 := bx10 ^ (~bx11 & bx12);
    a11 := bx11 ^ (~bx12 & bx13);
    a12 := bx12 ^ (~bx13 & bx14);
    a13 := bx13 ^ (~bx14 & bx10);
    a14 := bx14 ^ (~bx10 & bx11);
    let bx15 := rotl(e4 ^ dx4, 27);
    let bx16 := rotl(e5 ^ dx0, 36);
    let bx17 := rotl(e11 ^ dx1, 10);
    let bx18 := rotl(e17 ^ dx2, 15);
    let bx19 := rotl(e23 ^ dx3, 56);
    a15 := bx15 ^ (~bx16 & bx17);
    a16 := bx16 ^ (~bx17 & bx18);
    a17 := bx17 ^ (~bx18 & bx19);
    a18 := bx18 ^ (~bx19 & bx15);
    a19 := bx19 ^ (~bx15 & bx16);
    let bx20 := rotl(e2 ^ dx2, 62);
    let bx21 := rotl(e8 ^ dx3, 55);
    let bx22 := rotl(e14 ^ dx4, 39);
    let bx23 := rotl(e15 ^ dx0, 41);
    let bx24 := rotl(e21 ^ dx1, 2);
    a20 := bx20 ^ (~bx21 & bx22);
    a21 := bx21 ^ (~bx22 & bx23);
    a22 := bx22 ^ (~bx23 & bx24);
    a23 := bx23 ^ (~bx24 & bx20);
    a24 := bx24 ^ (~bx20 & bx21);
  }
  a[0] := a0;
  a[1] := a1;
  a[2] := a2;
  a[3] := a3;
  a[4] := a4;
  a[5] := a5;
  a[6] := a6;
  a[7] := a7;
  a[8] := a8;
  a[9] := a9;
  a[10] := a10;
  a[11] := a11;
  a[12] := a12;
  a[13] := a13;
  a[14] := a14;
  a[15] := a15;
  a[16] := a16;
  a[17] := a17;
  a[18] := a18;
  a[19] := a19;
  a[20] := a20;
  a[21] := a21;
  a[22] := a22;
  a[23] := a23;
  a[24] := a24;
}

proc sponge_start (a : mut u64[25]) {
  for i in 0..25 { a[i] := cshake_start[i]; }
}

/-- Adds the low byte of b at position p of the state. -/
proc sponge_xor (p : pub u64) (b : u64) (a : mut u64[25]) {
  a[p >> 3] := a[p >> 3] ^ (low8(b) << 8 * (p & 7));
}

/-- Absorbs m from position p of the block on; the result is the new position. -/
proc sponge_absorb (p rate : pub u64) (a : mut u64[25]) (m : u8[]) : u64 {
  let pos : u64 := p;
  for i in 0..len(m) {
    sponge_xor(pos, m[i], a);
    pos := pos + 1;
    if pos == rate { keccak_f(a); pos := 0; }
  }
  return pos;
}

proc store_lane (v : u64) (out : mut u8[8]) {
  out[0] := low8(v);
  out[1] := low8(v >> 8);
  out[2] := low8(v >> 16);
  out[3] := low8(v >> 24);
  out[4] := low8(v >> 32);
  out[5] := low8(v >> 40);
  out[6] := low8(v >> 48);
  out[7] := low8(v >> 56);
}

/-- The first len(out) bytes of the state. -/
proc sponge_read (out : mut u8[]) (a : u64[25]) {
  for i in 0..len(out) >> 3 { store_lane(a[i], out[8 * i :+ 8]); }
  for j in len(out) - (len(out) & 7)..len(out) { out[j] := low8(a[j >> 3] >> 8 * (j & 7)); }
}

/-- Pads at position p with the suffix d, and fills out. -/
proc sponge_squeeze (p rate d : pub u64) (a : mut u64[25]) (out : mut u8[]) {
  sponge_xor(p, d, a);
  sponge_xor(rate - 1, 128, a);
  let blocks : u64 := len(out) / rate;
  for i in 0..blocks {
    keccak_f(a);
    sponge_read(out[rate * i :+ rate], a);
  }
  let rest : u64 := len(out) % rate;
  if rest != 0 {
    keccak_f(a);
    sponge_read(out[rate * blocks :+ rest], a);
  }
}

end Threshold.Lang.Kp
