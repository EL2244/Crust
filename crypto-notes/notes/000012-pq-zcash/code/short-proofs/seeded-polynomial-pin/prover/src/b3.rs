//! BLAKE3 compression as 4 AND layers over 113 committed words
use crate::field::*;
use crate::hash::*;
use std::arch::x86_64::_pext_u32;
use std::sync::OnceLock;
pub const IW: usize = 113;
pub const NX: usize = 2688;
pub const ONE: usize = 3616;
pub const NB: usize = 3617;
pub const SRC: usize = NB + 4 * NX;
const Z: u32 = SRC as u32;
pub fn comp(w: &[u32]) -> [u32; 16] {
    let mut ab = [[0u8; 384]; 8];
    let mut x = [0u32; IW];
    x[..26].copy_from_slice(&w[..26]);
    trace::<false>(&mut x, &mut ab)
}
/// w[0..26] = key, message, counter; writes advice to w[26..113] and the operand bytes ab[2*layer+side][adder]
#[inline(always)]
pub fn trace<const FULL: bool>(w: &mut [u32], ab: &mut [[u8; 384]; 8]) -> [u32; 16] {
    let mut v = [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], IV[0], IV[1], IV[2], IV[3], w[24], w[25], 64, 27];
    let (mut acc, mut nb, mut o, mut n) = (0u64, 0, 26, 0);
    macro_rules! put {
        ($x:expr,$c:expr) => {
            acc |= ($x as u64) << nb;
            nb += $c;
            if nb >= 32 {
                w[o] = acc as u32;
                o += 1;
                acc >>= 32;
                nb -= 32;
            }
        };
    }
    macro_rules! add {
        ($x:expr,$y:expr) => {{
            let (x, y): (u32, u32) = ($x, $y);
            let z = x.wrapping_add(y);
            if FULL {
                unsafe {
                    let c = x ^ y ^ z;
                    let (a, b) = ((x ^ c) & 0x7fffffff, (y ^ c) & 0x7fffffff);
                    for l in 0..4 {
                        ab[2 * l][n] = _pext_u32(a, 0x11111111 << l) as u8;
                        ab[2 * l + 1][n] = _pext_u32(b, 0x11111111 << l) as u8;
                    }
                    put!(_pext_u32(c, 0x11111110), 7);
                    n += 1;
                }
            }
            z
        }};
    }
    for r in 0..7 {
        for g in 0..8 {
            let [a, b, c, d] = GI[g];
            for (h, r1, r2) in [(0, 16, 12), (1, 8, 7)] {
                let m = w[8 + SCHED[r][2 * g + h]];
                let t = add!(v[a], v[b]);
                v[a] = add!(t, m);
                v[d] = (v[d] ^ v[a]).rotate_right(r1);
                v[c] = add!(v[c], v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(r2);
                if FULL && h == 1 && !(r == 6 && g >= 4) {
                    put!(unsafe { _pext_u32(v[b], 0x11111111) }, 8);
                }
            }
        }
    }
    if FULL {
        w[o] = acc as u32;
    }
    std::array::from_fn(|i| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ w[i - 8] })
}
pub struct Dag {
    pub a: [Vec<u32>; 4],
    pub b: [Vec<u32>; 4],
    pub chk: Vec<(u32, u32)>,
    pub n4: Vec<u32>,
    pub out: Vec<u32>,
    pub ops: [Vec<(u32, u32, u32)>; 4],
    pub n: usize,
}
pub fn dag() -> &'static Dag {
    static C: OnceLock<Dag> = OnceLock::new();
    C.get_or_init(|| {
        let mut op: Vec<(u32, u32)> = vec![];
        let mut d = Dag {
            a: std::array::from_fn(|_| vec![Z; NX]),
            b: std::array::from_fn(|_| vec![Z; NX]),
            chk: vec![],
            n4: vec![u32::MAX; NX],
            out: vec![],
            ops: Default::default(),
            n: 0,
        };
        type W = [u32; 32];
        let wd = |o: usize| -> W { std::array::from_fn(|i| (32 * o + i) as u32) };
        let cs = |x: u32| -> W { std::array::from_fn(|i| if x >> i & 1 == 1 { ONE as u32 } else { Z }) };
        fn xo(op: &mut Vec<(u32, u32)>, a: u32, b: u32) -> u32 {
            if a == Z {
                b
            } else if b == Z {
                a
            } else if a == b {
                Z
            } else {
                op.push((a, b));
                Z + op.len() as u32
            }
        }
        let mut v: Vec<W> =
            (0..8).map(wd).chain(IV[..4].iter().map(|x| cs(*x))).chain([wd(24), wd(25), cs(64), cs(27)]).collect();
        let (mut adv, mut n) = (832u32, 0usize);
        macro_rules! add {
            ($x:expr,$y:expr) => {{
                let (x, y): (W, W) = ($x, $y);
                let mut c = Z;
                let mut z = [Z; 32];
                for i in 0..32 {
                    let a = xo(&mut op, x[i], c);
                    z[i] = xo(&mut op, a, y[i]);
                    if i < 31 {
                        let (l, s) = (i % 4, 8 * n + i / 4);
                        d.a[l][s] = a;
                        d.b[l][s] = xo(&mut op, y[i], c);
                        if l == 3 {
                            d.n4[s] = d.chk.len() as u32;
                            d.chk.push((adv, c));
                            c = adv;
                            adv += 1;
                        } else {
                            c = xo(&mut op, (NB + NX * l + s) as u32, c);
                        }
                    }
                }
                n += 1;
                z
            }};
        }
        macro_rules! xr {
            ($x:expr,$y:expr,$r:expr) => {{
                let (x, y): (W, W) = ($x, $y);
                let z: W = std::array::from_fn(|i| xo(&mut op, x[(i + $r) % 32], y[(i + $r) % 32]));
                z
            }};
        }
        for r in 0..7 {
            for g in 0..8 {
                let [a, b, c, e] = GI[g];
                for (h, r1, r2) in [(0, 16, 12), (1, 8, 7)] {
                    let t = add!(v[a], v[b]);
                    v[a] = add!(t, wd(8 + SCHED[r][2 * g + h]));
                    v[e] = xr!(v[e], v[a], r1);
                    v[c] = add!(v[c], v[e]);
                    v[b] = xr!(v[b], v[c], r2);
                    if h == 1 && !(r == 6 && g >= 4) {
                        for i in (0..32).step_by(4) {
                            d.chk.push((adv, v[b][i]));
                            v[b][i] = adv;
                            adv += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(adv, 3600);
        for i in 0..16 {
            let z = if i < 8 { xr!(v[i], v[i + 8], 0) } else { xr!(v[i], wd(i - 8), 0) };
            d.out.extend(z);
        }
        d.n = SRC + 1 + op.len();
        for l in 0..4 {
            let mut m = vec![false; d.n];
            for x in d.a[l].iter().chain(&d.b[l]) {
                m[*x as usize] = true;
            }
            if l == 3 {
                for x in &d.out {
                    m[*x as usize] = true;
                }
                for x in &d.chk {
                    m[x.1 as usize] = true;
                }
            }
            for i in (0..op.len()).rev() {
                let k = SRC + 1 + i;
                if m[k] {
                    m[op[i].0 as usize] = true;
                    m[op[i].1 as usize] = true;
                    d.ops[l].push((k as u32, op[i].0, op[i].1));
                }
            }
            assert!((NB + NX * l..SRC).all(|k| !m[k]));
        }
        d
    })
}
impl Dag {
    pub fn pull(&self, l: usize, w: &mut [F]) {
        unsafe {
            let p = w.as_mut_ptr();
            for &(k, a, b) in &self.ops[l] {
                let x = *p.add(k as usize);
                *p.add(k as usize) = F::O;
                *p.add(a as usize) += x;
                *p.add(b as usize) += x;
            }
        }
    }
}
