// Registration by cut and choose: M=2^12 seeds, RU=11 of them unopened, g grinding bits. Secrets have 64 bytes (32 in
// Section C), and the table is digested in two levels (Section J).
use crate::base::*;
pub const LM: usize = 12;
pub const M: usize = 1 << LM;
pub const RU: usize = 11;
/// hash n messages of len bytes (stride len) -> ow words each
fn many(m: &[u8], len: usize, n: usize, dom: u64, nr: usize, ow: usize) -> Vec<u64> {
    let mut o = vec![0u64; n.div_ceil(8) * 8 * ow];
    for i in (0..n).step_by(8) {
        unsafe {
            let a = sponge8(m.as_ptr().add(i * len), len, len, dom, nr);
            let p = a.as_ptr() as *const u64;
            for j in 0..8 {
                for w in 0..ow {
                    o[(i + j) * ow + w] = *p.add(8 * w + j)
                }
            }
        }
    }
    o
}
fn by(a: &[u64]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u8, a.len() * 8) }
}
fn msgs(tag: u64, salt: &[u64; 4], base: usize, z: &[u64]) -> Vec<u64> {
    let n = z.len() / 4;
    let mut m = vec![0u64; (n + 8) * 9];
    for i in 0..n {
        m[9 * i] = tag << 56 | (base + i) as u64;
        m[9 * i + 1..9 * i + 5].copy_from_slice(salt);
        m[9 * i + 5..9 * i + 9].copy_from_slice(&z[4 * i..4 * i + 4])
    }
    m
}
/// heap tree (node 1 = root); fix = known nodes overwrite the expansion
fn tree(salt: &[u64; 4], fix: &[(usize, [u64; 4])]) -> Vec<u64> {
    let mut t = vec![0u64; 8 * M];
    for l in 0..=LM {
        let b = 1 << l;
        for (i, z) in fix {
            if i >> l == 1 {
                t[4 * i..4 * i + 4].copy_from_slice(z)
            }
        }
        if l < LM {
            let o = many(by(&msgs(1, salt, b, &t[4 * b..8 * b])), 72, b, gd(G_REG), GR, 8);
            t[8 * b..16 * b].copy_from_slice(&o[..8 * b])
        }
    }
    t
}
/// (s_i, (c_i,a_i)); a_i = W_A(s_i || 0^64), the leaf's format
pub fn leaves(salt: &[u64; 4], base: usize, z: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let n = z.len() / 4;
    let o = many(by(&msgs(2, salt, base, z)), 72, n, gd(G_REG), GR, 12);
    let mut w = vec![0u64; 16 * (n + 8)];
    for i in 0..n {
        w[16 * i..16 * i + 8].copy_from_slice(&o[12 * i..12 * i + 8])
    }
    let a = many(by(&w), 128, n, D_A as u64, 12, 8);
    let mut ca = vec![0u64; 12 * n + 1];
    for i in 0..n {
        ca[12 * i..12 * i + 4].copy_from_slice(&o[12 * i + 8..12 * i + 12]);
        ca[12 * i + 4..12 * i + 12].copy_from_slice(&a[8 * i..8 * i + 8])
    }
    (o, ca)
}
fn dig(salt: &[u64; 4], ctx: &[u8], ca: &[u64]) -> [u8; 32] {
    let h = many(by(ca), 12 * M, 8, gd(G_RH), GR, 4);
    let mut d = [0; 32];
    gt(G_RD, &[by(salt), by(&h), ctx], &mut d);
    d
}
fn chal(d: &[u8; 32], nu: u64, g: u32) -> Option<Vec<usize>> {
    let mut o = [0u8; 8 + 2 * RU];
    gt(G_RCH, &[d, &nu.to_le_bytes()], &mut o);
    if u64::from_le_bytes(o[..8].try_into().unwrap()) & ((1 << g) - 1) != 0 {
        return None;
    }
    let mut s: Vec<usize> = o[8..].chunks(2).map(|c| (c[0] as usize | (c[1] as usize) << 8) % M).collect();
    s.sort();
    s.dedup();
    if s.len() == RU { Some(s) } else { None }
}
fn copath(s: &[usize]) -> Vec<usize> {
    let mut on = vec![false; 2 * M];
    for &i in s {
        let mut n = M + i;
        while n > 0 {
            on[n] = true;
            n /= 2
        }
    }
    (2..2 * M).filter(|&n| !on[n] && on[n / 2]).collect()
}
#[derive(Clone)]
pub struct Reg {
    pub salt: [u64; 4],
    pub d: [u8; 32],
    pub nu: u64,
    pub co: Vec<[u64; 4]>,
    pub ca: Vec<[u64; 12]>,
}
impl Reg {
    pub fn bytes(&self) -> usize {
        72 + 32 * self.co.len() + 96 * self.ca.len()
    }
}
/// bad = indices whose a_i is garbage (cheater). Returns evidence, S, keys s_i, the L-query log z
pub fn prove(rg: &mut Rng, ctx: &[u8], g: u32, bad: &[usize]) -> (Reg, Vec<usize>, Vec<[u64; 8]>, Vec<u64>) {
    loop {
        let mut r = || {
            let (a, b) = (rg.f(), rg.f());
            [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64]
        };
        let (salt, z) = (r(), r());
        let t = tree(&salt, &[(1, z)]);
        let (o, mut ca) = leaves(&salt, 0, &t[4 * M..]);
        for &i in bad {
            ca[12 * i + 4] ^= 1
        }
        let d = dig(&salt, ctx, &ca);
        let nu = grind8(&d, g, G_RCH);
        let Some(s) = chal(&d, nu, g) else { continue };
        return (
            Reg {
                salt,
                d,
                nu,
                co: copath(&s).iter().map(|&n| t[4 * n..4 * n + 4].try_into().unwrap()).collect(),
                ca: s.iter().map(|&i| ca[12 * i..12 * i + 12].try_into().unwrap()).collect(),
            },
            s.clone(),
            s.iter().map(|&i| o[12 * i..12 * i + 8].try_into().unwrap()).collect(),
            t[4 * M..].to_vec(),
        );
    }
}
pub fn verify(r: &Reg, ctx: &[u8], g: u32) -> bool {
    let Some(s) = chal(&r.d, r.nu, g) else { return false };
    let c = copath(&s);
    if c.len() != r.co.len() || r.ca.len() != RU {
        return false;
    }
    let t = tree(&r.salt, &c.iter().cloned().zip(r.co.iter().cloned()).collect::<Vec<_>>());
    let mut ca = leaves(&r.salt, 0, &t[4 * M..]).1;
    for (j, &i) in s.iter().enumerate() {
        ca[12 * i..12 * i + 12].copy_from_slice(&r.ca[j])
    }
    dig(&r.salt, ctx, &ca) == r.d
}
/// good indices and keys from a log of L-queries (i,z)
pub fn extract(r: &Reg, g: u32, log: &[(usize, [u64; 4])]) -> Vec<(usize, [u64; 8])> {
    let s = chal(&r.d, r.nu, g).unwrap();
    let mut o = vec![];
    for (i, z) in log {
        if let Some(j) = s.iter().position(|x| x == i) {
            let (k, ca) = leaves(&r.salt, *i, z);
            if ca[..12] == r.ca[j] {
                o.push((*i, k[..8].try_into().unwrap()))
            }
        }
    }
    o
}
