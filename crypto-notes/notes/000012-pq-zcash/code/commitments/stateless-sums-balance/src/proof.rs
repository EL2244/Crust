//! The late proof of Section F.1: VOLE-in-the-head with a QuickSilver test of degree d.
use crate::{field::*, keccak::*};
use std::arch::x86_64::*;

/// Rounds of the hash, number and depth of the trees, zero bits w, most opened nodes, and degree.
#[derive(Clone, Copy, Debug)]
pub struct ProofParams {
    pub nr: usize,
    pub tau: usize,
    pub depth: usize,
    pub w: u32,
    pub max_nodes: usize,
    pub d: usize,
}

/// A statement. extend maps the witness linearly to all wires, with one for the constant, and eval pushes the constraints.
pub trait Relation {
    fn witness_bits(&self) -> usize;
    fn constraints(&self) -> usize;
    fn extend(&self, q: &[u128], one: u128) -> Vec<u128>;
    fn eval(&self, e: &[u128], b: &mut Batch);
}

/// Packs 128 constraints at a time with powers of X, and adds the packs up with the weights r.
pub struct Batch<'a> {
    r: &'a [u128],
    acc: u128,
    n: usize,
    pub tot: u128,
}
impl<'a> Batch<'a> {
    pub fn new(r: &'a [u128]) -> Batch<'a> {
        Batch { r, acc: 0, n: 0, tot: 0 }
    }
    #[inline(always)]
    pub fn push(&mut self, e: u128) {
        self.acc = mulx(self.acc) ^ e;
        self.n += 1;
        if self.n & 127 == 0 {
            self.tot ^= mul(self.acc, self.r[(self.n >> 7) - 1]);
            self.acc = 0;
        }
    }
    pub fn finish(self) -> u128 {
        self.tot ^ mul(self.acc, self.r[self.n >> 7])
    }
}

/// The batched constraint F at the wires e.
pub fn batched(rel: &dyn Relation, e: &[u128], r: &[u128]) -> u128 {
    let mut b = Batch::new(r);
    rel.eval(e, &mut b);
    b.finish()
}

/// Eight sponge states holding the salt, a position, a seed and a domain byte.
fn seed_state(salt: &[u8], idx: [u64; 8], sd: [u128; 8], ds: u64) -> [V8; 25] {
    let mut s = [v8([0; 8]); 25];
    for i in 0..4 {
        s[i] = v8([u64le(&salt[8 * i..]); 8]);
    }
    s[4] = v8(idx);
    s[5] = v8(sd.map(|x| x as u64));
    s[6] = v8(sd.map(|x| (x >> 64) as u64));
    s[7] = v8([ds; 8]);
    s[20] = v8([1 << 63; 8]);
    s
}

/// Expands every known node of the seed tree, stored as a heap.
fn expand_tree(p: &ProofParams, salt: &[u8], nd: &mut [u128], kn: &mut [bool]) {
    let l = p.tau << p.depth;
    let mut lo = 0;
    while lo < l - 1 {
        let hi = (2 * lo + 1).min(l - 1);
        let ids: Vec<usize> = (lo..hi).filter(|&i| kn[i]).collect();
        for c in ids.chunks(8) {
            let mut ix = [0u64; 8];
            let mut sd = [0u128; 8];
            for (k, &i) in c.iter().enumerate() {
                ix[k] = i as u64;
                sd[k] = nd[i];
            }
            let mut s = seed_state(salt, ix, sd, 0x05);
            perm8(&mut s, p.nr, c.len() as u64);
            let o = [u8x(s[0]), u8x(s[1]), u8x(s[2]), u8x(s[3])];
            for (k, &i) in c.iter().enumerate() {
                nd[2 * i + 1] = o[0][k] as u128 | (o[1][k] as u128) << 64;
                nd[2 * i + 2] = o[2][k] as u128 | (o[3][k] as u128) << 64;
                kn[2 * i + 1] = true;
                kn[2 * i + 2] = true;
            }
        }
        lo = hi;
    }
}

/// Digit t of the challenge.
fn digit(p: &ProofParams, dl: u128, t: usize) -> usize {
    ((dl >> (t * p.depth)) as usize) & ((1 << p.depth) - 1)
}

/// The nodes that open all leaves but the one that each digit names. Leaf b of tree t is leaf b * tau + t.
pub fn opened_nodes(p: &ProofParams, dl: u128) -> Vec<usize> {
    let l = p.tau << p.depth;
    let mut m = Vec::new();
    for t in 0..p.tau {
        let mut i = l - 1 + digit(p, dl, t) * p.tau + t;
        m.push(i);
        while i > 0 {
            i = (i - 1) / 2;
            m.push(i);
        }
    }
    m.sort();
    m.dedup();
    let mut o = Vec::new();
    for &i in &m {
        if i < l - 1 {
            for c in [2 * i + 1, 2 * i + 2] {
                if m.binary_search(&c).is_err() {
                    o.push(c)
                }
            }
        }
    }
    o
}

/// Commitments of tree t, with (u_t, V_t) for the prover (dl = None), or Q_t before corrections for the verifier.
fn tree_vole(
    p: &ProofParams,
    salt: &[u8],
    nd: &[u128],
    t: usize,
    dl: Option<usize>,
    nb: usize,
    com: &mut [u8],
) -> (Vec<u8>, Vec<Vec<u8>>) {
    let l = p.tau << p.depth;
    let w = (nb + 7) / 8;
    let lv = p.depth - 3;
    let z = v8([0; 8]);
    let dd = dl.unwrap_or(0);
    let mut acc = vec![vec![z; w]; lv];
    let mut stk = vec![vec![z; w + 21]; lv + 1];
    let mut cur = vec![z; w + 21];
    for g in 0..1usize << lv {
        let mut ix = [0u64; 8];
        let mut sd = [0u128; 8];
        for k in 0..8 {
            let i = l - 1 + ((8 * g + k) ^ dd) * p.tau + t;
            ix[k] = i as u64;
            sd[k] = nd[i];
        }
        let mut s = seed_state(salt, ix, sd, 0x06);
        perm8(&mut s, p.nr, 8);
        let hid = dl.is_some() && g == 0;
        for j in 0..4 {
            let o = u8x(s[j]);
            for k in (hid as usize)..8 {
                let c = (ix[k] as usize - (l - 1)) * 32 + 8 * j;
                com[c..c + 8].copy_from_slice(&o[k].to_le_bytes());
            }
        }
        cur[..17].copy_from_slice(&s[4..21]);
        let mut n = 17;
        while n < w {
            perm8(&mut s, p.nr, 8);
            cur[n..n + 21].copy_from_slice(&s[..21]);
            n += 21;
        }
        if hid {
            for x in cur.iter_mut() {
                let mut y = u8x(*x);
                y[0] = 0;
                *x = v8(y);
            }
        }
        let mut v = 0;
        while (g >> v) & 1 == 1 {
            let (a, st) = (&mut acc[v], &stk[v]);
            for j in 0..w {
                a[j] = xr(a[j], cur[j]);
                cur[j] = xr(cur[j], st[j]);
            }
            v += 1;
        }
        std::mem::swap(&mut stk[v], &mut cur);
    }
    let red = |x: &[V8], m: usize| {
        let mut o = Vec::with_capacity(8 * w);
        for j in 0..w {
            let y = u8x(x[j]);
            let mut s = 0;
            for k in 0..8 {
                if k & m == m {
                    s ^= y[k]
                }
            }
            o.extend(s.to_le_bytes());
        }
        o.truncate(nb);
        o
    };
    let mut rows: Vec<Vec<u8>> = (0..3).map(|b| red(&stk[lv], 1 << b)).collect();
    for a in &acc {
        rows.push(red(a, 0));
    }
    (red(&stk[lv], 0), rows)
}
fn xor_into(a: &mut [u8], b: &[u8]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= *y
    }
}

/// The linear map of step 2, with 144 bits of output.
fn consistency_hash(k: &[u128], x: &[u8]) -> [u8; 18] {
    let n = x.len() - 18;
    let (mut a, mut b) = (0, 0);
    for (j, c) in x[..n].chunks(16).enumerate() {
        let v = u128le(c);
        a ^= mul(v, k[2 * j]);
        b ^= mul(v, k[2 * j + 1]);
    }
    let mut o = [0u8; 18];
    o[..16].copy_from_slice(&a.to_le_bytes());
    o[16..].copy_from_slice(&b.to_le_bytes()[..2]);
    xor_into(&mut o, &x[n..]);
    o
}

/// From one row per bit of Delta to one field element per bit of U.
fn transpose(rows: &[Vec<u8>], nb: usize) -> Vec<u128> {
    let mut o = vec![0u128; 8 * nb];
    for c in 0..nb {
        let mut col = [0u8; 128];
        for (r, x) in rows.iter().enumerate() {
            col[r] = x[c];
        }
        unsafe {
            let a = _mm512_loadu_si512(col.as_ptr() as *const _);
            let b = _mm512_loadu_si512(col.as_ptr().add(64) as *const _);
            for j in 0..8 {
                let m = _mm512_set1_epi8((1u8 << j) as i8);
                o[8 * c + j] = _mm512_test_epi8_mask(a, m) as u128 | (_mm512_test_epi8_mask(b, m) as u128) << 64;
            }
        }
    }
    o
}

/// n field elements from a challenge.
fn expand_keys(nr: usize, t: &str, s: &[u8], n: usize) -> Vec<u128> {
    h(nr, t, &[s], 16 * n).chunks(16).map(u128le).collect()
}

/// Packs 128 entries with weights X^i.
fn pack(q: &[u128]) -> u128 {
    q.iter().rev().fold(0, |a, &e| mulx(a) ^ e)
}

/// Bytes of the witness and of U.
fn dims(p: &ProofParams, l: usize) -> (usize, usize) {
    let lb = (l + 7) / 8;
    (lb, lb + 16 * (p.d - 1) + 18)
}

/// Bytes of a proof, without iv.
pub fn proof_len(p: &ProofParams, l: usize) -> usize {
    let (_, nb) = dims(p, l);
    p.tau * nb + 16 * p.max_nodes + 32 * p.tau + 20
}
fn digit_mask(p: &ProofParams) -> u128 {
    let b = p.tau * p.depth;
    if b >= 128 {
        !0
    } else {
        (1u128 << b) - 1
    }
}

/// Digits and check bits for eight consecutive counters.
fn third_challenge(p: &ProofParams, pre: &[u8], c0: u32) -> ([u128; 8], [u64; 8]) {
    let mut s = seed_state(pre, std::array::from_fn(|k| c0 as u64 + k as u64), [0; 8], 0x07);
    perm8(&mut s, p.nr, 8);
    let (a, b) = (u8x(s[0]), u8x(s[1]));
    (std::array::from_fn(|k| (a[k] as u128 | (b[k] as u128) << 64) & digit_mask(p)), u8x(s[2]))
}

/// Ways for the prover to depart from F.1, for tests.
#[derive(Clone, Copy, PartialEq)]
pub enum Cheat {
    No,
    /// Pass over that many good counters.
    Skip(usize),
    /// Go on when w is no witness.
    Force,
    /// Go on, and aim at Delta = 0.
    Zero,
    /// Go on, take Delta = 1 whatever ch_3 gives, and fit a_0 to it.
    Pick,
    /// Go on, and fit a_1 to Delta after ch_3.
    Late,
    /// Correct the second tree to another string, in the last bit of the padded witness.
    Split,
}

/// Returns None if w is no witness. Layout: c_2..c_tau, c_1, a_1..a_(d-1), u~, nodes, hidden commitments, D, counter.
/// The trees are corrected to u_1, and c_1 then corrects u_1 to the witness.
pub fn prove(
    p: &ProofParams,
    rel: &dyn Relation,
    w: &[u8],
    stmt: &[u8],
    salt: &[u8],
    root: u128,
    cheat: Cheat,
) -> Option<Vec<u8>> {
    let mut skip = if let Cheat::Skip(n) = cheat { n } else { 0 };
    let l = p.tau << p.depth;
    let (lb, nb) = dims(p, rel.witness_bits());
    let mut nd = vec![0u128; 2 * l - 1];
    let mut kn = vec![false; 2 * l - 1];
    nd[0] = root;
    kn[0] = true;
    expand_tree(p, salt, &mut nd, &mut kn);
    let mut com = vec![0u8; 32 * l];
    let mut u = vec![];
    let mut rows = vec![];
    let mut pf = Vec::with_capacity(proof_len(p, rel.witness_bits()));
    for t in 0..p.tau {
        let (mut ut, r) = tree_vole(p, salt, &nd, t, None, nb, &mut com);
        rows.extend(r);
        if t == 0 {
            u = ut
        } else {
            xor_into(&mut ut, &u);
            pf.extend(ut);
        }
    }
    if cheat == Cheat::Split {
        pf[lb - 1] ^= 0x80
    }
    let mut dw = u[..lb].to_vec();
    xor_into(&mut dw, w);
    pf.extend(dw);
    let hc = joint_digest(p.nr, &com);
    let c1 = h(p.nr, "ch1", &[stmt, salt, &hc, &pf], 32);
    let k = expand_keys(p.nr, "uh", &c1, 2 * (nb / 16 + 1));
    let ut = consistency_hash(&k, &u);
    let vt: Vec<u8> = rows.iter().flat_map(|r| consistency_hash(&k, r)).collect();
    let c2 = h(p.nr, "ch2", &[&c1, &ut, &vt], 32);
    let r = expand_keys(p.nr, "zk", &c2, rel.constraints() / 128 + 1);
    let v = transpose(&rows, nb - 18);
    let wb: Vec<u128> = (0..8 * lb).map(|i| bit(w, i) as u128).collect();
    let (eu, evv) = (rel.extend(&wb, 1), rel.extend(&v[..8 * lb], 0));
    let d = p.d;
    let mut f = vec![batched(rel, &eu, &r)];
    let f0 = f[0];
    if f0 != 0 && matches!(cheat, Cheat::No | Cheat::Skip(_) | Cheat::Split) {
        return None;
    }
    let mut e = eu.clone();
    for y in 1..=d {
        for j in 0..e.len() {
            e[j] = eu[j] ^ mul(evv[j], y as u128);
        }
        f.push(batched(rel, &e, &r));
    }
    let iv: Vec<u128> = (0..2 * d as u128 + 2).map(inv).collect();
    for j in 1..=d {
        for i in (j..=d).rev() {
            f[i] = mul(f[i] ^ f[i - 1], iv[i ^ (i - j)]);
        }
    } // Newton
    let mut c = vec![0u128; d + 1];
    for i in (0..=d).rev() {
        for m in (1..=d).rev() {
            c[m] = c[m - 1] ^ mul(c[m], i as u128);
        }
        c[0] = mul(c[0], i as u128) ^ f[i];
    }
    let mut a: Vec<u128> = (0..d).map(|m| c[d - m]).collect();
    match cheat {
        Cheat::Zero => a[0] = 0,
        Cheat::Pick => a[0] ^= f0,
        _ => {}
    }
    for j in 0..d - 1 {
        a[j] ^= pack(&v[8 * lb + 128 * j..8 * lb + 128 * j + 128]);
        a[j + 1] ^= u128le(&u[lb + 16 * j..]);
    }
    let ab: Vec<u8> = a.iter().flat_map(|x| x.to_le_bytes()).collect();
    let pre = h(p.nr, "ch3", &[&c2, &ab], 32);
    pf.extend(&ab[16..]);
    pf.extend(ut);
    let mut c0 = 0u32;
    loop {
        let (mut dl, g) = third_challenge(p, &pre, c0);
        if cheat == Cheat::Pick {
            dl = [1; 8]
        }
        for k in 0..8 {
            if g[k].trailing_zeros() >= p.w && (dl[k] == 0) == (cheat == Cheat::Zero) {
                let o = opened_nodes(p, dl[k]);
                if o.len() <= p.max_nodes {
                    if skip > 0 {
                        skip -= 1;
                        continue;
                    }
                    if cheat == Cheat::Late {
                        let (at, fix) = (pf.len() - 18 - 16 * (d - 1), (1..d).fold(f0, |x, _| mul(x, dl[k])));
                        xor_into(&mut pf[at..at + 16], &fix.to_le_bytes());
                    }
                    for &i in &o {
                        pf.extend(nd[i].to_le_bytes());
                    }
                    pf.extend(vec![0u8; 16 * (p.max_nodes - o.len())]);
                    for t in 0..p.tau {
                        let i = digit(p, dl[k], t) * p.tau + t;
                        pf.extend(&com[32 * i..32 * i + 32]);
                    }
                    pf.extend(dl[k].to_le_bytes());
                    pf.extend((c0 + k as u32).to_le_bytes());
                    return Some(pf);
                }
            }
        }
        c0 += 8;
    }
}

/// Checks the layout of the opening and expands its nodes. Returns the tree and Delta.
fn open_seeds(p: &ProofParams, ll: usize, pf: &[u8], salt: &[u8]) -> Option<(Vec<u128>, u128)> {
    let l = p.tau << p.depth;
    let (_, nb) = dims(p, ll);
    if pf.len() != proof_len(p, ll) {
        return None;
    }
    let n = pf.len();
    let dl = u128le(&pf[n - 20..]);
    if dl == 0 || dl & !digit_mask(p) != 0 {
        return None;
    }
    let o = opened_nodes(p, dl);
    if o.len() > p.max_nodes {
        return None;
    }
    let so = p.tau * nb;
    if pf[so + 16 * o.len()..so + 16 * p.max_nodes].iter().any(|&x| x != 0) {
        return None;
    }
    let mut nd = vec![0u128; 2 * l - 1];
    let mut kn = vec![false; 2 * l - 1];
    for (j, &i) in o.iter().enumerate() {
        nd[i] = u128le(&pf[so + 16 * j..]);
        kn[i] = true;
    }
    expand_tree(p, salt, &mut nd, &mut kn);
    Some((nd, dl))
}

/// The attack on two proofs with one root: a tree with two different digits is fully open, and gives the witness.
pub fn witness_from_two(p: &ProofParams, ll: usize, a: &[u8], b: &[u8], salt: &[u8]) -> Option<Vec<u8>> {
    let l = p.tau << p.depth;
    let (lb, nb) = dims(p, ll);
    let ((mut nd, da), (other, db)) = (open_seeds(p, ll, a, salt)?, open_seeds(p, ll, b, salt)?);
    let t = (0..p.tau).find(|&t| digit(p, da, t) != digit(p, db, t))?;
    let hidden = l - 1 + digit(p, da, t) * p.tau + t;
    nd[hidden] = other[hidden];
    let mut u = tree_vole(p, salt, &nd, t, None, nb, &mut vec![0; 32 * l]).0;
    if t > 0 {
        xor_into(&mut u, &a[(t - 1) * nb..t * nb]);
    }
    u.truncate(lb);
    xor_into(&mut u, &a[(p.tau - 1) * nb..]);
    Some(u)
}

/// Evaluates F at q / Delta and multiplies by Delta^d, so Delta = 0 is refused.
pub fn verify(p: &ProofParams, rel: &dyn Relation, pf: &[u8], stmt: &[u8], salt: &[u8]) -> bool {
    let l = p.tau << p.depth;
    let (lb, nb) = dims(p, rel.witness_bits());
    let Some((nd, dl)) = open_seeds(p, rel.witness_bits(), pf, salt) else { return false };
    let co = p.tau * nb + 16 * p.max_nodes;
    let mut com = vec![0u8; 32 * l];
    let mut rows = vec![];
    for t in 0..p.tau {
        let dt = digit(p, dl, t);
        let i = dt * p.tau + t;
        com[32 * i..32 * i + 32].copy_from_slice(&pf[co + 32 * t..co + 32 * t + 32]);
        let (_, mut r) = tree_vole(p, salt, &nd, t, Some(dt), nb, &mut com);
        if t > 0 {
            for b in 0..p.depth {
                if dt >> b & 1 == 1 {
                    xor_into(&mut r[b], &pf[(t - 1) * nb..t * nb]);
                }
            }
        }
        rows.extend(r);
    }
    let o1 = (p.tau - 1) * nb;
    let o2 = o1 + lb;
    let o3 = o2 + 16 * (p.d - 1);
    let hc = joint_digest(p.nr, &com);
    let c1 = h(p.nr, "ch1", &[stmt, salt, &hc, &pf[..o2]], 32);
    let k = expand_keys(p.nr, "uh", &c1, 2 * (nb / 16 + 1));
    let ut = &pf[o3..o3 + 18];
    let vt: Vec<u8> = rows
        .iter()
        .enumerate()
        .flat_map(|(j, r)| {
            let mut x = consistency_hash(&k, r);
            if dl >> j & 1 == 1 {
                xor_into(&mut x, ut)
            }
            x
        })
        .collect();
    let c2 = h(p.nr, "ch2", &[&c1, ut, &vt], 32);
    let r = expand_keys(p.nr, "zk", &c2, rel.constraints() / 128 + 1);
    let mut q = transpose(&rows, nb - 18);
    let di = inv(dl);
    let mut rest = 0;
    let mut pw = 1;
    for j in 0..p.d - 1 {
        rest ^= mul(pw, pack(&q[8 * lb + 128 * j..8 * lb + 128 * j + 128]));
        pw = mul(pw, dl);
        rest ^= mul(pw, u128le(&pf[o2 + 16 * j..]));
    }
    q.truncate(8 * lb);
    for j in 0..8 * lb {
        q[j] = mul(q[j], di) ^ bit(&pf[o1..], j) as u128;
    }
    let mut a0 = batched(rel, &rel.extend(&q, 1), &r);
    for _ in 0..p.d {
        a0 = mul(a0, dl);
    }
    a0 ^= rest;
    let mut ab = a0.to_le_bytes().to_vec();
    ab.extend(&pf[o2..o3]);
    let pre = h(p.nr, "ch3", &[&c2, &ab], 32);
    let (d8, g) = third_challenge(p, &pre, u32::from_le_bytes(pf[pf.len() - 4..].try_into().unwrap()));
    d8[0] == dl && g[0].trailing_zeros() >= p.w
}

/// Digest of all leaf commitments: eight interleaved sponges, then one hash.
fn joint_digest(nr: usize, c: &[u8]) -> Vec<u8> {
    let mut s = [v8([0; 8]); 25];
    let mut n = 0;
    for b in c.chunks(64) {
        s[n] = xr(s[n], unsafe { _mm512_loadu_si512(b.as_ptr() as *const _) });
        n += 1;
        if n == 21 {
            perm8(&mut s, nr, 8);
            n = 0
        }
    }
    s[n] = xr(s[n], v8([0x08; 8]));
    s[20] = xr(s[20], v8([1 << 63; 8]));
    perm8(&mut s, nr, 8);
    let o: Vec<u8> = s[..4].iter().flat_map(|x| u8x(*x)).flat_map(|x| x.to_le_bytes()).collect();
    xof(nr, 0x09, &o, 32)
}
