//! The checker of the four layers (Theorem B8 of notes/recursion/sampling-folding-encoding-lemmas.md): the constraints of the BLAKE3 calls become four linear claims on the table.
use crate::field::*;
use crate::layout::*;
use crate::oracle::*;
use base::need;
use prover::hash::SCHED;
use std::sync::OnceLock;

/// The packing of Lemma B5(b), as bytes of GF(2^8).
pub const NU: [u8; 4] = [2, 16, 77, 94];
pub const THETA: [u8; 4] = [147, 138, 218, 126];
/// GF(2^8) = F2[x]/(x^8 + x^4 + x^3 + x + 1) inside K; x goes to the root with the least index in the Cantor basis.
pub fn byte(c: u8) -> K {
    static G: OnceLock<Vec<K>> = OnceLock::new();
    let g = G.get_or_init(|| {
        let r = (2..256).map(point).find(|x| (x.frob(3) + x.frob(2) + x.sq() * *x + *x + K::ONE).is_zero()).unwrap();
        powers(r, 8)
    });
    (0..8).filter(|i| c >> i & 1 == 1).map(|i| g[i]).sum()
}
fn vanish(k: usize, z: K) -> K {
    (0..k).fold(z, |x, _| x.sq() + x)
}
/// s(z) / (z + w_d) for the 256 points, where s vanishes on the first 128. None if z is one of the points.
fn quotients(z: K) -> Option<Vec<K>> {
    if vanish(8, z).is_zero() {
        return None;
    }
    let s = vanish(7, z);
    Some(inverses(&(0..256).map(|d| z + point(d)).collect::<Vec<_>>()).into_iter().map(|x| x * s).collect())
}

type Word = [K; 64];
/// Position z = 32 * call + 4 * nibble + column, moved by k nibbles and c columns.
fn moved(z: usize, k: usize, c: usize) -> usize {
    z & 32 | ((z >> 2) + k & 7) << 2 | (z + c) & 3
}
fn rotated(w: &Word, k: usize, c: usize) -> Word {
    let mut t = [K::ZERO; 64];
    for z in 0..64 {
        t[moved(z, k, c)] = w[z];
    }
    t
}
/// First lane of the inputs and final state in plane l, counted through quarters 0 and 1.
fn io_lane(l: usize) -> usize {
    if l % 3 > 0 {
        10 * l - 10
    } else {
        32 + 10 * (l & 1)
    }
}
/// Lane of committed wire x of plane 0.
fn wire_lane(x: usize) -> usize {
    if x < 24 {
        x / 12 * 32 + 20 + x % 12
    } else {
        x + 40
    }
}
/// The committed place of b2 in plane 0 after half round h.
fn b_place(h: usize, z: usize) -> (usize, usize) {
    if h == 13 {
        (39, z)
    } else if h > 9 {
        (wire_lane(74 + h), z)
    } else {
        (wire_lane(8 * h + (z >> 2 & 7)), z & 35)
    }
}

/// The weights eq(g, .) (1, alpha, alpha^2, alpha^3) pulled back through the linear forms of layer l:
/// on the committed lanes, on the table of the layer below, and on the two lanes of constants.
pub fn pull_back(l: usize, g: &[K], al: K) -> (Vec<Word>, Vec<Word>, [Word; 2]) {
    let (kq, e) = (eq_top(&g[..7]), eq_top(&g[7..]));
    let (a2, a3, io) = (al.sq(), al.sq() * al, io_lane(l));
    let (mut u, mut uw) = (vec![[K::ZERO; 64]; 128], vec![[K::ZERO; 64]; 128]);
    let top = |z: usize| l == 3 && z & 28 == 28; // no carry leaves a word
    let ec: Word = std::array::from_fn(|z| if top(z) { K::ZERO } else { e[z] });
    let (ea, eb): (Word, Word) = (ec.map(|x| x * al), std::array::from_fn(|z| e[z] * a2));
    let mut s: [Word; 4] = std::array::from_fn(|i| std::array::from_fn(|z| kq[112 + i] * e[z]));
    for i in 0..4 {
        u[io + 6 + i] = s[i];
        uw[112 + i] = s[i].map(|x| x * a3);
    }
    for h in (0..14).rev() {
        let (k, sb, sg) = (&kq[8 * h..], if h & 1 == 1 { 3 } else { 1 }, &SCHED[h >> 1][8 * (h & 1)..]);
        uw[8 * h + 6] = s[1];
        s[2] = rotated(&s[2], 0, 2);
        s[3] = rotated(&s[3], 0, 4 - sb);
        for z in 0..64 {
            let w = k[6] * e[z];
            s[1][moved(z, if l < 3 { 2 } else { 1 }, sb)] = w;
            if l == 3 {
                let (a, b) = b_place(h, z);
                u[a][b] += w;
            }
        }
        // adder j: state word p plus state word q, or plus message word q - 4
        let mut add = |s: &mut [Word; 4], j: usize, p: usize, q: usize| {
            for z in 0..64 {
                let (a, b, c, w) = (k[j] * ea[z], k[j] * eb[z], k[j] * ec[z], s[p][z]);
                uw[8 * h + j][z] = w + a + b + c;
                if l == 3 && !top(z) {
                    u[wire_lane(6 * h + j)][z + 4] += c;
                }
                s[p][z] = w + a;
                if q < 4 {
                    s[q][z] += w + b
                } else {
                    let m = sg[2 * (z & 3) + q - 4];
                    u[io + 2 + (m >> 2)][z & 60 | m & 3] += w + b
                }
            }
        };
        let xor = |s: &mut [Word; 4], p: usize, q: usize| {
            for z in 0..64 {
                let x = s[q][z];
                s[p][z] += x;
            }
        };
        xor(&mut s, 2, 1);
        add(&mut s, 5, 2, 3);
        s[3] = rotated(&s[3], 2, 0);
        xor(&mut s, 0, 3);
        add(&mut s, 4, 0, 5);
        add(&mut s, 3, 0, 1);
        s[1] = rotated(&s[1], 3, 0);
        xor(&mut s, 2, 1);
        add(&mut s, 2, 2, 3);
        s[3] = rotated(&s[3], 4, 0);
        xor(&mut s, 0, 3);
        add(&mut s, 1, 0, 4);
        add(&mut s, 0, 0, 1);
    }
    (u[io], u[io + 1]) = (s[0], s[1]);
    if l == 0 {
        for h in 0..14 {
            for z in 0..64 {
                for j in 0..6 {
                    if z & 28 > 0 {
                        u[wire_lane(6 * h + j)][z] += uw[8 * h + j][z];
                    }
                }
                let (a, b) = b_place(h, z);
                u[a][b] += uw[8 * h + 6][z];
            }
        }
    }
    (u, uw, [s[2], s[3]])
}

/// The constants of the calls (IV, counter, length, flags): the distinct values, and the number of each call's value.
pub struct Constants {
    pub all: Vec<[u32; 8]>,
    distinct: Vec<[u32; 8]>,
    of: Vec<usize>,
}
impl Constants {
    pub fn new(all: Vec<[u32; 8]>) -> Constants {
        let mut distinct = all.clone();
        distinct.sort();
        distinct.dedup();
        Constants { of: all.iter().map(|c| distinct.binary_search(c).unwrap()).collect(), all, distinct }
    }
    /// Their fold in plane l against the weights uc.
    fn fold(&self, l: usize, lay: &Layout, eu: &[K], om: &[K], uc: &[Word; 2]) -> K {
        let rows: Vec<K> = om.chunks(2).map(|p| p[0] + p[1]).collect();
        let y: Vec<[K; 2]> = self
            .distinct
            .iter()
            .map(|c| {
                [0, 1].map(|n| {
                    (0..64)
                        .filter(|i| c[i / 8] >> (4 * (i % 8) + l) & 1 == 1)
                        .map(|i| uc[i / 32][32 * n + 4 * (i % 8) + i / 8 % 4])
                        .sum()
                })
            })
            .collect();
        self.of
            .chunks(CALLS)
            .enumerate()
            .map(|(e, tile)| {
                let (lane, t) = if e < lay.c[0] { (0, e) } else { (1, e - lay.c[0]) };
                tile.chunks(2).zip(&rows).map(|(p, r)| *r * (y[p[0]][0] + y[p[1]][1])).sum::<K>()
                    * (0..lay.a[lane]).map(|ah| eu[lay.tile(lane, ah, t)]).sum()
            })
            .sum()
    }
}

/// ct holds the constants of each call, tile by tile through both lanes. Returns the claims of layers 0 to 3.
pub fn check(t: &mut Reader, lay: &Layout, ct: &Constants) -> Option<Vec<Pending>> {
    let (nh, ne) = (lay.nh(), lay.nh() + 4);
    let c = t.draw(Some(8), 17 + ne);
    let (mut tau, mut om, mut q, mut r) = (eq_top(&c[..2]), eq_top(&c[2..9]), c[9..16].to_vec(), c[17..].to_vec());
    let (mut th, mut sx, mut v) = (c[16], c[16].frob(6), K::ZERO);
    let mut out = vec![Pending::default(); 4];
    for l in (0..4).rev() {
        let mut y = t.read(7);
        y.push(v.frob(7) + (0..7).map(|j| y[j].frob(7 - j)).sum());
        let gp = powers(t.coin(3), 8);
        let mut c3 = vec![];
        v = rounds(t, 3, dot(&gp, &y), &mut c3);
        let mut b = t.read(254);
        let mut gj = eq_top(&c3);
        let (mut gam, mut o) = (vec![K::ZERO; 128], om.clone());
        for j in 0..8 {
            let w = gj[j] * gp[j] * (0..4).map(|i| tau[i].frob(j) * byte(THETA[i])).sum();
            for (g, x) in gam.iter_mut().zip(o.iter_mut()) {
                *g += w * *x;
                *x = x.sq();
            }
        }
        if gam[0].is_zero() {
            return None;
        }
        b.insert(0, (v + dot(&gam[1..], &b)) * gam[0].inv());
        b.push(b.iter().copied().sum());
        let z = t.coin(8);
        let lg = quotients(z)?;
        v = (vanish(7, z) + K::ONE) * dot(&lg, &b);
        let mut rho = vec![];
        for i in 0..ne + 13 {
            let m = t.read(3);
            let u = t.coin(2);
            rho.push(u);
            v = m[0] + u * (v + m[1] + m[2] + u * (m[1] + u * m[2]));
            let power = i >= ne + 6;
            let mut x = if i < ne {
                r[i]
            } else if !power {
                q[i - ne]
            } else if i > ne + 6 {
                th.frob(ne + 12 - i)
            } else {
                sx
            };
            for g in &mut gj {
                *g *= if power { u * x } else { x } + u + K::ONE;
                x = x.sq();
            }
        }
        let m = t.read(3);
        if !need("seal.layer.gates", gj.iter().copied().sum::<K>() * (m[0] * m[1] + m[2]) == v) {
            return None;
        }
        let al = t.coin(2);
        v = m[2] + al * (m[0] + al * m[1]);
        let (u, uw, uc) = pull_back(l, &rho[ne..], al);
        (om, tau, r) = (lg[..128].to_vec(), NU.map(byte).to_vec(), rho[..ne].to_vec());
        let re = [&rho[nh..ne], &rho[..nh]].concat();
        let eu = eq_top(&re[..ne - lay.g]);
        v += ct.fold(l, lay, &eu, &om, &uc);
        let mut n = vec![];
        if l > 0 {
            let vw = t.read(1)[0];
            v += vw;
            q.clear();
            let x = rounds(t, 7, vw, &mut q);
            n = t.read(64);
            let y = eq_top(&q).iter().zip(&uw).map(|(e, w)| *e * dot(w, &n)).sum();
            if !need("seal.layer.handover", x == y) {
                return None;
            }
        }
        let mut rs = vec![];
        v = rounds(t, if l % 3 > 0 { 0 } else { 2 }, v, &mut rs);
        rs.resize(2, K::ZERO);
        let mut cube = vec![K::ZERO; CUBE];
        for (e, w) in eq_top(&rs).iter().zip(u.chunks(32)) {
            if !e.is_zero() {
                for (o, x) in cube.iter_mut().zip(w.iter().flatten()) {
                    *o += *e * *x;
                }
            }
        }
        let w = Weight {
            low: re[ne - lay.g..].to_vec(),
            inner: Inner::Packed(om.clone()),
            top: Top::Tiles(eu[..lay.tiles()].to_vec(), [rs[0], rs[1]]),
        };
        out[l] = Pending { v, terms: vec![Term { u: cube, w }] };
        if l > 0 {
            let x = q[6] + K::ONE;
            if x.is_zero() {
                return None;
            }
            sx = q[6] * x.inv();
            th = t.coin(6);
            v = x.inv() * dot(&powers(th, 64), &n);
        }
    }
    Some(out)
}
