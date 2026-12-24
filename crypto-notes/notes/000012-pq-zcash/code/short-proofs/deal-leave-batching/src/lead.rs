//! The lead: steps 1 to 9 of Section B.4.
use crate::class::*;
use crate::hash::*;
use crate::large::*;
use crate::link::Link;
use crate::small::*;
use crate::wallet::Deal;
use std::arch::x86_64::*;

const ZB: usize = WIRES / 8;
type Word = [V3; 4];
/// The sum of psi_g (a_g b_g + c_g) at a fold, or with TOP the sum of psi_g a_g b_g for the linear parts of the forms
/// at the sum of two folds.
struct GateSum<'a, const TOP: bool> {
    z: [&'a [V3]; 2],
    eq: &'a [V3],
    acc: [Acc; 4],
    sum: Acc,
    k: usize,
}
impl<const TOP: bool> GateSum<'_, TOP> {
    #[inline(always)]
    unsafe fn next(&mut self) {
        self.k += 1;
        if self.k % 16 == 0 || self.k == GATE_WORDS {
            for i in 0..4 {
                mac(&mut self.sum, &red(&self.acc[i]), &self.eq[(self.k - 1) / 16 * 4 + i]);
                self.acc[i] = A0;
            }
        }
    }
}
#[inline(always)]
unsafe fn rotate<const T: i32>(a: &Word, s: usize) -> Word {
    std::array::from_fn(|i| std::array::from_fn(|k| _mm512_alignr_epi64::<T>(a[(i + s + 1) % 4][k], a[(i + s) % 4][k])))
}
impl<const TOP: bool> Forms for GateSum<'_, TOP> {
    type W = Word;
    #[inline(always)]
    fn wire(&mut self, j: usize) -> Word {
        std::array::from_fn(|i| {
            if TOP { unsafe { add(&self.z[0][4 * j + i], &self.z[1][4 * j + i]) } } else { self.z[0][4 * j + i] }
        })
    }
    fn konst(&mut self, c: u32) -> Word {
        std::array::from_fn(|i| {
            [unsafe { _mm512_maskz_set1_epi64(if TOP { 0 } else { (c >> (8 * i)) as u8 }, 1) }, Z, Z]
        })
    }
    #[inline(always)]
    fn xor(&mut self, a: &mut Word, b: &Word) {
        for i in 0..4 {
            a[i] = unsafe { add(&a[i], &b[i]) }
        }
    }
    fn sel(&mut self, a: &Word, s: &Sel) -> Word {
        let e = elements(a);
        blocks(&s.map(|i| e.get(i as usize).copied().unwrap_or(F::ZERO))).try_into().unwrap()
    }
    #[inline(always)]
    fn gate(&mut self, a: &Word, b: &Word, c: &Word) {
        unsafe {
            let w = _mm512_set1_epi64(tables().beta[self.k % 16] as i64);
            for i in 0..4 {
                let p = mul(&a[i], &b[i]);
                mack(&mut self.acc[i], &if TOP { p } else { add(&p, &c[i]) }, w);
            }
            self.next()
        }
    }
    #[inline(never)]
    fn add(&mut self, x: &mut Word, y: &Word, j: usize) {
        unsafe {
            let (o, w) = (self.wire(j), _mm512_set1_epi64(tables().beta[self.k % 16] as i64));
            for i in 0..4 {
                let u = std::array::from_fn(|k| _mm512_alignr_epi64::<7>(o[i][k], if i > 0 { o[i - 1][k] } else { Z }));
                let a = add(&x[i], &u);
                let p = mul(&a, &add(&y[i], &u));
                mack(&mut self.acc[i], &if TOP { p } else { add(&p, &add(&o[i], &u)) }, w);
                x[i] = add(&a, &y[i]);
            }
            self.next()
        }
    }
    #[inline(always)]
    fn xor_rot(&mut self, d: &mut Word, a: &Word, n: usize) {
        self.xor(d, a);
        *d = unsafe {
            match n % 8 {
                0 => rotate::<0>(d, n / 8),
                4 => rotate::<4>(d, n / 8),
                _ => rotate::<7>(d, n / 8),
            }
        }
    }
}
fn gate_sum<const TOP: bool>(a: &[V3], b: &[V3], eq: &[V3]) -> F {
    let mut c = GateSum::<TOP> { z: [a, b], eq, acc: [A0; 4], sum: A0, k: 0 };
    lane(&mut c);
    total(&c.sum)
}
/// Phi_tau at a vector of wires
pub fn phi(tau: &[F], z: &[V3]) -> F {
    gate_sum::<false>(z, z, &blocks(&eq_table(tau, F::ONE)))
}

/// What the challenges up to r give both the lead and the verifier.
pub struct Point {
    pub z: F,
    pub pads: [Vec<F>; 2],
    pub ports: Vec<F>,
}
impl Point {
    pub fn new(c: &Class, theta: &[F], lambda: &[F], r: F) -> Point {
        let s = s_all(r, c.lg() + 1);
        let z = s[c.lg()];
        let th: Vec<F> =
            theta.chunks(c.m).map(|t| t.iter().zip(lambda).fold(F::ZERO, |s, (a, b)| s + *a * *b)).collect();
        Point { z, pads: [pad_weights(z, z * s[4]), pad_weights(F::ONE, z)], ports: port_weights(&th) }
    }
    /// (M0, M) of step 6
    pub fn merge(&self, psi: &[F], sigma: &[F], al: F) -> (F, Vec<F>) {
        let p = powers(al, 6);
        let e = eq_table(sigma, p[1]);
        let (m0, mut m) = combine_forms([
            &e,
            &e.iter().map(|x| *x * al).collect::<Vec<_>>(),
            &psi.iter().map(|x| *x * p[3]).collect::<Vec<_>>(),
        ]);
        for (x, w) in m.iter_mut().zip(&self.ports) {
            *x += *w * p[4];
        }
        for (a, x) in m[REAL..REAL + 384].iter_mut().enumerate() {
            *x += self.pads[0][a] * p[3] + self.pads[1][a] * p[5];
        }
        (m0, m)
    }
}
pub fn powers(x: F, n: usize) -> Vec<F> {
    let mut p = vec![F::ONE];
    for i in 1..n {
        p.push(p[i - 1] * x);
    }
    p
}
pub fn bitmap(s: &[bool]) -> Vec<u8> {
    s.chunks(8).map(|c| c.iter().enumerate().fold(0, |b, (i, x)| b | (*x as u8) << i)).collect()
}
pub fn weights(xi: &[F], s: &[bool]) -> Vec<F> {
    eq_table(xi, F::ONE).iter().zip(s).map(|(e, x)| if *x { *e } else { F::ZERO }).collect()
}
fn fold1(a: &[F], r: F) -> Vec<F> {
    a.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect()
}

/// Ways in which a dishonest lead may depart from the protocol, for the tests. Slots in accept go into S_1 and S, those
/// in early only into S_1, and those in late only into S.
#[derive(Default, Clone)]
pub struct Cheat {
    pub accept: Vec<usize>,
    pub early: Vec<usize>,
    pub late: Vec<usize>,
    pub drop: Vec<usize>,
    pub statements: Option<Vec<Vec<u8>>>,
    pub lies: Vec<Lie>,
}
/// A false message. The first five kinds change one value so that the verifier's current claim is met: epsilon*,
/// ell_i*, a*, b*, or an entry of f_j.
/// The last two add 1 to the value at zeta on level j, or send a nonce that fails the grinding on level j.
#[derive(Clone, Copy, PartialEq)]
pub enum Lie {
    Eps,
    Ell(usize),
    A,
    B,
    Message(usize),
    Zeta(usize),
    Nonce(usize),
}
struct Writer {
    t: Transcript,
    proof: Vec<u8>,
}
impl Writer {
    fn send(&mut self, m: &[u8], n: usize) -> Vec<F> {
        self.proof.extend(m);
        self.t.draw(m, n)
    }
    fn query(&mut self, f: &[F], level: usize, grind: bool) -> Option<Query> {
        let mut m = [bytes(f), &[0; 8]].concat();
        self.t.grind(&mut m, level)?;
        if !grind {
            let n = m.len() - 8;
            let least = crate::class::word(&m[n..], 0);
            m[n..].copy_from_slice(&least.wrapping_sub(1).to_le_bytes())
        }
        self.proof.extend(&m);
        Some(self.t.query(&m, level))
    }
}
/// Sends a message to every server, the lead's own last, and passes on the pieces of the answers with their numbers. It
/// fails unless the pieces have the lengths lens.
fn ask(
    servers: &mut [Box<dyn Link + '_>],
    msg: &dyn Fn(usize) -> Vec<u8>,
    deltas: &[&[u8]],
    lens: &[usize],
    f: &mut dyn FnMut(usize, usize, &[u8]),
) -> Option<()> {
    for (i, s) in servers.iter_mut().enumerate().rev() {
        let (mut n, mut fits) = (0, true);
        (s.call(&msg(i), if i == 0 { deltas } else { &[] }, &mut |p| {
            fits &= lens.get(n) == Some(&p.len());
            if fits {
                f(i, n, p)
            }
            n += 1
        }) && fits
            && n == lens.len())
        .then_some(())?;
    }
    Some(())
}
fn put(first: bool, dst: &mut [u8], src: &[u8]) {
    if first { dst.copy_from_slice(src) } else { xor_into(dst, src) }
}

/// Returns the statements and the proof. answer(c, tau) asks the wallet of slot c in one-trip mode. A deal of the wrong
/// shape counts as an empty slot.
pub fn prove(
    c: &Class,
    pks: &[&[u8]],
    deals: &[Deal],
    servers: &mut [Box<dyn Link + '_>],
    answer: &mut dyn FnMut(usize, &[F]) -> Option<Vec<u8>>,
    cheat: &Cheat,
) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    let (m, n, b, kappa, k, nh, el) = (c.m, c.slots(), c.b, c.kappa(), c.k, c.m + 32, c.e_len());
    assert!(deals.len() == n - 1 && servers.len() == k);
    let empty = Deal::empty(c);
    let deals: Vec<&Deal> = deals.iter().map(|d| if d.fits(c) { d } else { &empty }).collect();
    let xs = cheat.statements.clone().unwrap_or_else(|| deals.iter().map(|d| d.x.clone()).collect());
    let mut w = Writer { t: Transcript::new(c.number), proof: vec![] };
    // Step 1
    let (mut roots, mut sigma) = (vec![0; 32 * k], F::ZERO);
    ask(
        servers,
        &|i| {
            let mut v = [&[1], &pks.concat()[..]].concat();
            for d in &deals {
                v.extend(&d.x);
                v.extend(&d.cts[i]);
            }
            v
        },
        &deals.iter().map(|d| &d.delta[..]).collect::<Vec<_>>(),
        &[56],
        &mut |i, _, p| {
            roots[32 * i..][..32].copy_from_slice(&p[..32]);
            sigma += read_f(&p[32..]);
        },
    )?;
    let id = blake3::hash(&crate::wallet::session_id(c, pks));
    w.proof = [id.as_bytes(), &roots[..], bytes(&[sigma])].concat();
    let ch = w.t.draw(&[id.as_bytes(), &xs.concat()[..], &w.proof[32..]].concat(), 11);
    let tau = &ch[..10];
    // Step 2
    let (mut e, mut y) = (vec![0u8; n * el + 64], vec![F::ZERO; n]);
    ask(servers, &|_| [&[2], bytes(&ch)].concat(), &[], &vec![el + 24; n - 1], &mut |i, s, p| {
        put(i == k - 1, &mut e[(s + 1) * el..][..el], &p[..el]);
        y[s + 1] += read_f(&p[el..]);
    })?;
    if c.one_trip {
        for s in 1..n {
            if let Some(a) = answer(s, tau).filter(|a| a.len() == el) {
                xor_into(&mut e[s * el..][..el], &a);
            }
        }
    }
    let groups = nh.div_ceil(64);
    let fill = |g: usize, p: usize, o: &mut [Kv; 16]| {
        for t in 0..24 {
            o[t / 2][t % 2] = unsafe {
                _mm512_maskz_loadu_epi8(
                    if g + 1 == groups { !0 >> 32 } else { !0 },
                    e.as_ptr().add(p / 16 * el + t * nh + 64 * g) as _,
                )
            };
        }
    };
    let quot = Rows { class: c.number, tree: QUOTIENTS, groups, half: true, used: n / 16, fill: &fill };
    let tree = quot.commit(vec![[Z; 8]; N_0 / 16]);
    let (theta, y0, yw) = c.compress_glue(ch[10]);
    let s1: Vec<bool> = (0..n)
        .map(|s| {
            s > 0 && y[s] == right_side(y0, &yw, &xs[s - 1]) || cheat.accept.contains(&s) || cheat.early.contains(&s)
        })
        .collect();
    let g1 = weights(&w.send(&[bytes(&tree.root), &bitmap(&s1)].concat(), b), &s1);
    // Step 3
    let mut t = vec![F::ZERO; 2 * m + 12];
    ask(servers, &|_| [&[3], bytes(&g1)].concat(), &[], &[24 * (2 * m + 12)], &mut |_, _, p| {
        xor_into(bytes_mut(&mut t), p)
    })?;
    let r = w.send(&[bytes(&t[..m - 1]), bytes(&t[m..])].concat(), 1)[0];
    // Step 4
    let (mut z, mut tails): (Vec<V3>, _) = (prover::field::zeroed(n * ZB), vec![Z3; TAIL / 8 << kappa]);
    ask(
        servers,
        &|_| [&[4], bytes(&[r])].concat(),
        &[],
        &(0..33 << kappa).map(|j| 24 * if j % 33 == 0 { TAIL } else { WIRES }).collect::<Vec<_>>(),
        &mut |i, j, p| {
            let (lo, h) = (j / 33, j % 33);
            put(
                i == k - 1,
                bytes_mut(if h == 0 {
                    &mut tails[lo * TAIL / 8..][..TAIL / 8]
                } else {
                    &mut z[(lo + (h - 1 << kappa)) * ZB..][..ZB]
                }),
                p,
            )
        },
    )?;
    let pt = Point::new(c, &theta, &plane_weights(m, r), r);
    let (eq, pads, ports) = (blocks(&eq_table(tau, F::ONE)), pt.pads.clone().map(|p| blocks(&p)), blocks(&pt.ports));
    let (map, mut fq, mut buf) = (BitMap::new(&helper_weights(m, r)), vec![Z3; 32 * n], vec![0u8; nh / 8 * 192]);
    for s in 1..n {
        unsafe {
            for t in 0..24 {
                for g in 0..groups {
                    let x: [u64; 8] = std::mem::transmute(flip8(ld(e.as_ptr().add(s * el + t * nh + 64 * g))));
                    for (j, x) in (8 * g..nh / 8).zip(x) {
                        buf[192 * j + 8 * t..][..8].copy_from_slice(&x.to_le_bytes());
                    }
                }
            }
            for i in 0..3 {
                fq[32 * s + 8 * i..][..8].copy_from_slice(&map.elements(buf.as_ptr().add(64 * i), 192));
            }
        }
    }
    let basis = blocks(&pad_weights(pt.z, F::ZERO)[..192]);
    let eps: Vec<F> = fq.chunks(32).map(|f| dot(f, &basis)).collect();
    let (mut gv, mut hv, mut jv, mut top) = (vec![], vec![], vec![], vec![]);
    for p in z.chunks(2 * ZB) {
        let (p, q) = p.split_at(ZB);
        top.push(gate_sum::<true>(p, q, &eq));
        for x in [p, q] {
            gv.push(gate_sum::<false>(x, x, &eq) + dot(&x[REAL / 8..], &pads[0]));
            hv.push(dot(x, &ports));
            jv.push(dot(&x[REAL / 8..], &pads[1]));
        }
    }
    let s: Vec<bool> = (0..n)
        .map(|i| {
            (s1[i] && gv[i] == eps[i] && !cheat.early.contains(&i)
                || cheat.accept.contains(&i)
                || cheat.late.contains(&i))
                && !cheat.drop.contains(&i)
        })
        .collect();
    let ch = w.send(&bitmap(&s), b + 1);
    let (g0, nu) = (weights(&ch[..b], &s), ch[b]);
    // Step 5
    let mut eps = g0.iter().zip(&eps).fold(F::ZERO, |s, (a, b)| s + *a * *b);
    // A liar follows gap, the verifier's claim minus the true value. Each round multiplies it by the challenge.
    let lie = |l: Lie| cheat.lies.contains(&l);
    let (mut gap, mut wrong) = (F::ZERO, [F::ZERO; 6]);
    if !cheat.lies.is_empty() {
        t[m - 1] = (1..n).fold(sigma, |a, s| a + g1[s] * right_side(y0, &yw, &xs[s - 1]));
        gap = (0..n).fold(eps + nu * (eval(&t, r) + jv[0]), |a, s| a + g0[s] * gv[s] + nu * g1[s] * hv[s]);
    }
    if lie(Lie::Eps) {
        eps += gap;
        (wrong[0], gap) = (gap, F::ZERO);
    }
    let (mut g, mut g1, mut e0): (_, Vec<F>, _) = (g0.clone(), g1.iter().map(|x| *x * nu).collect(), vec![F::ZERO; n]);
    e0[0] = nu;
    let (mut rho, mut f) = (vec![], vec![Z3; 1 << 16]);
    for round in 0..b {
        if round == kappa {
            f[..TAIL / 8].copy_from_slice(&tails[..TAIL / 8]);
            f[TAIL / 8..][..32 * ZB].copy_from_slice(&z[..32 * ZB]);
        }
        let mut p = [F::ZERO; 3];
        let h = gv.len() / 2;
        let d = |a: &[F], j: usize| a[2 * j] + a[2 * j + 1];
        for j in 0..h {
            p[0] += g[2 * j] * gv[2 * j] + g1[2 * j] * hv[2 * j] + e0[2 * j] * jv[2 * j];
            p[1] += g[2 * j] * top[j] + d(&g, j) * (d(&gv, j) + top[j]) + d(&g1, j) * d(&hv, j) + d(&e0, j) * d(&jv, j);
            p[2] += d(&g, j) * top[j];
        }
        let x = w.send(&[if round == 0 { bytes(std::slice::from_ref(&eps)) } else { &[] }, bytes(&p)].concat(), 1)[0];
        rho.push(x);
        gap = gap * x;
        gv = (0..h).map(|j| gv[2 * j] + x * (d(&gv, j) + top[j] + x * top[j])).collect();
        for a in [&mut g, &mut g1, &mut e0, &mut hv, &mut jv] {
            *a = fold1(a, x);
        }
        let xv = unsafe { splat(&x) };
        let halve = |z: &mut [V3], l: usize, j: usize| {
            for i in 0..l {
                z[j * l + i] = unsafe { fold(&z[2 * j * l + i], &z[(2 * j + 1) * l + i], &xv) }
            }
        };
        top.clear();
        for j in 0..h {
            halve(&mut z, ZB, j);
            if j % 2 == 1 {
                top.push(gate_sum::<true>(&z[(j - 1) * ZB..], &z[j * ZB..], &eq));
            }
        }
        if round < kappa {
            for j in 0..h / 32 {
                halve(&mut tails, TAIL / 8, j);
            }
        }
    }
    // Step 6
    let psi = psi(tau);
    let [mut a, mut bb, _] = forms_at(&elements(&z[..ZB]));
    drop(z);
    let l0 = (0..a.len()).fold(F::ZERO, |s, i| s + psi[i] * a[i] * bb[i]);
    let (mut ps, mut sg, mut l) = (psi.clone(), vec![], [l0, gv[0] + l0, hv[0], jv[0]]);
    for (i, weight) in [g[0], g[0], g1[0], e0[0]].iter().enumerate() {
        if lie(Lie::Ell(i)) {
            let d = gap * weight.inv();
            l[i] += d;
            if i > 0 { (wrong[2 + i], gap) = (d, F::ZERO) } else { gap = d }
        }
    }
    for round in 0..14 {
        let mut p = [F::ZERO; 3];
        for ((s, a), b) in ps.chunks(2).zip(a.chunks(2)).zip(bb.chunks(2)) {
            let (u0, u2, d) = (a[0] * b[0], (a[0] + a[1]) * (b[0] + b[1]), s[0] + s[1]);
            p[0] += s[0] * u0;
            p[1] += s[0] * u2 + d * (a[1] * b[1] + u0 + u2);
            p[2] += d * u2;
        }
        let x = w.send(&[if round == 0 { bytes(&l).to_vec() } else { vec![] }, bytes(&p).to_vec()].concat(), 1)[0];
        sg.push(x);
        gap = gap * x;
        for v in [&mut ps, &mut a, &mut bb] {
            *v = fold1(v, x);
        }
    }
    if lie(Lie::A) {
        wrong[1] = gap * (ps[0] * bb[0]).inv()
    } else if lie(Lie::B) {
        wrong[2] = gap * (ps[0] * a[0]).inv()
    }
    let al = w.send(bytes(&[a[0] + wrong[1], bb[0] + wrong[2]]), 1)[0];
    let mm = blocks(&pt.merge(&psi, &sg, al).1);
    // Step 7
    let (mut om, mut oq) = (vec![Z3; 1 << 16], vec![Z3; 32 * n]);
    for (hi, e) in eq_table(&rho[kappa..], F::ONE).iter().enumerate() {
        axpy(&mut om[TAIL / 8 + hi * ZB..][..ZB], *e, &mm);
    }
    for (o, g) in oq.chunks_mut(32).zip(&g0) {
        axpy(o, *g, &basis);
    }
    let ch = w.send(bytes(&[dot(&om, &fq), dot(&oq, &f)]), 2);
    axpy(&mut f, ch[0], &fq);
    axpy(&mut om, ch[1], &oq);
    gap = powers(al, 6)[1..].iter().zip(&wrong[1..]).fold(ch[0] * ch[1] * wrong[0], |s, (p, e)| s + *p * *e);
    // Steps 8 and 9. prev holds the codeword and tree of the previous level, or None at level 0, whose columns the
    // servers open.
    let mut prev: Option<(Vec<V>, Tree)> = None;
    for j in 1..=4 {
        let vars = 23 - 4 * j;
        let len = N0 >> (4 * (j - 1));
        let mut next = None;
        if lie(Lie::Message(j)) {
            let i = (0..len / 8).find(|&i| !unpack(&om[i])[0].is_zero())?;
            let mut e = unpack(&f[i]);
            e[0] += gap * unpack(&om[i])[0].inv();
            f[i] = pack(&e);
            gap = F::ZERO;
        }
        let (q, zeta) = if j < 4 {
            let (t, d, _) = LEVELS[j];
            let (lg, np) = (vars - 4, t << d);
            let mut cw = vec![Z; 6 * np.next_multiple_of(1 << lg)];
            for x0 in (0..np).step_by(1 << lg) {
                unsafe { fft_rows(cw.as_mut_ptr().add(6 * x0), f.as_ptr() as *const V, 6, lg, x0, np) }
            }
            let (mut leaves, p) = (vec![[0; 4]; np], cw.as_ptr() as *const u8);
            chains(
                np,
                6,
                |_| ZERO.as_ptr(),
                |i, c| unsafe { p.add(384 * i + 64 * c) },
                |i, s| tweak(LEAF, c.number, QUOTIENTS + j as u64, s, i),
                |i, d| leaves[i] = d,
            );
            let tr = Tree::new(c.number, QUOTIENTS + j as u64, d, &leaves);
            let zeta = w.send(bytes(&tr.root), 1)[0];
            next = Some((cw, tr));
            let mut tz = vec![Z3; om.len()];
            add_ten(&mut tz, zeta, vars, F::ONE);
            (
                w.query(&[dot(&f[..len / 8], &tz) + F::k(lie(Lie::Zeta(j)) as u64)], j - 1, !lie(Lie::Nonce(j - 1)))?,
                Some(tz),
            )
        } else {
            (w.query(&elements(&f)[..108], 3, !lie(Lie::Nonce(3)))?, None)
        };
        let dl = powers(q.delta, 2 + q.xs.len() * if j == 1 { 16 } else { 1 });
        if let Some(tz) = zeta {
            axpy(&mut om, dl[1], &tz);
        }
        match &prev {
            None => {
                let mut open = vec![Vec::<u8>::new(); k];
                let mut lens = vec![(2 * (m + 192) << kappa) + 32 + 64 * height(8); q.xs.len()];
                lens.push(32 * q.xs.len());
                ask(
                    servers,
                    &|_| std::iter::once(5).chain(q.xs.iter().flat_map(|x| (*x as u16).to_le_bytes())).collect(),
                    &[],
                    &lens,
                    &mut |i, o, p| {
                        if o < q.xs.len() {
                            open[i].extend(p)
                        }
                    },
                )?;
                w.proof.extend(open.concat());
                for (x, col) in q.xs.iter().zip(quot.columns(&q.xs)) {
                    w.proof.extend(col);
                    tree.path(*x, &mut w.proof);
                }
                add_bit_weights(&mut om, &q.xs, &dl[2..]);
            }
            Some((cw, tr)) => {
                for x in &q.xs {
                    w.proof.extend(bytes(&cw[6 * x..6 * x + 6]));
                    tr.path(*x, &mut w.proof);
                }
                for (o, e) in om.iter_mut().zip(blocks(&prover::pcs::weights(
                    &q.xs.iter().map(|x| *x as u64).collect::<Vec<_>>(),
                    &dl[2..],
                    vars,
                    LEVELS[j - 1].1,
                ))) {
                    *o = unsafe { add(o, &e) };
                }
            }
        }
        for i in 0..if j < 4 { 4 } else { 7 } {
            let x = w.send(bytes(&plain_round(&f[..len.div_ceil(8 << i)], &om)), 1)[0];
            if x.is_zero() {
                return None;
            }
            gap = gap * x;
            fold_low(&mut f, x);
            fold_low(&mut om, x);
        }
        prev = next;
    }
    Some((xs, w.proof))
}
/// om += the sum of dl[16 o + u] wt_{xs[o], u}. Bit a of that sum at u' + 16 p is Tr(beta_u' H_a[p]), where H_a is a
/// transposed encoding over K.
fn add_bit_weights(om: &mut [V3], xs: &[usize], dl: &[F]) {
    let t = tables();
    let (dual, back) =
        (KMap::new(|u| t.theta[u]), KMap::new(|i| (0..16).fold(0, |w, u| w | trace16(mul16(1 << i, 1 << u)) << u)));
    let (d, w) = (blocks(dl), low_weights(xs));
    for k in 0..3 {
        unsafe {
            let val: Vec<Kv> =
                d.chunks(2).map(|c| dual.apply([bits_to_bytes(c[0][k]), bits_to_bytes(c[1][k])])).collect();
            encode_transposed(&w, &val, |p, h| {
                let h = back.apply(h);
                for i in 0..2 {
                    let o = &mut om[2 * p + i][k];
                    *o = x2(*o, bytes_to_bits(h[i]));
                }
            });
        }
    }
}
