//! The prover: commitment, a front for the block, steps 5 to 9, and the openings.
use crate::channel::*;
use crate::circuit::{Circuit, Witness};
use crate::commit::*;
use crate::shape::*;
use crate::transcript::Transcript;
use crate::verify::*;
use crate::{full, layers, openings};
use prover::circuit::{Cx, Fv, Kv, NS};
use prover::field::*;
use prover::hash::*;
use prover::verify::{dot, marg, slot_coef, vals, P_STAR};
use rayon::prelude::*;
use std::sync::OnceLock;
use std::time::Instant;

/// The claim after step 4 or 2': weights on the bits of sum_blk eq(x, blk) z_blk, and what the glue needs.
pub struct Front {
    coef: Vec<F>,
    public: F,
    first: Vec<F>,
    glue_row: Vec<F>,
    x: Vec<F>,
    /// index 2^wb bit + word
    bits: Vec<F>,
    /// what the layers have multiplied the glue's terms by
    scale: F,
}
impl Front {
    pub fn new(
        ch: &mut Channel,
        sh: &Shape,
        ap: &[F],
        mu: &[F],
        index: &[F],
        first: &[F],
        glue_row: &[F],
        x: &[F],
        bits: Vec<F>,
        scale: F,
    ) -> Front {
        let [a, m, i] = [ap, mu, index].map(|v| v.iter().map(|e| ch.c.cf(*e)).collect::<Vec<Fv>>());
        let coef = vals(&slot_coef(&mut ch.c, sh.lanes, &a, &m, &i));
        Front { coef, public: ap[5 + 3 * sh.lanes], first: first.to_vec(), glue_row: glue_row.to_vec(), x: x.to_vec(), bits, scale }
    }
}
/// Faults that tests plant in the prover.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Fault {
    #[default]
    None,
    /// flips one bit of a block after its trace is filled
    Bit(usize, usize, usize),
    /// g agrees with the rows on as many points as its degree allows, and is not their combination
    FalsePin,
    /// the same for g2
    WrongSecondPolynomial,
    /// h satisfies the claim and is not the fold of f; if set, g2 is changed to pass the check at zeta
    FalseFold(bool),
    /// the nonce before the queries to this level leaves a grinding bit set
    NoGrinding(usize),
}
/// For tests: a fault, coins and challenges fixed from outside, and a record of the prover's inner values.
#[derive(Default)]
pub struct Hooks {
    pub fault: Fault,
    /// the words of the zone, G and U_0
    pub coins: Option<(Vec<u64>, Vec<F>, Vec<u64>)>,
    /// a proof whose words the transcript absorbs in place of this one's
    pub replay: Vec<u64>,
    /// (place in the proof, pad, coefficient), and the place of s'
    pub pads: Vec<(usize, usize, F)>,
    pub slices: usize,
    /// the weights of the mask's words and of the rows, A' at p* or the star column, <f_W, A'>, lambda_3 and f_1
    pub mask: Vec<F>,
    pub rows: Vec<F>,
    pub star: F,
    pub inner: F,
    pub l3: F,
    pub f1: Vec<F>,
    /// the openings of level 0 and their place in the proof
    pub points: Vec<u64>,
    pub columns: Vec<Vec<u64>>,
    pub opening: (usize, usize),
}
pub struct Laps(Option<Instant>);
impl Laps {
    pub fn lap(&mut self, name: &str) {
        if let Some(t) = &mut self.0 {
            eprint!("{name} {:.1} | ", t.elapsed().as_secs_f64() * 1e3);
            *t = Instant::now();
        }
    }
}

/// Refuses an invalid witness, mixes system randomness into the seed of a hiding proof, and verifies it before release.
pub fn prove(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool) -> Option<Vec<u64>> {
    let mut os = [0u8; 32];
    if ci.sh.zk {
        std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").ok()?, &mut os).ok()?;
    }
    let os = std::array::from_fn(|i| u64::from_le_bytes(os[8 * i..8 * i + 8].try_into().unwrap()));
    let (seed, x) = (h3(tweak(T_PRG, 3, 0, ci.sh.sid()), seed, &os, &ci.vk), wit.x);
    let p = attempt(ci, key, wit.ok.then_some(wit)?, &seed, log, &mut Hooks::default())?;
    (!ci.sh.zk || verify_under(ci, key, &x, &p).0).then_some(p)
}
/// Frobenius powers of the basis of F over F2
fn frobenius() -> &'static Vec<[F; 64]> {
    static T: OnceLock<Vec<[F; 64]>> = OnceLock::new();
    let basis = |i: usize| F(std::array::from_fn(|w| if w == i / 64 { 1 << (i % 64) } else { 0 }));
    T.get_or_init(|| (0..192).map(|i| std::array::from_fn(|j| basis(i).frob(j))).collect())
}
fn spans(v: impl Iterator<Item = F>) -> bool {
    rank_f2(&v.collect::<Vec<_>>()) == 192
}

/// One attempt, with no check before release.
pub fn attempt(ci: &Circuit, key: &Dg, mut wit: Witness, seed: &Dg, log: bool, hooks: &mut Hooks) -> Option<Vec<u64>> {
    let sh = &ci.sh;
    let (wb, k0, lo, xb, zk, st, zb, m0, d0) = (sh.wb(), sh.k0(), sh.lo(), sh.xb(), sh.zk, sh.stride(), sh.zb(), sh.m(0), sh.dim(0));
    let (layered, laps) = (sh.opt.layered, &mut Laps(log.then(Instant::now)));
    // bind the coins to key, statement and witness, so that a repeated seed cannot reuse masks on different data
    let mut seed = h(tweak(T_PRG, 2, 2, wit.used as u64), &h3(tweak(T_PRG, 2, 0, 0), seed, key, &ci.vk), &wit.x);
    for (i, c) in wit.w.chunks(st).take(wit.used * zk as usize).flat_map(|b| b[sh.first_glue() & !7..].chunks(8)).enumerate() {
        seed = h(tweak(T_PRG, 2, 1, i as u64), &seed, c.try_into().unwrap());
    }
    let (columns, operands) = if layered { (vec![], Some(layers::trace(sh, &mut wit))) } else { (full::trace(sh, &mut wit), None) };
    if let Fault::Bit(blk, word, bit) = hooks.fault {
        wit.w[blk * st + word] ^= 1 << bit;
    }
    let long = if sh.has_u0() { sh.len_g() } else { d0 };
    let (mut g, mut u0): (Vec<F>, Vec<u64>) = Default::default();
    if zk {
        let elements = |v: Vec<u64>| v.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
        let zone;
        (zone, g, u0) = hooks
            .coins
            .clone()
            .unwrap_or_else(|| (prg(&seed, 0, zb * st), elements(prg(&seed, 1, 3 * d0)), prg(&seed, 4, long * sh.has_u0() as usize)));
        for (o, r) in wit.w.chunks_mut(st).zip(zone.chunks(st)) {
            o[..sh.words].copy_from_slice(&r[..sh.words]);
        }
    }
    // step 0
    assert!(wit.x[6] < 16, "public word 6 is the recursion level");
    let (f0, rows) = (Format::of(sh, 0, wit.x[6]), sh.rows());
    let at = |row: usize, p: usize| sh.place(row, p).0 * st + sh.place(row, p).1;
    let offsets: Vec<usize> = rows.iter().map(|r| at(*r, 0)).collect();
    let mut msg = vec![0u64; (f0.w << m0) + 8];
    msg[..f0.w * d0].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| {
        o.iter_mut().zip(&offsets).for_each(|(o, r)| *o = wit.w[at(0, p) + r]);
        if zk {
            o[rows.len()..rows.len() + 3].copy_from_slice(&g[p].0);
        }
    });
    for (p, u) in u0.iter().enumerate() {
        msg[p * f0.w + f0.w - 1] = *u;
    }
    let mut hide = Hiding { key: prg(&seed, 2, sh.key_words()), seed };
    hide.key.resize(f0.w.max(SEAL_KEY) + SALT, 0);
    laps.lap("trace");
    let first = commit(&msg, f0, m0, long, &hide);
    laps.lap("commit");
    let c = Cx::native();
    let tr = Transcript::new(c.cd(key), T_TR, f0.sid, &Kv::default(), sh.opt.whole_output);
    let mut ch = Channel { c, tr, proof: vec![], pads: vec![], weights: vec![], next_pad: pads_in_g(sh), hooks: std::mem::take(hooks) };
    ch.tr.fresh(&mut ch.c, &wit.x);
    ch.words(&[&first.root[..], &hide.key[..sh.key_words()]].concat());
    let pin = sh.pinned(0).map(|_| openings::pin(&mut ch, sh, &msg, f0.w));
    if let Some(p) = &pin {
        ch.words(&p.g);
    }
    let cell = |p: usize, i: usize| (sh.first_cell() + 3 * (p / 64) + i, p % 64);
    let zone = 1 << sh.zone_positions();
    if zk && layered {
        ch.pads = (0..sh.cell_pads()).map(|p| F(std::array::from_fn(|i| wit.w[cell(p, i).0 * st + p % 64]))).collect();
        ch.next_pad = counter(0);
    } else if zk {
        ch.pads = g[..zone].to_vec();
    }
    ch.weights = vec![F::ZERO; ch.pads.len()];
    let front = if let Some(o) = operands { layers::front(&mut ch, sh, &wit, o)? } else { full::front(&mut ch, sh, &wit, columns)? };
    laps.lap("front");

    // step 5. by_row[b] sums the blocks whose number has the low bits b, which belong to the row.
    let (width, nrow) = (1 << wb, 1 << k0);
    let mut over_blocks = eq_table(&front.x[xb..], F::ONE);
    over_blocks[..zb >> xb].fill(F::ZERO);
    let by_row: Vec<Vec<F>> =
        (0..1 << xb).map(|b| bit_sum(&wit.w, st, width, b, 1 << xb, &over_blocks, wit.used.div_ceil(1 << xb))).collect();
    let low = eq_table(&front.x[..xb], F::ONE);
    let merge = |t: &[Vec<F>]| -> Vec<F> {
        (0..64 * width).map(|i| t.iter().zip(&low).fold(F::ZERO, |s, (t, e)| s + if xb == 0 { t[i] } else { *e * t[i] })).collect()
    };
    let (mut weights, mut bits, mut words) = (front.bits, merge(&by_row), vec![]);
    for _ in 0..if sh.opt.no_bit_rounds { wb } else { 14 } {
        let r = ch.padded_round(sc_msg(&weights, &bits));
        (weights, bits) = (fold1(&weights, r), fold1(&bits, r));
        words.push(r);
    }
    // slices[i nrow + row]: bit i of the row, summed over the positions
    let per_row = |t: &[Vec<F>]| -> Vec<F> {
        let t: Vec<Vec<F>> = t.iter().map(|t| words[..lo].iter().fold(t.clone(), |v, r| fold1(&v, *r))).collect();
        (0..64 * nrow).map(|i| if xb == 0 { t[0][i] } else { t[i % nrow >> wb][(i / nrow) << wb | i & (width - 1)] }).collect()
    };
    let mut slices = per_row(&by_row);
    let point: Vec<F> = words[..wb].iter().chain(&front.x).copied().collect();
    let row_weight = eq_table(&point[lo..lo + k0], F::ONE);
    let collect = |s: &[F]| -> Vec<F> { s.chunks(nrow).map(|c| dot(c, &row_weight)).collect() };
    let mut star = F::ZERO;
    if zk {
        // step 6
        let (bits, first) = sh.mask();
        let (em, mut wt) = (eq_table(&front.x[xb..bits], F::ONE), vec![F::ZERO; 64]);
        wt[first >> xb..(first >> xb) + em.len()].copy_from_slice(&em);
        let mask = per_row(&(0..1 << xb).map(|b| bit_sum(&wit.w, st, width, b, 1 << xb, &wt, 64)).collect::<Vec<_>>());
        let (e, k) = if sh.opt.no_bit_rounds { (weights.clone(), F::ONE) } else { (eq_table(&words[8..], F::ONE), weights[0]) };
        let hidden = if layered { F::ZERO } else { F::k(wit.w[at(star_row(sh), P_STAR)]) };
        let l2 = ch.padded(&[dot(&collect(&mask), &e) + hidden], false, |l| vec![k * l]);
        star = k * l2;
        slices.iter_mut().zip(&mask).for_each(|(a, b)| *a += l2 * *b);
        em.iter().enumerate().for_each(|(i, e)| over_blocks[(first >> xb) + i] = l2 * *e);
        let (ej, eb) = (eq_table(&words[..wb], F::ONE), eq_table(&front.x[..bits], F::ONE));
        ch.hooks.mask = eb.iter().flat_map(|e| ej[..sh.words].iter().map(move |j| l2 * *e * *j)).collect();
        (!star.is_zero() && spans(ch.hooks.mask.iter().copied())).then_some(())?;
    }
    // step 7
    ch.hooks.slices = ch.proof.len();
    let sigma = [ch.send(&collect(&slices)), Fv::pack(&ch.tr.more(&mut ch.c, false)).v];
    laps.lap("words");

    // step 8. The weights of glue, public words, p* and cells, from the first word that can have one.
    let base = if layered { 0 } else { sh.first_glue() >> lo << lo & !((2 << lo) - 1) };
    let cw = sh.words - base;
    let mut glue = vec![F::ZERO; cw * sh.cap()];
    let scale = words.iter().fold(front.scale, |s, x| s * *x);
    let eg = eq_table(&front.glue_row, F::ONE);
    let (high, copies) = marg(&eg, ci.kb);
    let mut shared = vec![F::ZERO; if ci.kb > 0 { cw * sh.cap() >> ci.kb } else { 0 }];
    for s in 0..NS {
        ci.left(s, front.coef[s] * scale, &eg, &high, |v, local, u| {
            let (b, j) = (v as usize >> 8, (v as usize & 255) - base);
            if local {
                shared[(b >> ci.kb) * cw + j] += u
            } else {
                glue[b * cw + j] += u
            }
        });
    }
    for (o, a) in glue.chunks_mut(cw << ci.kb).zip(shared.chunks(cw)) {
        for (o, e) in o.chunks_mut(cw).zip(&copies) {
            o.iter_mut().zip(a).filter(|x| !x.1.is_zero()).for_each(|(x, y)| *x += *y * *e);
        }
    }
    for (i, e) in eq_table(&front.first, scale * front.public).iter().enumerate() {
        glue[zb * cw + (sh.one() & (width - 1)) + i - base] += *e;
    }
    if zk && layered {
        for (p, w) in ch.weights.iter().enumerate() {
            (0..3).for_each(|i| glue[cell(p, i).0 * cw + p % 64] += *w * [F::ONE, F::Y, F::Y2][i]);
        }
        (ch.pads, ch.weights, ch.next_pad) = (g[..zone].to_vec(), vec![F::ZERO; zone], pads_in_g(sh));
    } else if zk {
        let (b, j) = sh.place(star_row(sh), P_STAR);
        glue[b * cw + j - base] += star;
    }
    // per position, the rows from..to as (weight, witness)
    let (mut from, mut to) = (base >> lo, rows.last().unwrap() + 1);
    let entry = |i: usize| {
        let (b, j) = sh.place(from + i % (to - from), i / (to - from));
        if j < sh.words {
            [glue[b * cw + j - base], F::k(wit.w[b * st + j])]
        } else {
            [F::ZERO; 2]
        }
    };
    let mut table: Vec<[F; 2]> = (0..d0 * (to - from)).into_par_iter().with_min_len(4096).map(entry).collect();
    drop(glue);
    // the ring switch: for each j, (sigma_j row weight)^(2^j) against the row's sum under the positions' weights^(2^j)
    let mut ring_a = vec![F::ZERO; 64 * nrow];
    let mut ring_w = vec![F::ZERO; 64 * nrow];
    for q in 0..nrow {
        let mut a = sigma.map(|s| s * row_weight[q]);
        for j in 0..64 {
            ring_a[j * nrow + q] = a[j / 32];
            a = if j < 32 { a.map(|x| x.sq()) } else { [a[0], a[1].sq()] };
        }
    }
    for &q in &rows {
        for j in 0..64 {
            let mut s = Wide::zero();
            (0..64).for_each(|i| s.acc(slices[i * nrow + q].widek(moore()[j][i])));
            ring_w[j * nrow + q] = s.red().frob(j);
        }
    }
    let mut over_rows = vec![];
    for b in 0..k0 {
        let add = |mut s: Vec<Wide>, c: &[[F; 2]]| {
            for p in c.chunks(2) {
                let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
                s[0].acc(p[0][0].wide(&p[0][1]));
                s[1].acc((p[0][0] + q[0]).wide(&(p[0][1] + q[1])));
            }
            s
        };
        let s = table.par_chunks(to - from).with_min_len(512).fold(|| vec![Wide::zero(); 2], add).reduce_with(wide_sum).unwrap();
        let h = sc_msg(&ring_a, &ring_w);
        let r = ch.padded_round([h[0] + s[0].red(), h[1] + s[1].red()]);
        over_rows.push(r);
        (ring_a, ring_w) = (fold1(&ring_a, r), fold1(&ring_w, r));
        // when the first row left is odd, its neighbour joins, folded from the witness
        let (old, odd, e) = (to - from, from / 2 % 2, eq_table(&over_rows, F::ONE));
        (from, to) = (from / 2 - odd, to.div_ceil(2));
        let mut next: Vec<[F; 2]> = zeroed(d0 * (to - from));
        next.par_chunks_mut(to - from).zip(table.par_chunks(old)).with_min_len(512).enumerate().for_each(|(p, (o, c))| {
            if odd == 1 {
                let mut s = Wide::zero();
                e.iter().zip(&msg[p * f0.w + (from << (b + 1))..]).for_each(|(x, k)| s.acc(x.widek(*k)));
                o[0] = [F::ZERO, s.red()];
            }
            for (o, p) in o[odd..].iter_mut().zip(c.chunks(2)) {
                let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
                *o = [p[0][0] + r * (p[0][0] + q[0]), p[0][1] + r * (p[0][1] + q[1])];
            }
        });
        table = next;
    }
    let mut f: Vec<F> = table.iter().map(|x| x[1]).collect();
    f.resize(1 << m0, F::ZERO);
    let map = LinMap::new(&frobenius().iter().map(|e| dot(e, &ring_a)).collect::<Vec<_>>());
    let el = eq_table(&words[..lo], F::ONE);
    let weight = |p: usize| {
        let u = el[p & ((1 << lo) - 1)] * over_blocks[p >> lo];
        table.get(p).map_or(F::ZERO, |x| x[0]) + map.word(0, u.0[0]) + map.word(1, u.0[1]) + map.word(2, u.0[2])
    };
    let mut a: Vec<F> = (0..1usize << m0).into_par_iter().with_min_len(256).map(weight).collect();
    if zk {
        // step 9, and the rest of the abort rule
        let comb = eq_table(&over_rows, F::ONE);
        let (column, hiding_rows): (usize, Vec<usize>) = if layered {
            (sh.star_column(), rows.iter().copied().filter(|r| (64..72).contains(&sh.place(*r, 0).1)).collect())
        } else {
            (P_STAR, (0..16).collect())
        };
        let l3 = ch.send(&[dot(&f, &ch.weights), dot(&g, &a)]);
        let good = spans(hiding_rows.iter().flat_map(|r| (0..64).map(|i| comb[*r].mulk(1 << i)).collect::<Vec<_>>()));
        (!l3.is_zero() && !a[column].is_zero() && good).then_some(())?;
        (ch.hooks.star, ch.hooks.inner, ch.hooks.l3, ch.hooks.rows) = (a[column], dot(&f, &a), l3, comb);
        f.iter_mut().zip(&g).for_each(|(f, g)| *f += l3 * *g);
        if ch.hooks.coins.is_some() {
            ch.hooks.f1 = f.clone();
        }
        a.iter_mut().for_each(|a| *a = *a * l3);
        a.iter_mut().zip(&ch.weights).for_each(|(a, b)| *a += *b);
    }
    drop((table, wit.w));
    laps.lap("rows");
    openings::run(&mut ch, sh, wit.x[6], f, a, first, msg, long, hide, pin, laps)?;
    *hooks = ch.hooks;
    if log {
        eprintln!();
    }
    Some(ch.proof)
}
