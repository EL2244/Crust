//! The linear check and its closing rounds against a plain prover, which holds all weights in dense tables.
use super::*;
use crate::boolean::tail::Tail;
use crate::boolean::tests::words;
use crate::boolean::wide::*;

fn drawn(seed: u8, n: usize) -> Vec<E> {
    words(seed, n * ED).as_chunks().0.iter().map(|x| E(*x)).collect()
}
fn set_bits(x: u64) -> impl Iterator<Item = usize> {
    (0..64).filter(move |s| x >> s & 1 == 1)
}
/// The word that a term reads, and its value where that word holds bit s alone.
fn on_bit(term: &Term, s: usize) -> (usize, u64) {
    match *term {
        Term::Rot { word, mask, rot } => (word as usize, (mask & 1 << s).rotate_left(rot.into())),
        Term::Spread { word, bit, mask } => (word as usize, if s == bit.into() { mask } else { 0 }),
    }
}
/// Each position with its index c + 2 idx.
fn positions(c: &Circuit) -> Vec<((usize, usize), usize)> {
    let units = (0..c.units.len()).flat_map(|u| (0..25).map(move |l| ((u, l), 1 + 2 * (32 * u + l))));
    let rows = (0..6 * c.gen_rows.len()).map(|x| ((c.units.len() + x / 6, x % 6), 2 * (8 * (x / 6) + x % 6)));
    units.chain(rows).collect()
}
/// The weight of bit s of lane l before theta, rho and pi, at entry 64 l + s.
fn pulled(side: &Side, lag: &[E; 64]) -> Vec<E> {
    let one = |x: usize| -> E {
        let state = keccak::linear(&core::array::from_fn(|l| if l == x / 64 { 1 << (x % 64) } else { 0 }));
        (0..25).map(|i| side.wb[i] * set_bits(state[i]).map(|s| lag[s]).sum::<E>()).sum()
    };
    (0..1600).map(one).collect()
}
/// The table of wrow over (b', c, idx), with side k times by[k].
fn wrow(c: &Circuit, sd: &[Side; 2], by: [E; 2], lag: &[E; 64], l: usize) -> Vec<E> {
    let (mut w, pulled) = (vec![E::ZERO; 128 << l], sd.each_ref().map(|s| pulled(s, lag)));
    w.par_chunks_mut(64).enumerate().for_each(|(i, w)| {
        let idx = i / 2;
        if i % 2 == 0 && idx % 8 < 6 && idx / 8 < 16 << c.tl {
            let (k, j) = [(1, 0), (1, 1), (0, 0), (1, 2), (1, 3), (0, 1)][idx % 8];
            let x = by[k] * sd[k].r#gen[j] * sd[k].row(idx / 8);
            (0..64).for_each(|s| w[s] = x * lag[s])
        } else if let (1, Some(u), 0..25) = (i % 2, c.units.get(idx / 32), idx % 32) {
            let side = |k: usize, s: usize| by[k] * sd[k].eq_t[u.t0] * pulled[k][64 * (idx % 32) + s];
            (0..64).for_each(|s| w[s] = side(0, s) + side(1, s))
        }
    });
    w
}
/// The tables T at a column point and Kc over (b', c, idx), the second also at the public positions.
fn tables(c: &Circuit, p_j: &[E], p_s: &[E], l: usize) -> [Vec<E>; 2] {
    let (ej, es, mut t, mut k) =
        (eq_table(p_j), eq_table(p_s), vec![E::ZERO; 128 << l], vec![E::ZERO; 128 << l]);
    for (p, i) in positions(c) {
        let x = c.public_expr(p);
        set_bits(x.konst).for_each(|b| k[64 * i + b] = E::ONE);
        for (term, s) in x.terms.iter().flat_map(|t| (0..64).map(move |s| (t, s))) {
            let (j, to) = on_bit(term, s);
            let e = if to == 0 { E::ZERO } else { ej[j] * es[s] };
            set_bits(to).for_each(|b| t[64 * i + b] += e)
        }
    }
    [t, k]
}
fn fold(t: &[E], apart: usize, r: E) -> Vec<E> {
    let pair = |x: &[E]| (0..apart).map(|i| x[i] + r * (x[i] + x[apart + i])).collect::<Vec<_>>();
    t.par_chunks(2 * apart).flat_map_iter(pair).collect()
}
fn at(t: &[E], point: &[E]) -> E {
    point.iter().fold(t.to_vec(), |t, r| fold(&t, 1, *r))[0]
}
/// One round on the sum of products, over the variable that pairs entries at the given distance.
fn round(pairs: &mut [[Vec<E>; 2]], apart: usize, konst: &mut E, tr: &mut Prover) -> E {
    let part = |(m, z): (&[E], &[E])| {
        let h2 = (0..apart).map(|i| (m[i] + m[apart + i]) * (z[i] + z[apart + i])).sum();
        ((0..apart).map(|i| m[i] * z[i]).sum(), h2)
    };
    let sum = |[m, z]: &[Vec<E>; 2]| {
        m.par_chunks(2 * apart).zip(z.par_chunks(2 * apart)).map(part).reduce(|| (E::ZERO, E::ZERO), add)
    };
    let (h0, h2) = pairs.iter().map(sum).fold((*konst, E::ZERO), add);
    tr.write_all(&[h0, h2]);
    let r = tr.challenge();
    pairs.iter_mut().flatten().for_each(|t| *t = fold(t, apart, r));
    *konst *= E::ONE + r;
    r
}
type Closing<'a> = Option<(&'a [(usize, usize)], usize, &'a [E])>;
/// The linear check and the closing rounds of section 8, on dense tables.
fn plain(
    c: &Circuit,
    inp: &LinearInput,
    z: &[E],
    links: &[(Link, &[E])],
    log_row: usize,
    closing: Closing,
    tr: &mut Prover,
) -> (EvalClaim, Vec<E>) {
    let (lag, al, lw) = (lagrange_s(inp.rho), tr.challenges(6), tr.challenges(links.len()));
    let (sd, l) = (sides(c, inp, &al[..].try_into().unwrap()), closing::bits(c));
    let (w, back) = (wrow(c, &sd, [E::ONE; 2], &lag, l), sd.each_ref().map(|s| pulled(s, &lag)));
    let (mut m, mut konst) = (vec![E::ZERO; z.len()], E::ZERO);
    for (p, i) in positions(c) {
        let x = c.public_expr(p);
        konst += set_bits(x.konst).map(|b| w[64 * i + b]).sum();
        for (term, s) in x.terms.iter().flat_map(|t| (0..64).map(move |s| (t, s))) {
            let (j, to) = on_bit(term, s);
            m[64 * j + s] += set_bits(to).map(|b| w[64 * i + b]).sum()
        }
    }
    for (u, r) in c.units.iter().flat_map(|u| (0..u.rc.len()).map(move |r| (u, r))) {
        let t = u.t0 + r;
        konst += sd[0].eq_t[t] * sd[0].wo[0] * set_bits(u.rc[r]).map(|b| lag[b]).sum::<E>();
        for (lane, s) in (0..1600).map(|x| (x / 64, x % 64)) {
            m[64 * c.word(lane, t) + s] += sd[0].eq_t[t] * sd[0].wo[lane] * lag[s];
            if r > 0 {
                m[64 * c.word(lane, t - 1) + s] +=
                    (0..2).map(|k| sd[k].eq_t[t] * back[k][64 * lane + s]).sum()
            }
        }
    }
    for (j, e) in inp.ood.iter().flat_map(|o| eq_table(&o.p_j).into_iter().enumerate()) {
        (0..64).for_each(|s| m[64 * j + s] += al[5] * e * K(1 << s))
    }
    for ((link, x), by) in links.iter().zip(lw) {
        x.iter().enumerate().for_each(|(i, x)| m[64 * link.base + i] += by * *x)
    }
    let (public, slots, by_slot) = closing.unwrap_or_default();
    let sel: E = eq_table(&inp.rho_out).into_iter().take(slots).sum();
    let mut own = vec![E::ZERO; 128 << l];
    for (p, x) in public.iter().zip(by_slot.chunks(64)) {
        let i = positions(c).into_iter().find(|q| q.0 == *p).unwrap().1;
        own[64 * i..][..64].copy_from_slice(x)
    }
    konst = sel * konst + w.iter().zip(&own).map(|(w, x)| *w * *x).sum();
    let (mut pair, mut p_j, mut tab) = ([[m, z.to_vec()]], vec![], vec![]);
    for k in 0..=c.log_words() {
        if k == log_row {
            tab = pair[0][1].clone()
        }
        if k < c.log_words() {
            p_j.push(round(&mut pair, 64, &mut konst, tr))
        }
    }
    let p_s: Vec<E> = (0..6).map(|_| round(&mut pair, 1, &mut konst, tr)).collect();
    let value = pair[0][1][0];
    tr.write(value);
    if closing.is_some() {
        let ([t, mut k], e0) = (tables(c, &p_j, &p_s, l), eq_at(&[&p_j[..], &p_s].concat(), 0));
        let h = (0..t.len()).map(|i| value * t[i] + e0 * (sel * k[i] + own[i])).collect();
        let mut pair = [[w, h]];
        let point: Vec<E> = (0..7 + l).map(|_| round(&mut pair, 1, &mut { E::ZERO }, tr)).collect();
        for (_, i) in positions(c).into_iter().filter(|q| public.contains(&q.0)) {
            k[64 * i..][..64].fill(E::ZERO)
        }
        tr.write_all(&[at(&t, &point), at(&k, &point)]);
        tr.challenge();
    }
    (EvalClaim { out: inp.rho_out.clone(), p_s, p_j, value }, tab)
}
fn input(tl: usize, n: usize, sample: bool) -> LinearInput {
    LinearInput {
        r_t: drawn(10, tl),
        kappa: crate::boolean::zerocheck::kappa().to_vec(),
        rho: drawn(11, 1)[0],
        rho_out: drawn(12, n),
        rho_t: drawn(13, tl),
        rho_y: drawn(14, 5),
        ood: sample.then(|| Ood { p_j: drawn(15, tl + 5) }),
    }
}
/// Two units and some generic rows on drawn terms of each kind. Lanes 26, 30 and 31 are not used.
fn circuit(tl: usize, rows: usize) -> Circuit {
    let mut draw = words(20 + tl as u8, 40 * (50 + 6 * rows)).into_iter();
    let mut expr = || {
        let mut next = || draw.next().unwrap();
        let mut term = |kind: u64| {
            let lane = [3, 24, 25, 27, 28][next() as usize % 5];
            let (word, k, x) = ((lane << tl) + next() as u32 % (1 << tl), next() as u8 % 64, next());
            match kind % 5 {
                0 => Term::Spread { word, bit: k, mask: x },
                1 => Term::Rot { word, mask: 1 << (x % 64), rot: k },
                2 => Term::Rot { word, mask: x & 0xff00_ffff_0000, rot: k },
                3 => Term::Rot { word, mask: !0, rot: 0 },
                _ => Term::Rot { word, mask: x, rot: k },
            }
        };
        let terms = [0, 1, 2, 3, 4].map(&mut term);
        let (from, count, konst) = (next() as usize % 5, next() as usize % 4, next());
        let terms = terms.into_iter().cycle().skip(from).take(count).collect();
        WordExpr { terms, konst: if konst % 3 == 0 { 0 } else { konst } }
    };
    let half = 1 << (tl - 1);
    let mut unit = |t0: usize, rounds: usize| Unit {
        t0,
        rc: keccak::RC[24 - rounds..].to_vec(),
        input: core::array::from_fn(|_| expr()),
    };
    let units = vec![unit(0, half), unit(half, half.div_ceil(2))];
    let row = |_| GenRow { a1: expr(), b1: expr(), c1: expr(), a2: expr(), b2: expr(), c2: expr() };
    let gen_rows = (0..rows).map(row).collect();
    Circuit { tl, units, gen_rows, used: vec![(0, (25 << tl) + 1), (27 << tl, 30 << tl)] }
}

#[test]
fn the_fast_prover_gives_the_proof_of_the_plain_one() {
    for (case, (tl, rows, log_row)) in
        [(1, 3, 0), (2, 0, 1), (3, 21, 3), (3, 40, 8), (4, 17, 2), (4, 5, 6), (5, 9, 9)]
            .into_iter()
            .enumerate()
    {
        let (c, inp, lane) = (circuit(tl, rows), input(tl, 6, case % 3 != 1), 64 << tl);
        // The fast prover must not read the lanes that are not used.
        let stray = drawn(1, 32 * lane);
        let mut z = stray.clone();
        [26, 30, 31].into_iter().for_each(|l| z[l * lane..][..lane].fill(E::ZERO));
        // Weights that factor over steps on two lanes, others with a word of zeros, and part of a lane.
        let (steps, lanes) = (drawn(2, 1 << tl), drawn(3, 128));
        let factored: Vec<E> =
            (0..2 * lane).map(|x| steps[x % lane / 64] * lanes[x / lane * 64 + x % 64]).collect();
        let mut free = drawn(4, 2 * lane);
        free[64..128].fill(E::ZERO);
        let link = |l: usize, log_len: usize| Link {
            tau: inp.rho_out.clone(),
            base: l << tl,
            log_len,
            value: E::ONE,
        };
        let links = [
            (link(28, tl + 1), &factored[..]),
            (link(24, tl + 1), &free),
            (link(27, tl - 1), &free[..lane / 2]),
        ];
        let links = &links[..[3, 0, 2, 3, 1][case % 5]];
        let public: Vec<_> =
            [(0, 3), (1, 24), (2, 2), (3, 5), (4, 0)].into_iter().filter(|p| c.is_position(*p)).collect();
        let by_slot = drawn(5, 64 * public.len());
        for closing in [None, Some((&public[..], 41, &[][..])), Some((&public[..], 64, &by_slot[..]))] {
            let mut want = Prover::salted(1, &[0; 7]);
            let due = plain(&c, &inp, &z, links, log_row, closing, &mut want);
            for threads in [1, 3] {
                let (mut tr, plan) = (Prover::salted(1, &[0; 7]), Plan::new(&c));
                let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
                let got = pool
                    .install(|| prove_in(&c, &plan, &inp, &stray, links, log_row, closing, None, &mut tr));
                assert!(tr.proof == want.proof && got == due, "case {case} on {threads} threads");
            }
        }
    }
}
/// One entry that leaves the product is seen at each place, and a table of zeros has no factors.
#[test]
fn weights_factor_over_steps_or_not_at_all() {
    let (steps, lanes) = (drawn(2, 4), drawn(3, 128));
    let mut m: Vec<E> = (0..512).map(|x| steps[x % 256 / 64] * lanes[x / 256 * 64 + x % 64]).collect();
    m[..256].fill(E::ZERO);
    let (w, f) = rank_one(&m, 2).unwrap();
    assert!((0..512).all(|x| m[x] == to_aos(&w[x / 256])[x % 64] * f[x % 256 / 64]));
    for (x, limb) in [(70, 0), (256 + 65, 1), (511, ED - 1)] {
        let mut other = m.clone();
        other[x].0[limb] ^= 1 << 63;
        assert!(rank_one(&other, 2).is_none())
    }
    assert!(rank_one(&m[..128], 2).is_none() && rank_one(&[E::ZERO; 256], 2).is_none())
}
/// The rounds by blocks are those of the whole slot circuit, and the closing rounds are those of
/// specs/unregistered-keys.md, section 5.
#[test]
fn a_wide_slot_gives_the_proof_of_its_whole_circuit() {
    let (x, inp, slots) = (Wide::build(), input(TL, 7, true), 50);
    let mut w = Witness::new(7, TL + 5);
    w.active = slots;
    for j in x.full.used.iter().flat_map(|u| u.0..u.1) {
        let word = |i: usize| ((j << 7 | i) as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
        (0..slots).for_each(|i| w.data[j << 7 | i] = word(i).wrapping_mul(word(i) | 1))
    }
    let by_words = [0, 1, 2, 3].map(|q| {
        let (mut m, (base, len)) = (drawn(30 + q as u8, (1 << LINKS[q].1) + 64), LINKS[q]);
        let live = |j: usize| if q < 2 { j % (1 << TL) >= SIG_AT } else { q == 2 || j % 1500 == 700 };
        (0..1 << len).filter(|j| !live(base + j)).for_each(|j| m[j] = E::ZERO);
        m
    });
    let whole = by_words.each_ref().map(|m| -> Vec<E> {
        let (words, bits) = m.split_at(m.len() - 64);
        words.par_iter().flat_map_iter(|a| bits.iter().map(move |b| *a * *b)).collect()
    });
    let links = |m: &'_ [Vec<E>; 4]| -> Vec<Link> {
        let link = |q: usize| Link {
            tau: inp.rho_out.clone(),
            base: LINKS[q].0,
            log_len: LINKS[q].1,
            value: m[q][0],
        };
        (0..4).map(link).collect()
    };
    let (closing, z) = (
        Some((&[][..], slots, &[][..])),
        crate::boolean::partial::partial_eval_ranges(&w, &x.full.used, &inp.rho_out),
    );
    let (mut dense, mut tr) = (Prover::salted(1, &[0; 7]), Prover::salted(1, &[0; 7]));
    let with = |m: &'_ [Vec<E>; 4]| links(m).into_iter();
    let on: Vec<_> = with(&whole).zip(whole.iter().map(|m| &m[..])).collect();
    let due = prove_in(&x.full, &Plan::new(&x.full), &inp, &z, &on, 10, closing, None, &mut dense);
    let on: Vec<_> = with(&by_words).zip(by_words.iter().map(|m| &m[..])).collect();
    let tail = Tail::of(&w, &x.full.used);
    let got = prove_in(&x.full, &x.plans[0], &inp, &[], &on, 10, closing, Some((&x, &w, &tail)), &mut tr);
    assert!(tail.zero_tail() && got == due);
    // The plain closing rounds go on from the messages of the whole circuit.
    let mut want = Prover::salted(1, &[0; 7]);
    let (al, _) = (want.challenges(6), want.challenges(4));
    for message in dense.proof.chunks(2 * ED).take(TL + 11) {
        message.as_chunks().0.iter().for_each(|e| want.write(E(*e)));
        want.challenge();
    }
    let EvalClaim { p_j, p_s, value, .. } = &due.0;
    want.write(*value);
    let (f, lag) = (p_j[SL..TL].iter().copied().product::<E>(), lagrange_s(inp.rho));
    let e = eq_table(&inp.rho_out)[..slots].iter().copied().sum::<E>() * eq_at(&[&p_j[..], p_s].concat(), 0);
    let pi = [&inp.r_t, &inp.rho_t].map(|r| r[SL..].iter().copied().product::<E>());
    let bs = [0, 1].map(|k| {
        let r = [&inp.r_t, &inp.rho_t][k];
        eq_eval(&r[BL..], &p_j[BL..TL]) + pi[k] * f * eq1(r[BL], p_j[BL])
    });
    let weights = |c: &Circuit, by: [E; 2]| {
        let own =
            LinearInput { r_t: inp.r_t[..c.tl].to_vec(), rho_t: inp.rho_t[..c.tl].to_vec(), ..inp.clone() };
        wrow(c, &sides(c, &own, &al[..].try_into().unwrap()), by, &lag, IDX)
    };
    let [[tb, kb], [ts, ks]] = [&x.block, &x.sig].map(|c| tables(c, &own_point(p_j, c.tl), p_s, IDX));
    let times = |t: &[E], by: E| -> Vec<E> { t.par_iter().map(|x| *x * by).collect() };
    let both = ts.par_iter().zip(&ks).map(|(t, k)| *value * f * *t + e * *k).collect();
    let mut pairs = [
        [weights(&x.block, bs), times(&tb, *value)],
        [weights(&x.block, pi.map(|p| E::ONE + p)), times(&kb, e)],
        [weights(&x.sig, pi), both],
    ];
    let point: Vec<E> = (0..7 + IDX).map(|_| round(&mut pairs, 1, &mut { E::ZERO }, &mut want)).collect();
    want.write_all(&[tb, kb, ts, ks].map(|t| at(&t, &point)));
    assert!(tr.proof == want.proof)
}
