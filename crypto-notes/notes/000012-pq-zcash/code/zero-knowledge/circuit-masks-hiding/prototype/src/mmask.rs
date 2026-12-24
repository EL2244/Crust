//! Layout W for Protocol M: masks, the key-generation check, Test W, the retry loop and the coupling test.
use crate::circuit::*;
use crate::expr::*;
use crate::field::*;
use crate::hash::*;
use crate::multi::*;
use crate::ntt::*;
use crate::umask::compare;
use crate::whir::*;
use std::collections::BTreeMap;
use std::ops::Range;

pub const FREE: Range<usize> = 8..16; // the positions Lambda in a block
pub const TALL: usize = 1; // tables: data, tall masks, short masks, the null table
pub const SHORT: usize = 2;
pub const NULL: usize = 3;
const BLOCK: usize = 1 << K;
fn free(x: usize) -> bool {
    FREE.contains(&(x % BLOCK))
}
/// The rows that a circuit may use: all but the free ones and the last block.
pub fn usable(logn: usize) -> Vec<usize> {
    (0..(1 << logn) - BLOCK).filter(|&x| !free(x)).collect()
}

pub fn mask(c: &Circuit) -> Air {
    let mut data = Air::plain(c).tables.remove(0);
    let gate = data.pubs.len();
    data.pubs.push((0..1 << c.logn).map(|x| F::new(!free(x) as u32)).collect());
    for e in &mut data.constraints {
        *e = public(gate) * *e
    }
    for (i, t) in data.terms.iter_mut().enumerate() {
        t.tuple.extend((0..D).map(|j| main(c.width + D * i + j)))
    }
    data.width += D * data.terms.len();
    let d = data.degree();
    let power = |s: usize, e: usize, col: usize| pow(selector(s), e as u64) * main(col);
    let table = |logh, width, next, constraints, bits: Range<usize>| Table {
        logh,
        width,
        next,
        constraints,
        terms: vec![],
        pubs: vec![],
        sels: vec![(bits.clone(), false), (bits, true)],
    };
    let tall = table(
        c.logn,
        d + 1,
        vec![d],
        (1..d).map(|e| power(0, e, e - 1)).chain([power(1, 1, d - 1)]).collect(),
        0..c.logn - K,
    );
    let short = table(
        K + 4,
        2 * d - 2,
        vec![],
        (1..d).map(|e| power(0, e, e - 1)).chain((1..d).map(|e| power(1, e, d + e - 2))).collect(),
        3..K + 4,
    );
    let a = (QUERIES[0] + SAMPLES * D + 1).next_power_of_two().trailing_zeros() as usize;
    let null = Table {
        logh: K + 3 + a,
        width: 1,
        next: vec![],
        constraints: vec![],
        terms: vec![],
        pubs: vec![],
        sels: vec![],
    };
    Air { tables: vec![data, tall, short, null], keyed: true }
}
/// For each term and row, the address of its wire, or None for an endpoint of count 0, with the count.
fn wires(t: &Table) -> Vec<Vec<(Option<F>, F)>> {
    t.terms
        .iter()
        .map(|term| {
            let p = Program::new(&[term.count, term.tuple[0]]);
            (0..1 << t.logh)
                .step_by(16)
                .flat_map(|r| {
                    let v =
                        p.eval(&Row { main: &[], next: &[], public: &lanes(&t.pubs, r, false), sel: &[], inst: &[] });
                    (0..16).map(move |k| ((v[0].0[k] != F::ZERO).then_some(v[1].0[k]), v[0].0[k]))
                })
                .collect()
        })
        .collect()
}

/// The key-generation check: (C0) and (C3). Identities in the cells are tested row by row, on five random fillings.
pub fn check(c: &Circuit, air: &Air) -> Check<()> {
    ensure(air.tables.len() == 4 && air.keyed, "tables, keyed tree")?;
    let (data, tall, short, null, d, n) =
        (&air.tables[0], &air.tables[TALL], &air.tables[SHORT], &air.tables[NULL], air.degree(), air.rounds());
    ensure(
        n >= K + 5
            && tall.logh == n
            && data.logh >= K + 4
            && short.logh == K + 4
            && null.logh >= K + 3
            && 1 << (null.logh - K - 3) > QUERIES[0] + SAMPLES * D,
        "heights",
    )?;
    // The masks: constraint i of each table is a power of a selector times column i, with the exponents of Lemma 8.
    let form = |t: &Table, want: Vec<(usize, usize)>| {
        t.constraints.len() == want.len() && t.terms.is_empty() && t.constraints.iter().zip(want).enumerate().all(|(i, (&e, (s, power)))|
        matches!(e.node(), Node::Mul(x, y) if y.node() == Node::Main(i) && leaves(&[x]).iter().all(|&l| l == Node::Sel(s))
            && Program::new(&[x]).eval(&Row { main: &[], next: &[], public: &[], sel: &[F::new(3); 2], inst: &[] })[0] == pow(F::new(3), power as u64) && degree(x, &|_| 1) == power))
    };
    ensure(
        form(tall, (1..d).map(|e| (0, e)).chain([(1, 1)]).collect())
            && tall.sels == [(0..n - K, false), (0..n - K, true)]
            && tall.width == d + 1
            && tall.next == [d],
        "tall masks",
    )?;
    ensure(
        form(short, (1..d).map(|e| (0, e)).chain((1..d).map(|e| (1, e))).collect())
            && short.sels == [(3..K + 4, false), (3..K + 4, true)]
            && short.width == 2 * d - 2
            && short.next.is_empty(),
        "short masks",
    )?;
    ensure(null.null() && null.terms.is_empty() && null.width == 1 && null.next.is_empty(), "null table")?;
    // (M1)
    let w = c.terms[0].tuple.len();
    for (i, t) in data.terms.iter().enumerate() {
        ensure(
            t.tuple.len() == w + D && (0..D).all(|j| t.tuple[w + j].node() == Node::Main(c.width + D * i + j)),
            "(M1) tags at fixed places",
        )?;
        ensure(
            leaves(&[t.count, t.tuple[0]]).iter().all(|l| matches!(l, Node::Pub(_))),
            "(M1) counts and addresses are public",
        )?;
        ensure(
            t.tuple[1..w]
                .iter()
                .all(|&e| degree(e, &|l| if matches!(l, Node::Main(k) if k < c.width) { 1 } else { 2 }) <= 1),
            "(M1) payloads are affine in the row",
        )?
    }
    ensure(
        data.width == c.width + D * data.terms.len()
            && (c.width..data.width).all(|k| !reads(&data.constraints, k) && !data.next.contains(&k)),
        "(M1) a tag is read",
    )?;
    ensure(
        leaves(&data.constraints).iter().all(|l| !matches!(l, Node::Next(k) if !data.next.contains(k))),
        "next views are declared",
    )?;
    ensure(
        data.next.is_empty() || c.rows.iter().all(|&r| r < (1 << data.logh) - BLOCK),
        "the last block is idle, for the next views",
    )?;
    let (mut total, mut writers) = (BTreeMap::new(), BTreeMap::new());
    for &(a, m) in wires(data).iter().flatten() {
        if let Some(a) = a {
            let e = total.entry(a).or_insert(F::ZERO);
            *e = *e + m;
            if m.value() > P / 2 {
                *writers.entry(a).or_insert(0) += 1
            } else {
                ensure(m == F::ONE, "(M1) a read has count 1")?
            }
        }
    }
    ensure(
        total.values().all(|&x| x == F::ZERO) && writers.values().all(|&x| x == 1),
        "(M1) wires balance, with one writer each",
    )?;
    // (M2) and (C0)
    ensure(
        data.constraints.len() == c.constraints.len()
            && data.terms.len() == c.terms.len()
            && data.sels == [(0..n, false)],
        "(C0) shape",
    )?;
    let masked = Program::new(
        &data
            .constraints
            .iter()
            .copied()
            .chain(data.terms.iter().flat_map(|t| t.all()[..1 + w].to_vec()))
            .collect::<Vec<_>>(),
    );
    let original =
        Program::new(&c.constraints.iter().copied().chain(c.terms.iter().flat_map(|t| t.all())).collect::<Vec<_>>());
    let (sel, nc, mut rng) = ([data.selector(0)], c.constraints.len(), Rng::test(3));
    for _ in 0..5 {
        let inst = rng.elements(18);
        for r in (0..1 << n).step_by(16) {
            let (m, x, x2) = (rng.lanes(data.width), rng.lanes(data.width), rng.lanes(data.width));
            let run = |p: &Program, x: &[V], pubs: &[Vec<F>]| {
                p.eval(&Row {
                    main: &m,
                    next: x,
                    public: &lanes(pubs, r, false),
                    sel: &lanes(&sel, r, false),
                    inst: &inst,
                })
            };
            let (v, o, other) =
                (run(&masked, &x, &data.pubs), run(&original, &x, &c.pubs), run(&masked, &x2, &data.pubs));
            for k in 0..16 {
                if free(r + k) {
                    ensure((0..nc).all(|i| v[i].0[k] == F::ZERO), "(M2) a constraint is not gated")?;
                    ensure((nc..v.len()).step_by(1 + w).all(|i| v[i].0[k] == F::ZERO), "(C0) a count on a free row")?
                } else {
                    ensure((0..v.len()).all(|i| v[i].0[k] == o[i].0[k]), "(C0) real rows differ from the original")?;
                    if free(r + k + 1) {
                        ensure((0..nc).all(|i| v[i].0[k] == other[i].0[k]), "(C0) a real row reads a free row")?
                    }
                }
            }
        }
    }
    Ok(())
}
/// The cells of a mask column that must be zero.
fn zero(air: &Air, t: usize, c: usize, x: usize) -> bool {
    let (d, h) = (air.tables[TALL].width - 1, 1usize << air.tables[t].logh);
    match t {
        TALL => {
            if c < d - 1 {
                x < BLOCK
            } else {
                x >= h - BLOCK
            }
        }
        SHORT => x % (2 * BLOCK) == if c < d - 1 { 0 } else { 2 * BLOCK - 1 },
        _ => false,
    }
}
pub fn fill(air: &Air, trace: &[Vec<F>], rng: &mut Rng) -> Vec<Vec<Vec<F>>> {
    let data = &air.tables[0];
    let last = (1 << data.logh) - BLOCK;
    let mut t = trace.to_vec();
    for (c, col) in t.iter_mut().enumerate() {
        let end = if data.next.contains(&c) {
            assert!(col[last..].iter().all(|&x| x == F::ZERO));
            last
        } else {
            col.len()
        };
        for x in (0..end).filter(|&x| free(x)) {
            col[x] = rng.element()
        }
    }
    let mut tags = BTreeMap::new();
    for w in wires(data) {
        let tau: Vec<E> = w
            .iter()
            .map(|x| match x.0 {
                Some(a) => *tags.entry(a).or_insert_with(|| rng.challenge()),
                None => rng.challenge(),
            })
            .collect();
        t.extend(coords(&tau))
    }
    let mut out = vec![t];
    for (i, m) in air.tables.iter().enumerate().skip(1) {
        out.push(
            (0..m.width)
                .map(|c| (0..1 << m.logh).map(|x| if zero(air, i, c, x) { F::ZERO } else { rng.element() }).collect())
                .collect(),
        )
    }
    out
}
fn lifted(rows: Vec<Vec<F>>) -> Vec<Vec<E>> {
    rows.into_iter().map(|r| r.into_iter().map(E::lift).collect()).collect()
}
/// The rows over F that weigh the blocks of O_1: the queries, then the column's point and the samples.
fn null_rows(air: &Air, run: &Run) -> Vec<Vec<F>> {
    let (m, h, o) = (air.offsets().1, air.tables[NULL].logh, &run.opening);
    let mut rows: Vec<Vec<F>> = o.queries.iter().map(|&x| powers(x, 1 << (h - K))).collect();
    rows.extend(coords(&eq_table(&run.r[run.r.len() - h..run.r.len() - K])));
    for &xi in &o.samples {
        rows.extend(coords(&eq_table(&sample_point(xi, m)[m - h..m - K])))
    }
    rows
}
pub fn test_w(air: &Air, run: &Run) -> Check<()> {
    let (b, o, n, d, m) = (&run.batch, &run.opening, air.rounds(), air.tables[TALL].width - 1, air.offsets().1);
    let (r, tau) = (&run.r[run.r.len() - n..], &b.zeta);
    let inner = |x: &E| *x != E::ZERO && *x != E::ONE;
    let hat = |i: usize| r[n - K - i];
    let (r1, r2, t2) = (r[n - K - 1], r[n - K], tau[n - K]);
    ensure(
        b.beta[1].generates()
            && [b.alpha, b.alpha2, o.gamma].iter().all(|&x| x != E::ZERO)
            && r.iter().chain(tau).all(inner)
            && (1..=d as u64 - 2).all(|j| t2 * (E::ONE - r2) * pow(E::ONE - r1, j) != r2 * (E::ONE - t2) * pow(r1, j))
            && (E::ONE - hat(2)) * hat(1) * hat(1) != hat(2) * (E::ONE - hat(1)) * (E::ONE - hat(1))
            && o.samples.iter().all(|&xi| sample_point(xi, m)[..m - air.tables[NULL].logh].iter().all(inner)),
        "Test W (0)",
    )?;
    ensure((1..4).all(|i| rank(coords(&eq_table(&[hat(i + 2), hat(i + 1), hat(i)]))) == D), "Test W (1)")?;
    let (fold, low) = (coords(&eq_table(&o.rho)), eq_table(&r[n - K..]));
    let on_free = fold.iter().map(|v| v[FREE].to_vec()).collect();
    ensure(
        rank([lifted(on_free), vec![low[FREE].to_vec(), low[FREE.start - 1..FREE.end - 1].to_vec()]].concat()) == D + 2,
        "Test W (2)",
    )?;
    ensure(rank([fold.clone(), coords(&eq_table(&tau[n - K..])), coords(&low)].concat()) == 3 * D, "Test W (3)")?;
    for bit in [E::ZERO, E::ONE] {
        let padded = (0..=K).map(|i| eq_table(&[&r[n - K..n - K + i], &vec![bit; K - i]].concat())).collect();
        ensure(rank([lifted(fold.clone()), padded].concat()) == D + K + 1, "Test W (4)")?
    }
    let rows = null_rows(air, run);
    ensure(rows.len() == rank(rows), "Test W (5)")
}
/// Up to four attempts on seeds from three strings. Each result is tested and checked before it is returned.
pub fn prove_hiding(key: &Key, trace: &[Vec<F>], inst: &[F], strings: &[[u8; 32]; 3]) -> Option<(Prover, usize)> {
    let start = [&key.name, inst].concat();
    let mut input = blake3::Hasher::new();
    input.update(&bytes(&start));
    for c in trace {
        input.update(&bytes(c));
    }
    let seeds = Seeds::new(strings, input.finalize().as_bytes());
    (0..4).find_map(|i| {
        let (mut rng, mut ch) = (seeds.attempt(i), Prover::new(&start, None));
        let cells = fill(&key.air, trace, &mut rng);
        test_w(&key.air, &prove(key, &cells, inst, Some(&mut rng), &mut ch).ok()?).ok()?;
        verify(key, inst, &mut Verifier::new(&start, &ch.proof, None)).ok()?;
        Some((ch, rng.count))
    })
}

/// Solutions of the system for the unit vectors on its last k rows, with 0 on the others.
fn unit_solutions(mut m: Vec<Vec<F>>, k: usize) -> Option<Vec<Vec<F>>> {
    let n = m.len();
    for (i, r) in m.iter_mut().enumerate() {
        r.extend((n - k..n).map(|j| F::new((i == j) as u32)))
    }
    solve(m, k).1
}
/// Proves with the first trace, then solves, in the order of the proof of Lemma 9, for tags, free cells and masks that
/// give the second trace the same view at the same challenges. The masks in unused keep the values of the first run.
pub fn couple(
    key: &Key,
    t0: &[Vec<F>],
    t1: &[Vec<F>],
    inst: &[F],
    positions: Range<usize>,
    unused: &[(usize, usize)],
) -> Check<String> {
    let air = &key.air;
    let (data, n, (off, m)) = (&air.tables[0], air.rounds(), air.offsets());
    let start = [&key.name, inst].concat();
    let c0 = fill(air, t0, &mut Rng::test(10));
    let mut ch0 = Prover::new(&start, None);
    let r0 = prove(key, &c0, inst, Some(&mut Rng::test(11)), &mut ch0)?;
    test_w(air, &r0)?;
    let run = |c: &[Vec<Vec<F>>]| {
        let mut ch = Prover::new(&start, Some(ch0.drawn.clone()));
        prove(key, c, inst, Some(&mut Rng::test(11)), &mut ch).map(|r| (r, ch))
    };
    let mut c1 = c0.clone();
    for (c, col) in t1.iter().enumerate() {
        for x in (0..1 << n).filter(|&x| !free(x)) {
            c1[0][c][x] = col[x]
        }
    }
    // (ii) Free cells put every block of the difference in K, and then clear the column's value and next value.
    let (rho, at) = (eq_table(&r0.opening.rho), eq_table(&r0.r[r0.r.len() - n..]));
    let np = positions.len();
    let into_k = unit_solutions(coords(&rho[positions.clone()]), D).ok_or("step (ii) has no solution")?;
    let project = |block: &mut [F], v: E| {
        for (i, j) in positions.clone().enumerate() {
            block[j] = (0..D).fold(block[j], |s, a| s - v.0[a] * into_k[a][i])
        }
    };
    let cells8: Vec<usize> = (0..8).flat_map(|b| positions.clone().map(move |j| b * BLOCK + j)).collect();
    let mut rows: Vec<Vec<F>> = (0..8)
        .flat_map(|b| {
            coords(
                &(0..8 * np)
                    .map(|i| if i / np == b { rho[positions.start + i % np] } else { E::ZERO })
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    for shift in 0..2 {
        rows.extend(coords(&cells8.iter().map(|&x| at[x - shift]).collect::<Vec<_>>()))
    }
    let clear = unit_solutions(rows, 2 * D).ok_or("step (ii) has no solution")?;
    for c in 0..t1.len() {
        let diff = |c1: &[F]| c1.iter().zip(&c0[0][c]).map(|(&a, &b)| a - b).collect::<Vec<F>>();
        let folded = weigh(&diff(&c1[0][c]).chunks(BLOCK).map(|b| b.to_vec()).collect::<Vec<_>>(), &rho);
        for (block, v) in c1[0][c].chunks_mut(BLOCK).zip(folded) {
            project(block, v)
        }
        let v = diff(&c1[0][c]);
        let v = flat(&weigh(&[v.clone(), next_view(&v)], &at));
        for (i, &x) in cells8.iter().enumerate() {
            c1[0][c][x] = (0..2 * D).fold(c1[0][c][x], |s, a| s - v[a] * clear[a][i])
        }
    }
    // The tags keep every fingerprint.
    let (beta, w) = (&r0.batch.beta, r0.batch.beta.len() - D);
    let basis = unit_solutions(coords(&beta[w..]), D).unwrap();
    for (i, t) in data.terms.iter().enumerate() {
        let p = Program::new(&t.tuple[1..]);
        for r in (0..1 << n).step_by(16) {
            let print = |c: &[Vec<F>]| {
                p.eval(&Row { main: &lanes(c, r, false), next: &[], public: &[], sel: &[], inst })
                    .iter()
                    .zip(&beta[1..])
                    .fold(EV::zero(), |s, (&x, b)| s + b.wide().times(x))
            };
            let gap = print(&c0[0]) - print(&c1[0]);
            for j in 0..D {
                let y = (0..D).fold(V::zero(), |s, a| s + gap.0[a].scale(basis[a][j]));
                for k in 0..16 {
                    let x = &mut c1[0][t1.len() + D * i + j][r + k];
                    *x = *x + y.0[k]
                }
            }
        }
    }
    // (iii) and (iv): the blocks of one mask column cancel sums of blocks, residue by residue.
    let o = &r0.opening;
    let pairs = weights(m, &air.claims(), &r0.r, &o.samples, o.gamma);
    let cells0 = cells(air, &c0);
    let absorb =
        |c1: &mut Vec<Vec<Vec<F>>>, t: usize, c: usize, blocks: usize, sums: &[&[E]], queries: &[F], step: &str| {
            let diff: Vec<F> = cells(air, c1).iter().zip(&cells0).map(|(&a, &b)| b - a).collect();
            let first = (off[t] + (c << air.tables[t].logh)) >> K;
            let span = if unused.contains(&(t, c)) { first..first } else { first..first + blocks };
            let mut rows = vec![];
            for a in sums {
                for (l, r) in coords(&a[span.clone()]).into_iter().zip(coords(&add_blocks(&diff, a))) {
                    rows.push([l, r].concat())
                }
            }
            for &x in queries {
                let p = powers(x, diff.len() >> K);
                rows.push(
                    [
                        p[span.clone()].to_vec(),
                        coords(&add_blocks(&diff, &p.iter().map(|&y| E::lift(y)).collect::<Vec<_>>())).remove(0),
                    ]
                    .concat(),
                )
            }
            let x = solve(rows, BLOCK).1.ok_or(format!("step {step} has no solution"))?;
            for (j, x) in x.iter().enumerate() {
                for (b, &y) in x.iter().enumerate() {
                    c1[t][c][b * BLOCK + j] = c1[t][c][b * BLOCK + j] + y
                }
            }
            Ok::<(), String>(())
        };
    absorb(&mut c1, TALL, key.degree, 32, &[&pairs[1].0, &pairs[2].0], &[], "(iii)")?;
    let rest: Vec<&[E]> = [0].into_iter().chain(4..pairs.len()).map(|i| &pairs[i].0[..]).collect();
    absorb(&mut c1, NULL, 0, 1 << (air.tables[NULL].logh - K), &rest, &o.queries, "(iv)")?;
    // (R2): combinations of random fillings of the zerocheck masks, with all blocks in K and value 0 at r
    let r1 = run(&c1)?.0;
    let (f, mut rng, mut fillings, mut effects) = (summands(key, &r0.batch, inst), Rng::test(13), vec![], vec![]);
    let masks: Vec<(usize, usize)> = [TALL, SHORT]
        .into_iter()
        .flat_map(|t| (0..air.tables[t].constraints.len()).map(move |c| (t, c)))
        .filter(|x| !unused.contains(x))
        .collect();
    for (i, &(t, c)) in masks.iter().enumerate() {
        for _ in 0..60 {
            let table = &air.tables[t];
            let mut col: Vec<F> =
                (0..1 << table.logh).map(|x| if zero(air, t, c, x) { F::ZERO } else { rng.element() }).collect();
            for block in col.chunks_mut(BLOCK) {
                let v = weigh(&[block.to_vec()], &rho)[0];
                project(block, v)
            }
            let mut trace = vec![vec![F::ZERO; col.len()]; table.width];
            trace[c] = col.clone();
            let (mut cols, mut e) = (columns(table, &trace), vec![E::ZERO; (n - table.logh) * key.degree]);
            for j in n - table.logh..n {
                e.extend(cols.round(&r0.batch.zeta[j + 1..], key.degree, &f[t]));
                cols.bind(r0.r[r0.r.len() - n + j])
            }
            e.extend((0..masks.len()).map(|j| if i == j { cols.values()[c] } else { E::ZERO }));
            fillings.push((t, c, col));
            effects.push(flat(&e))
        }
    }
    let target = flat(
        &r0.rounds
            .iter()
            .zip(&r1.rounds)
            .map(|(&a, &b)| a - b)
            .chain(masks.iter().map(|_| E::ZERO))
            .collect::<Vec<_>>(),
    );
    let x =
        solve(target.iter().enumerate().map(|(i, &y)| effects.iter().map(|e| e[i]).chain([y]).collect()).collect(), 1)
            .1
            .ok_or("(R2) has no solution")?;
    for ((t, c, col), &y) in fillings.iter().zip(&x[0]) {
        for (a, &b) in c1[*t][*c].iter_mut().zip(col) {
            *a = *a + y * b
        }
    }
    absorb(&mut c1, NULL, 0, 1 << (air.tables[NULL].logh - K), &rest, &o.queries, "(iv)")?;
    let (r1, ch1) = run(&c1)?;
    ensure(r0.opening.folded == r1.opening.folded, "the folded words differ")?;
    verify(key, inst, &mut Verifier::new(&start, &ch1.proof, Some(&ch0.drawn)))?;
    compare(&c0.concat(), &c1.concat(), &ch0, &ch1)
}
