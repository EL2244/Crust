//! The masks (U1) to (U5), the key-generation check, the retry loop and the coupling test for Protocol U.
use crate::circuit::*;
use crate::expr::*;
use crate::field::*;
use crate::hash::*;
use crate::ntt::*;
use crate::uni::*;
use std::ops::Range;

/// Where the masks are. The real rows come first, then A, then B, and H_0 is the subgroup of even rows.
#[derive(Clone)]
pub struct Layout {
    pub a: Range<usize>,
    pub b: Range<usize>,
    pub ell: usize,
    pub star: usize,
    pub batch: usize,
    pub tag: usize,
    pub gate: usize,
    pub on_b: usize,
    pub real: usize,
    pub places: Range<usize>,
}
pub fn spare_rows() -> usize {
    4 * QUERIES + 10 * D + 1
}

pub fn mask(c: &Circuit) -> (Air, Layout) {
    let (n, d, w) = (1usize << c.logn, 4, c.width);
    let (na, nb, ell) = (2 * QUERIES + 5 * D, 2 * QUERIES + 5 * D + 1, QUERIES + 3 * D);
    let l = Layout {
        a: n - na - nb..n - nb,
        b: n - nb..n,
        ell,
        tag: w,
        batch: w + D,
        star: w + 2 * D,
        gate: c.pubs.len(),
        on_b: c.pubs.len() + 1,
        real: c.constraints.len(),
        places: 2 + D..2 + 2 * D,
    };
    let mut pubs = c.pubs.clone();
    for p in &mut pubs {
        p[l.a.start..].fill(F::ZERO)
    }
    for r in [0..l.a.start, l.b.clone()] {
        pubs.push((0..n).map(|i| F::new(r.contains(&i) as u32)).collect())
    }
    let mut constraints: Vec<Ex> = c.constraints.iter().map(|&e| public(l.gate) * e).collect();
    let monomials: Vec<usize> = (0..D * (d - 1)).map(|i| (1 + i / D) * n - (i + 1) * ell).collect();
    constraints.extend((0..monomials.len()).map(|i| selector(HALF) * selector(HALF + 1 + i) * main(l.star)));
    let data: Vec<Term> = c
        .terms
        .iter()
        .map(|t| Term {
            bus: t.bus,
            count: public(l.gate) * t.count,
            tuple: t.tuple.iter().copied().chain([int(1)]).chain((0..D).map(|j| main(l.tag + j))).collect(),
        })
        .collect();
    let groups = data
        .chunks(3)
        .enumerate()
        .map(|(g, terms)| {
            terms
                .iter()
                .cloned()
                .chain((0..D).map(|j| {
                    let mut tuple = vec![int(0); l.places.end];
                    tuple[0] = int(j as i64);
                    Term { bus: terms[0].bus, count: public(l.on_b) * main(D * g + j), tuple }
                }))
                .collect()
        })
        .collect();
    (Air { logn: c.logn, width: w + 2 * D + 1, pubs, constraints, groups, monomials, d, keyed: true }, l)
}
fn reserved(t: &Term) -> bool {
    t.tuple.iter().all(|e| e.constant().is_some())
}
/// The columns that hold the counts of the reserved terms, by group.
fn count_columns(air: &Air) -> Vec<Vec<usize>> {
    air.groups
        .iter()
        .map(|g| {
            g.iter()
                .filter(|t| reserved(t))
                .flat_map(|t| leaves(&[t.count]))
                .filter_map(|n| if let Node::Main(c) = n { Some(c) } else { None })
                .collect()
        })
        .collect()
}

/// The key-generation check: (U1) to (U5), their sizes, the true degree and (C0). Identities between
/// polynomials in the cells are tested row by row, on five random fillings.
pub fn check(c: &Circuit, air: &Air, l: &Layout) -> Check<()> {
    let (n, w, real) = (1usize << air.logn, air.tuple_width(), l.a.start);
    ensure(
        l.a.len() >= 2 * QUERIES + 5 * D && l.b.len() >= 2 * QUERIES + 5 * D + 1 && l.ell >= QUERIES + 3 * D,
        "sizes of Theorem 5",
    )?;
    ensure(l.a.end <= l.b.start && l.b.end <= n && air.keyed, "rows A and B, keyed trees")?;
    ensure(air.logn == c.logn, "(C0) height of the tables")?;
    ensure(c.rows.iter().all(|&r| r < real), "(C0)(i) a row of the circuit is not real")?;
    let data: Vec<&Term> = air.groups.iter().flatten().filter(|t| !reserved(t)).collect();
    let terms: Vec<Ex> = air.groups.iter().flatten().flat_map(|t| t.all()).collect();
    let listed = |e: &[Ex]| leaves(e).iter().all(|x| !matches!(x, Node::Sel(s) if *s > HALF + air.monomials.len()));
    ensure(
        l.real <= air.constraints.len()
            && l.places.end <= w
            && l.on_b < air.pubs.len()
            && listed(&air.constraints)
            && listed(&terms),
        "indices in range",
    )?;
    ensure(air.true_degree() < (air.d + 1) * n, "true degree")?;
    let own = &air.constraints[..l.real];
    ensure(air.groups.iter().flatten().all(|t| t.tuple.len() == w), "one tuple width")?;
    ensure(!leaves(&terms).iter().any(|x| matches!(x, Node::Sel(_))), "terms read a selector")?;
    // (U2)
    let mut counts = vec![];
    for g in &air.groups {
        ensure(g.iter().all(|t| t.bus == g[0].bus), "(U2) one bus for a group")?;
        let r: Vec<&Term> = g.iter().filter(|t| reserved(t)).collect();
        ensure(r.len() == D, "(U2) reserved terms in every group")?;
        for (j, t) in r.iter().enumerate() {
            ensure(
                t.tuple
                    .iter()
                    .enumerate()
                    .all(|(i, e)| e.constant() == Some(F::new(if i == 0 { j as u32 } else { 0 }))),
                "(U2) reserved tuples",
            )?;
            match t.count.node() {
                Node::Mul(x, y) if x.node() == Node::Pub(l.on_b) => counts.push(y.node()),
                _ => return Err("(U2) form of the counts".into()),
            }
        }
    }
    ensure(
        counts.iter().enumerate().all(|(i, x)| matches!(x, Node::Main(k) if *k < c.width) && !counts[..i].contains(x)),
        "(U2) distinct count columns",
    )?;
    ensure((0..n).all(|r| air.pubs[l.on_b][r] == F::new(l.b.contains(&r) as u32)), "(U2) indicator of B")?;
    // (U3)
    ensure(air.constraints.len() == l.real + D * (air.d - 1), "(U3) number of constraints")?;
    let mut shifts = vec![];
    for (i, e) in air.constraints[l.real..].iter().enumerate() {
        let Node::Mul(x, y) = e.node() else { return Err("(U3) form".into()) };
        let Node::Mul(h, m) = x.node() else { return Err("(U3) form".into()) };
        let (Node::Sel(HALF), Node::Sel(s), true) = (h.node(), m.node(), y.node() == Node::Main(l.star)) else {
            return Err("(U3) form".into());
        };
        ensure(s > HALF, "(U3) form")?;
        let gap = ((1 + i / D) * n).checked_sub(air.monomials[s - HALF - 1]).ok_or("(U3) exponent")?;
        ensure(gap % l.ell == 0 && gap > 0 && gap + l.ell <= n / 2 && !shifts.contains(&gap), "(U3) shifts")?;
        shifts.push(gap)
    }
    ensure(!reads(own, l.star) && !reads(&terms, l.star), "(U3) f* is read")?;
    // (U4), (U5)
    ensure(
        l.batch + D <= air.width
            && (l.batch..l.batch + D)
                .all(|k| !reads(&air.constraints, k) && !reads(&terms, k) && k >= c.width && k != l.star),
        "(U4) batch mask is read",
    )?;
    ensure(l.places.len() == D && l.places.start > 0, "(U5) places")?;
    for t in &data {
        let others: Vec<Ex> = t
            .all()
            .into_iter()
            .enumerate()
            .filter(|(i, _)| *i == 0 || !l.places.contains(&(i - 1)))
            .map(|x| x.1)
            .collect();
        ensure(
            l.places.clone().enumerate().all(|(j, i)| t.tuple[i].node() == Node::Main(l.tag + j)),
            "(U5) tags at fixed places",
        )?;
        ensure(
            (l.tag..l.tag + D).all(|k| k >= c.width && !reads(&others, k) && !reads(&air.constraints, k)),
            "(U5) tag is read",
        )?
    }
    // (C0)(iv): an entry outside the tag that is a nonzero constant in all data tuples
    ensure(
        (1..w).any(|i| {
            !l.places.contains(&i) && data.iter().all(|t| t.tuple[i].constant().is_some_and(|x| x != F::ZERO))
        }),
        "(C0)(iv) separating entry",
    )?;
    // (U1) and (C0)(i), (ii), (iii), (vi)
    ensure(
        own.len() == c.constraints.len()
            && data.len() == c.terms.len()
            && data.iter().zip(&c.terms).all(|(a, b)| a.bus == b.bus),
        "(C0)(i) shape",
    )?;
    let masked = Program::new(
        &own.iter()
            .copied()
            .chain(data.iter().zip(&c.terms).flat_map(|(t, o)| t.all()[..o.all().len()].to_vec()))
            .collect::<Vec<_>>(),
    );
    let original =
        Program::new(&c.constraints.iter().copied().chain(c.terms.iter().flat_map(|t| t.all())).collect::<Vec<_>>());
    let mut at = own.len();
    let count_at: Vec<usize> = c
        .terms
        .iter()
        .map(|t| {
            at += t.all().len();
            at - t.all().len()
        })
        .collect();
    let (sel, mut rng) = (air.row_selectors(), Rng::test(3));
    for _ in 0..5 {
        let inst = rng.elements(18);
        for r in (0..n).step_by(16) {
            let (m, x, x2, mut m2) =
                (rng.lanes(air.width), rng.lanes(air.width), rng.lanes(air.width), rng.lanes(air.width));
            m2[..c.width].copy_from_slice(&m[..c.width]);
            let run = |p: &Program, m: &[V], x: &[V], pubs: &[Vec<F>]| {
                p.eval(&Row {
                    main: m,
                    next: x,
                    public: &lanes(pubs, r, true),
                    sel: &lanes(&sel, r, true),
                    inst: &inst,
                })
            };
            let (v, o, other) =
                (run(&masked, &m, &x, &air.pubs), run(&original, &m2, &x, &c.pubs), run(&masked, &m, &x2, &air.pubs));
            for k in 0..16 {
                let is = |i: usize| v[i].0[k];
                if r + k < real {
                    ensure((0..v.len()).all(|i| is(i) == o[i].0[k]), "(C0)(i) real rows differ from the original")?;
                    if r + k + 1 == real {
                        ensure((0..v.len()).all(|i| is(i) == other[i].0[k]), "(C0)(ii) a real row reads a free row")?
                    }
                } else {
                    ensure((0..own.len()).all(|i| is(i) == F::ZERO), "(U1) a constraint is not gated")?;
                    ensure(count_at.iter().all(|&i| is(i) == F::ZERO), "(U1) a count is not gated")?
                }
            }
        }
    }
    ensure(
        c.constraints.iter().all(|&e| real == n || !leaves(&[e]).contains(&Node::Sel(LAST))),
        "(C0)(vi) a boundary rule is off the real rows",
    )
}

/// Fills the masks of a trace of the original circuit.
pub fn fill(air: &Air, l: &Layout, trace: &[Vec<F>], rng: &mut Rng) -> Vec<Vec<F>> {
    let n = 1 << air.logn;
    let mut t = trace.to_vec();
    t.resize(air.width, vec![F::ZERO; n]);
    for j in 0..D {
        let tau = rng.element();
        t[l.tag + j].fill(tau)
    }
    for c in &mut t {
        c[l.b.start..].fill(F::ZERO);
        for r in l.a.clone() {
            c[r] = rng.element()
        }
    }
    let mut total = [F::ZERO; D]; // one bus
    let counts = count_columns(air);
    for g in &counts {
        for (j, &c) in g.iter().enumerate() {
            for r in l.b.clone() {
                t[c][r] = rng.element();
                total[j] = total[j] + t[c][r]
            }
        }
    }
    for (j, &c) in counts[0].iter().enumerate() {
        t[c][l.b.start] = t[c][l.b.start] - total[j]
    }
    if l.batch < air.width {
        for j in 0..D {
            t[l.batch + j] = rng.elements(n)
        }
    }
    if l.star < air.width {
        t[l.star] = (0..n).map(|r| if r % 2 == 1 { rng.element() } else { F::ZERO }).collect()
    }
    t
}
/// Up to four attempts on seeds from three strings. Each result is checked before it is returned.
pub fn prove_hiding(
    key: &Key,
    l: &Layout,
    trace: &[Vec<F>],
    inst: &[F],
    strings: &[[u8; 32]; 3],
) -> Option<(Prover, usize)> {
    let start = [&key.name, inst].concat();
    let mut input = blake3::Hasher::new();
    input.update(&bytes(&start));
    for c in trace {
        input.update(&bytes(c));
    }
    let seeds = Seeds::new(strings, input.finalize().as_bytes());
    (0..4).find_map(|i| {
        let (mut rng, mut ch) = (seeds.attempt(i), Prover::new(&start, None));
        let cells = fill(&key.air, l, trace, &mut rng);
        prove(key, &cells, inst, Some(&mut rng), &mut ch).ok()?;
        verify(key, inst, &mut Verifier::new(&start, &ch.proof, None)).ok()?;
        Some((ch, rng.count))
    })
}

/// One representative of each orbit.
fn orbits(points: &[E]) -> Vec<E> {
    let mut v: Vec<E> = vec![];
    for &x in points {
        if !v.iter().any(|y| if x.generates() { y.orbit().contains(&x) } else { *y == x }) {
            v.push(x)
        }
    }
    v
}
/// The equations over F that weights in E give: D for a generator, one for a point of F.
fn equations(points: &[E], weights: impl Fn(E) -> Vec<E>) -> Vec<Vec<F>> {
    points.iter().flat_map(|&x| coords(&weights(x)).into_iter().take(if x.generates() { D } else { 1 })).collect()
}
/// Appends, as right-hand sides, the differences of two lists of polynomials at the points.
fn with_targets(mut m: Vec<Vec<F>>, points: &[E], p0: &[Vec<F>], p1: &[Vec<F>]) -> Vec<Vec<F>> {
    let diff: Vec<Vec<F>> = p0.iter().zip(p1).map(|(a, b)| a.iter().zip(b).map(|(&x, &y)| x - y).collect()).collect();
    for (row, t) in m.iter_mut().zip(equations(points, |x| weigh(&diff, &powers(x, diff[0].len())))) {
        row.extend(t)
    }
    m
}
/// Proves with the first trace, then solves, in the four stages of Theorem 5, for masks that give the second trace
/// the same view at the same challenges. Returns the number of cells that differ and of proof elements that agree.
pub fn couple(key: &Key, l: &Layout, t0: &[Vec<F>], t1: &[Vec<F>], inst: &[F], blind: bool) -> Check<String> {
    let air = &key.air;
    let (n, g, k) = (1usize << air.logn, F::root(air.logn), air.groups.len());
    let start = [&key.name, inst].concat();
    let c0 = fill(air, l, t0, &mut Rng::test(10));
    let mut ch0 = Prover::new(&start, None);
    let r0 = prove(key, &c0, inst, Some(&mut Rng::test(11)), &mut ch0)?;
    let mut c1 = fill(air, l, t1, &mut Rng::test(12));
    if l.batch < air.width {
        for j in l.batch..l.batch + D {
            c1[j] = c0[j].clone()
        }
    }
    let run = |c: &[Vec<F>]| {
        let mut ch = Prover::new(&start, Some(ch0.drawn.clone()));
        prove(key, c, inst, Some(&mut Rng::test(11)), &mut ch).map(|r| (r, ch))
    };
    let star = blind_spot(air.logn, air.width, r0.z, r0.gamma).unwrap();
    let mut s1: Vec<E> = [r0.z, r0.z.scale(g)].into_iter().chain(r0.queries.iter().map(|&x| E::lift(x))).collect();
    if blind {
        s1.push(star)
    }
    let s2 = orbits(&s1.iter().flat_map(|&x| [x, x.scale(g)]).collect::<Vec<_>>());
    let lagrange = |rows: Range<usize>| {
        move |x: E| {
            let z = (pow(x, n as u64) - E::ONE).scale(F::new(n as u32).inv());
            rows.clone()
                .map(|r| {
                    let h = pow(g, r as u64);
                    (z * (x - E::lift(h)).inv()).scale(h)
                })
                .collect::<Vec<E>>()
        }
    };
    let fail = |s: &'static str| move || format!("stage {s} has no solution");
    // (1) The count cells: a change of phi_c by delta on a row is a change of its counts by the coordinates of delta.
    let counts = count_columns(air);
    let basis = coords(&(0..D).map(|j| (r0.offset - E::lift(F::new(j as u32))).inv()).collect::<Vec<_>>());
    let inverse =
        solve(basis.iter().enumerate().map(|(i, r)| [r.clone(), E::unit(i).0.to_vec()].concat()).collect(), D)
            .1
            .unwrap();
    let steer = |c1: &mut Vec<Vec<F>>, c: usize, delta: &[Vec<F>]| {
        for (i, r) in l.b.clone().enumerate() {
            for (j, &col) in counts[c].iter().enumerate() {
                c1[col][r] = (0..D).fold(c1[col][r], |s, a| s + inverse[a][j] * delta[a][i])
            }
        }
    };
    let reach = |c: usize| if counts[c].is_empty() { 0..0 } else { l.b.clone() };
    let r1 = run(&c1)?.0;
    for c in 1..k {
        let mut m = with_targets(
            equations(&s1, lagrange(reach(c))),
            &s1,
            &r0.look[c * D..c * D + D],
            &r1.look[c * D..c * D + D],
        );
        // The total of phi_c is N times its constant coefficient. It is matched too, and group 0 makes up the sum.
        let total: Vec<F> = (c * D..c * D + D).map(|i| (r0.look[i][0] - r1.look[i][0]) * F::new(n as u32)).collect();
        m.push([vec![F::ONE; reach(c).len()], total.clone()].concat());
        steer(&mut c1, c, &solve(m, D).1.ok_or_else(fail("1"))?);
        steer(
            &mut c1,
            0,
            &total
                .iter()
                .map(|&x| {
                    let mut v = vec![F::ZERO; l.b.len()];
                    v[0] = -x;
                    v
                })
                .collect::<Vec<_>>(),
        )
    }
    let r1 = run(&c1)?.0;
    let inner = reach(0).start + 1..reach(0).end.max(reach(0).start + 1);
    let psi = solve(with_targets(equations(&s2, lagrange(inner)), &s2, &r0.look[k * D..], &r1.look[k * D..]), D)
        .1
        .ok_or_else(fail("1"))?;
    steer(
        &mut c1,
        0,
        &psi.iter()
            .map(|x| {
                (0..=x.len()).map(|i| *x.get(i).unwrap_or(&F::ZERO) - if i > 0 { x[i - 1] } else { F::ZERO }).collect()
            })
            .collect::<Vec<_>>(),
    );
    // (2) The free rows
    let data = l.tag + D;
    let m =
        with_targets(equations(&s2, lagrange(l.a.clone())), &s2, &r0.main[..data], &interpolate(&c1[..data], F::ONE));
    for (c, x) in solve(m, data).1.ok_or_else(fail("2"))?.iter().enumerate() {
        for (r, &y) in l.a.clone().zip(x) {
            c1[c][r] = c1[c][r] + y
        }
    }
    // (3) The quotient mask: the low coefficients of mu, against f* and the blocks of N coefficients of q above the
    //     first
    let r1 = run(&c1)?.0;
    let blocks = |r: &Run| {
        (1..air.d)
            .flat_map(|e| (0..D).map(move |i| (e, i)))
            .map(|(e, i)| {
                let v: Vec<Vec<F>> = r
                    .omega
                    .iter()
                    .enumerate()
                    .map(|(j, &o)| [powers(o, air.d), (0..air.d).map(|a| F::new((a == j) as u32)).collect()].concat())
                    .collect();
                let inv = solve(v, air.d).1.unwrap();
                (0..n).map(|x| (0..air.d).fold(F::ZERO, |s, j| s + inv[j][e] * r.quotient[j * D + i][x])).collect()
            })
            .collect::<Vec<Vec<F>>>()
    };
    let (b0, b1) = (blocks(&r0), blocks(&r1));
    let len = if l.star < air.width { (air.monomials.len() + 1) * l.ell } else { 0 };
    let alpha = powers(r0.alpha, air.constraints.len());
    let mut m = vec![];
    if len > 0 {
        m = with_targets(
            equations(&s1, |x| {
                let z = pow(x, n as u64 / 2) - E::ONE;
                powers(x, len).iter().map(|&y| y * z).collect()
            }),
            &s1,
            &r0.main[l.star..],
            &r1.main[l.star..],
        )
    }
    for (b, (p0, p1)) in b0.iter().zip(&b1).enumerate() {
        let weights = |x: E| {
            let pw = powers(x, n);
            (0..len)
                .map(|j| {
                    air.monomials
                        .iter()
                        .enumerate()
                        .filter(|(_, &s)| (s + j) / n == 1 + b / D)
                        .fold(E::ZERO, |a, (i, &s)| a + pw[(s + j) % n].scale(alpha[l.real + i].0[b % D]))
                })
                .collect::<Vec<E>>()
        };
        m.extend(with_targets(equations(&s1, weights), &s1, &[p0.clone()], &[p1.clone()]))
    }
    let mu = solve(m, 1).1.ok_or_else(fail("3"))?.remove(0);
    for r in (1..n).step_by(2) {
        c1[l.star][r] = c1[l.star][r] - horner::<F, E>(&mu, E::lift(pow(g, r as u64))).0[0] * F::new(2)
    }
    // (4) The batch mask: a change G of the sum of gamma^j u_j must satisfy gamma^i (1 + kappa) (X - z*) G = (X - z) (X
    //     - g z) (P_0 - P_1).
    let r1 = run(&c1)?.0;
    if l.batch < air.width {
        let mut p: Vec<E> = r0.batch.iter().zip(&r1.batch).map(|(&a, &b)| a - b).collect();
        for x in [r0.z, r0.z.scale(g)] {
            p.insert(0, E::ZERO);
            for j in 0..p.len() - 1 {
                p[j] = p[j] - x * p[j + 1]
            }
        }
        for j in (0..p.len() - 1).rev() {
            p[j] = p[j] + star * p[j + 1]
        }
        ensure(p.remove(0) == E::ZERO, "stage 4 has no solution")?;
        let scale =
            (pow(r0.gamma, (air.pubs.len() + l.batch) as u64) * (E::ONE + pow(r0.gamma, air.width as u64))).inv();
        let basis = coords(&powers(r0.gamma, D));
        let inverse =
            solve(basis.iter().enumerate().map(|(i, r)| [r.clone(), E::unit(i).0.to_vec()].concat()).collect(), D)
                .1
                .unwrap();
        let u: Vec<E> = p[..n]
            .iter()
            .map(|&x| {
                let x = x * scale;
                Ext(std::array::from_fn(|j| (0..D).fold(F::ZERO, |s, a| s + inverse[a][j] * x.0[a])))
            })
            .collect();
        let values = encode(D, n, |c, j| u[j].0[c], n, F::ONE);
        for r in 0..n {
            for (j, y) in values.row(r).into_iter().enumerate() {
                c1[l.batch + j][r] = c1[l.batch + j][r] + y
            }
        }
    }
    let (r1, ch1) = run(&c1)?;
    ensure(r0.batch == r1.batch, "the batched polynomials differ")?;
    verify(key, inst, &mut Verifier::new(&start, &ch1.proof, Some(&ch0.drawn)))?;
    compare(&c0, &c1, &ch0, &ch1)
}
/// The two proofs must agree in everything but the nodes of keyed trees and the nonces, which scripted challenges leave
/// at 0.
pub fn compare(c0: &[Vec<F>], c1: &[Vec<F>], a: &Prover, b: &Prover) -> Check<String> {
    ensure(a.kinds == b.kinds, "the proofs differ in shape")?;
    let outside = (0..a.proof.len()).filter(|&i| !matches!(a.kinds[i], Kind::KeyedNode | Kind::Nonce));
    ensure(outside.clone().all(|i| a.proof[i] == b.proof[i]), "the views differ")?;
    let cells = c0.iter().flatten().zip(c1.iter().flatten()).filter(|(x, y)| x != y).count();
    Ok(format!("equal views: {} cells differ, {} proof elements agree", cells, outside.count()))
}
