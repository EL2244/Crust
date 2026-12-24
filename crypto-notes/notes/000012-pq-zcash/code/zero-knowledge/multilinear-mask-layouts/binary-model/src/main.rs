//! Test B, and the steps of the proof of Lemma 5(a) at full size, on the model of the messages.
mod gf;
mod model;
use gf::*;
use model::*;

fn inv_wide(a: W) -> W {
    W(a.0 ^ a.1, a.1).scale(inv(mul(a.0, a.0 ^ a.1) ^ mul(mul(a.1, a.1), 1 << 121)))
}
fn packed(bits: &[bool]) -> F {
    bits.iter().rev().fold(0, |a, &b| a << 1 | b as F)
}
/// What the tests compute and the proof uses.
struct Tools {
    e: Vec<F>,
    reads: Vec<Vec<F>>,
    free: System,
    after_lo: System,
    rows: Bits,
    half: Bits,
    four: Bits,
    a: Vec<bool>,
    at_tau: Bits,
    at_r: Bits,
    cells5: Vec<usize>,
    n5: Vec<Vec<bool>>,
    on_n5: System,
}
fn test_b(sh: &Shape, c: &Challenges) -> Result<Tools, &'static str> {
    let (r, tau, h, k) = (&c.r, &c.tau, H, 1 << sh.f);
    let ensure = |ok: bool, what| if ok { Ok(()) } else { Err(what) };
    let (fold, yu, r7) = (eq_wide(&c.rho), top_wide(c.y), c.rs[7]);
    let (l1, l2) = (fold[fold.len() - 2], fold[fold.len() - 1]);
    ensure(
        r[1..].iter().chain(&tau[1..]).chain(&c.rs[1..]).all(|&x| x > 1)
            && (ETA + 1..=h).all(|i| r[i] != tau[i])
            && mul(tau[ETA + 2], mul(r[ETA + 2] ^ 1, r[ETA + 1] ^ 1))
                != mul(r[ETA + 2], mul(tau[ETA + 2] ^ 1, r[ETA + 1]))
            && c.batch.iter().all(|&x| x != 0)
            && mul(l1.0, l2.1) != mul(l1.1, l2.0)
            && yu.scale(r7 ^ 1) != W(r7, 0)
            && c.queries.iter().all(|&x| mul(top(x), r7 ^ 1) != r7),
        "(T0)",
    )?;
    // The weights of c and Phi on a slot
    let (e, sample) = (eq(&r[1..=h]), novel_wide(c.y, h));
    let mut reads = vec![
        c.switch(&eq(&c.second())),
        eq(&r[6..]),
        eq(&c.lo_point()),
        eq(&c.rs[8..]),
        sample.iter().map(|x| x.0).collect(),
        sample.iter().map(|x| x.1).collect(),
    ];
    reads.extend(c.queries.iter().map(|&x| novel(x, h)));
    let free =
        System::new(&bit_rows(&e[..k]).into_iter().chain(reads.iter().map(|w| w[..k].to_vec())).collect::<Vec<_>>());
    ensure(free.onto(), "(T1)")?;
    let after_lo = System::new(
        &bit_rows(&e[2048..2048 + k]).into_iter().chain([reads[1][2048..2048 + k].to_vec()]).collect::<Vec<_>>(),
    );
    let (half, at_r) = (Bits::new(&[eq(&r[h - 7..=h])]), Bits::new(&[eq(&r[1..=8])]));
    ensure(half.onto() && at_r.onto() && Bits::new(&[eq(&tau[ETA + 2..])]).onto(), "(T2)")?;
    let (ee, zeta, s) = (eq(&r[h - 6..=h]), eq(&c.second()[h - 7..]), eq(&r[h - 1..]));
    let rows = Bits::new(&[&ee, &zeta].map(|v| tensor(&eq(&r[h - 9..=h - 8]), v)));
    ensure(rows.onto() && square(r[h - 10], 64) != r[h - 10], "(T3)")?;
    let cells5: Vec<usize> = (0..41 * 16).map(|i| (i / 16) << 6 | 16 | i % 16).collect();
    let at = |w: &[F]| cells5.iter().map(|&x| w[x]).collect::<Vec<F>>();
    let n5 =
        Bits::new(&(0..5).map(|i| at(&eq(&[&r[1..=ETA + i], &tau[ETA + i + 1..=h]].concat()))).collect::<Vec<_>>())
            .kernel;
    let on_n5 = System::new(&[0, 1].map(|i| n5.iter().map(|v| weigh(&at(&reads[i]), v)).collect()));
    ensure(on_n5.onto(), "(T4)")?;
    let (b, b2, omega) = (eq(&r[h - 10..=h - 8]), eq(&r[h - 5..=h - 3]), (0..128).map(|i| 1 << i).collect::<Vec<F>>());
    let four = Bits::new(&[tensor(&b, &ee), tensor(&b, &zeta), tensor(&b2, &s), tensor(&b2, &omega)]);
    let a = half.kernel.iter().find(|a| {
        weigh(&eq(&r[h - 2..]), a) != 0 && dot(&eq(&r[h - 2..=h - 2]), &[packed(&a[..128]), packed(&a[128..])]) != 0
    });
    ensure(four.onto() && a.is_some(), "(T5)")?;
    Ok(Tools {
        a: a.unwrap().clone(),
        at_tau: Bits::new(&[eq(&tau[ETA + 1..])]),
        e,
        reads,
        free,
        after_lo,
        rows,
        half,
        four,
        at_r,
        cells5,
        n5,
        on_n5,
    })
}
fn read(t: &Tools, cells: &[F]) -> Vec<F> {
    tensor_rows(&t.e, cells).into_iter().chain(t.reads.iter().map(|w| dot(w, cells))).collect()
}
fn add(g: &mut [F], at: usize, x: &[F]) {
    for (a, b) in g[at..].iter_mut().zip(x) {
        *a ^= b
    }
}
fn mirror(g: &mut [F]) {
    for m in 0..U / 128 {
        let t = transpose(&g[TA * U + 128 * m..][..128]);
        g[TB * U + 128 * m..][..128].copy_from_slice(&t)
    }
}
/// Adds the product of a (last bit of the matrix number, row) and k (other three bits, column) to the free matrices of
/// TA.
fn product(g: &mut [F], a: &[bool], k: &[bool]) {
    for m in 0..16 {
        let v = packed(&k[m / 2 * 128..][..128]);
        for i in 0..128 {
            if a[m % 2 * 128 + i] {
                g[TA * U + 128 * m + i] ^= v
            }
        }
    }
}

fn step1(c: &Challenges, t: &Tools, g: &mut [F]) {
    let (r, h) = (&c.r, H);
    let (em, ee, zeta) = (eq(&r[1..=h - 7]), eq(&r[h - 6..=h]), eq(&c.second()[h - 7..]));
    let bits = |x: F| (0..128).map(|j| x >> j & 1 == 1).collect::<Vec<bool>>();
    let scale = inv(em[0] ^ em[2] ^ em[4] ^ em[6]); // the common weight of matrices 0, 2, 4 and 6
    for i in 0..128 {
        let v = [&ee, &zeta].map(|w| {
            mul(scale, em.iter().enumerate().fold(0, |s, (m, &x)| s ^ mul(x, weigh(w, &bits(g[TA * U + 128 * m + i])))))
        });
        for (m, k) in t.rows.solve(&v).unwrap().chunks(128).enumerate() {
            g[TA * U + 256 * m + i] ^= packed(k)
        }
    }
    let b: Vec<F> = (0..8).map(|m| em[2 * m] ^ em[2 * m + 1]).collect();
    let kernel = Bits::new(&[tensor(&b, &ee), tensor(&b, &zeta)]).kernel;
    let sums = System::new(
        &(0..128)
            .map(|j| kernel.iter().map(|k| (0..8).fold(0, |s, m| if k[128 * m + j] { s ^ b[m] } else { s })).collect())
            .collect::<Vec<_>>(),
    );
    let target = transpose(&tensor_rows(&t.e, slot(g, TA)));
    for (k, x) in kernel.iter().zip(sums.solve(&target).unwrap()) {
        if x != 0 {
            product(g, &t.half.solve(&[x]).unwrap(), k)
        }
    }
    mirror(g);
    let pi = (6..=h - 6).fold(1, |a, i| mul(a, r[i] ^ 1));
    let (on_a, on_b) =
        (weigh(&eq(&r[h - 2..]), &t.a), dot(&eq(&r[h - 2..=h - 2]), &[packed(&t.a[..128]), packed(&t.a[128..])]));
    let k = t
        .four
        .solve(&[
            0,
            0,
            mul(dot(&t.reads[1], slot(g, TB)), inv(mul(pi, on_b))),
            mul(dot(&t.reads[1], slot(g, TA)), inv(mul(pi, on_a))),
        ])
        .unwrap();
    product(g, &t.a, &k);
    mirror(g)
}
fn step2(sh: &Shape, c: &Challenges, t: &Tools, g: &mut [F]) {
    let firsts: Vec<usize> = [72, 74].into_iter().chain((128..176).step_by(2).filter(|_| sh.g > H)).collect();
    for s in (0..96).chain(128..176).filter(|s: &usize| !firsts.contains(&(s.wrapping_sub(1)))) {
        let mut v = read(t, slot(g, s));
        if firsts.contains(&s) {
            let o = read(t, slot(g, s + 1));
            v[129] ^= mul(o[129], mul(c.r[5], inv(c.r[5] ^ 1)));
            v[131] ^= mul(o[131], mul(c.rs[7], inv(c.rs[7] ^ 1)));
            let y = W(o[132], o[133]).mul(top_wide(c.y));
            v[132] ^= y.0;
            v[133] ^= y.1;
            for (i, &x) in c.queries.iter().enumerate() {
                v[134 + i] ^= mul(o[134 + i], top(x))
            }
        }
        add(g, s * U, &t.free.solve(&v).unwrap())
    }
}
/// Each tag column moves by a combination of two payload columns of its table. The list gives (tag slot, payload
/// slots).
fn tags(list: &[(usize, usize, usize)], g: &mut [F], rng: &mut Rng) {
    for pair in list.chunks(2) {
        let (x, y) = (rng.f(), rng.f());
        for &(s, a, b) in pair {
            for w in 0..U {
                g[s * U + w] = mul(x, g[a * U + w]) ^ mul(y, g[b * U + w])
            }
        }
    }
}
fn step3(sh: &Shape, c: &Challenges, t: &Tools, g: &mut [F]) {
    let v = read(t, slot(g, LO));
    add(g, LO * U + 2048, &t.after_lo.solve(&[&v[..128], &v[129..130]].concat()).unwrap());
    let es = eq(&c.rs[1..=7]);
    let settle = |g: &mut [F]| {
        for w in 0..U {
            g[125 * U + w] = 0;
            g[125 * U + w] = mul(
                inv_cached(es[125]),
                (0..128).fold(0, |s, i| {
                    let x = g[i * U + w];
                    if x == 0 { s } else { s ^ mul(es[i], x) }
                }),
            )
        }
    };
    settle(g);
    let (first, bits, ratio, e6) =
        (128 - sh.word, sh.word.trailing_zeros() as usize, mul(es[124], inv(es[125])), eq(&c.rs[1..=6]));
    let mut v = vec![0; 134 + c.queries.len()];
    v[128] = mul(inv(e6[62]), (0..64).fold(0, |s, i| s ^ mul(e6[i], dot(&t.reads[0], slot(g, 2 * i)))));
    let word: Vec<Vec<F>> = (first..128).map(|s| t.reads.iter().map(|w| dot(w, slot(g, s))).collect()).collect();
    let wy = novel_wide(top_wide(c.y), bits);
    let k = wy[124 - first].add(wy[125 - first].scale(ratio));
    if k != W::default() {
        let y = word.iter().zip(&wy).fold(W::default(), |s, (x, w)| s.add(w.mul(W(x[4], x[5])))).mul(inv_wide(k));
        (v[132], v[133]) = (y.0, y.1)
    }
    for (i, &x) in c.queries.iter().enumerate() {
        let w = novel(top(x), bits);
        let k = w[124 - first] ^ mul(w[125 - first], ratio);
        if k != 0 {
            v[134 + i] = mul(inv(k), word.iter().zip(&w).fold(0, |s, (p, &w)| s ^ mul(w, p[6 + i])))
        }
    }
    add(g, 124 * U, &t.free.solve(&v).unwrap());
    settle(g)
}
fn inv_cached(x: F) -> F {
    thread_local! { static C: std::cell::Cell<(F, F)> = const { std::cell::Cell::new((0, 0)) } }
    C.with(|c| {
        if c.get().0 != x {
            c.set((x, inv(x)))
        }
        c.get().1
    })
}
fn step4(sh: &Shape, c: &Challenges, g: &mut [F]) {
    let (fold, len) = (eq_wide(&c.rho), sh.word * U);
    let (k, a, b) = (fold.len(), fold[fold.len() - 2], fold[fold.len() - 1]);
    let det = inv(mul(a.0, b.1) ^ mul(a.1, b.0));
    for j in 0..len {
        let f = (0..k).fold(W::default(), |s, i| s.add(fold[i].scale(g[i * len + j])));
        g[(k - 2) * len + j] ^= mul(det, mul(f.0, b.1) ^ mul(f.1, b.0));
        g[(k - 1) * len + j] ^= mul(det, mul(f.0, a.1) ^ mul(f.1, a.0))
    }
}
/// A random change of all witness cells, canceled by free and mask cells.
fn r1(
    sh: &Shape,
    c: &Challenges,
    t: &Tools,
    rng: &mut Rng,
    list: &[(usize, usize, usize)],
    skip: usize,
) -> Vec<String> {
    let mut g = vec![0; SLOTS * U];
    for s in (0..96).chain(128..176) {
        for w in 0..U {
            g[s * U + w] = rng.f()
        }
    }
    mirror(&mut g);
    if skip != 1 {
        step1(c, t, &mut g)
    }
    step2(sh, c, t, &mut g);
    tags(list, &mut g, rng);
    if skip != 3 {
        step3(sh, c, t, &mut g)
    }
    if skip != 4 {
        step4(sh, c, &mut g)
    }
    moved(sh, c, &g)
}
fn at(v: &[F], x: F) -> F {
    (0..4).fold(0, |s, i| s ^ (0..4).filter(|&j| j != i).fold(v[i as usize], |a, j| mul(a, mul(x ^ j, inv(i ^ j)))))
}
/// A random element of S, reached by mask cells with no effect on the linear part.
fn r2(sh: &Shape, c: &Challenges, t: &Tools, rng: &mut Rng) -> Vec<String> {
    let (r, tau) = (&c.r, &c.tau);
    let mut target = rng.fs(4 * N);
    target[1] = 0;
    for i in 1..=N {
        let before = if i == 1 { 0 } else { at(&target[4 * i - 8..], r[i - 1]) };
        target[4 * i - 4] = mul(before ^ mul(tau[i], target[4 * i - 3]), inv(tau[i] ^ 1))
    }
    target[4 * N - 1] ^= mul(at(&target[4 * N - 4..], r[N]), inv(at(&[0, 0, 0, 1], r[N])));
    let mut g = vec![0; SLOTS * U];
    let unit = |n: usize, i: usize| {
        let mut v = vec![0; n];
        v[i] = 1;
        v
    };
    let columns = |cols: Vec<Vec<F>>| {
        System::new(&(0..cols[0].len()).map(|i| cols.iter().map(|c| c[i]).collect()).collect::<Vec<_>>())
    };
    // Rounds 1 to eta - 1 and q_eta(1), by the rows whose top eta bits differ from the selector's in one place
    let prefix = |ones: bool, i: usize| if ones { (1 << ETA) - 1 - (1 << (ETA - i)) } else { 1 << (ETA - i) };
    let keep = |v: &[F]| [&v[..4 * ETA - 4], &v[4 * ETA - 3..4 * ETA - 2]].concat();
    let first: Vec<(usize, usize)> = (0..3).flat_map(|j| (1..ETA).map(move |i| (j, prefix(TALL[j].0, i)))).collect();
    let x = columns(
        first
            .iter()
            .map(|&(j, p)| {
                keep(&rounds(unit(1 << ETA, p), &r[1..=ETA], &tau[1..=ETA], ETA, TALL[j].0, TALL[j].1, c.batch[j]))
            })
            .collect(),
    )
    .solve(&keep(&target))
    .unwrap();
    for (&(j, p), x) in first.iter().zip(x) {
        for (i, b) in t.at_tau.solve(&[x]).unwrap().into_iter().enumerate() {
            g[Z * U + 16 * p + i / 32] ^= (b as F) << (32 * j + i % 32)
        }
    }
    // The other rounds and the tensor of Z, by the rows first read in round eta and by Lo
    let (low, mut cols, mut names) = (eq(&r[ETA..=H]), vec![], vec![]);
    for (j, &(ones, e)) in TALL.iter().enumerate() {
        for i in 0..512 {
            let factor =
                (1..ETA).fold(c.batch[j], |a, l| (0..e).fold(a, |a, _| mul(a, if ones { r[l] } else { r[l] ^ 1 })));
            let bit = !ones as usize;
            let mut v = rounds(unit(1024, 512 * bit + i), &r[ETA..], &tau[ETA..], 1, ones, e, factor);
            v.extend((0..100).map(|k| if k == 32 * j + i % 32 { low[16 * bit + i / 32] } else { 0 }));
            cols.push(v);
            names.push((j, i))
        }
    }
    let lo = eq(&r[ETA + 1..]);
    for (j, &(ones, e)) in SHORT.iter().enumerate() {
        for i in (0..512).filter(|&i| i != 511 * ones as usize) {
            let mut v =
                [vec![0; 4], rounds(unit(512, i), &r[ETA + 1..], &tau[ETA + 1..], 9, ones, e, c.batch[3 + j])].concat();
            v.extend((0..100).map(|k| if k == 96 + j { lo[i] } else { 0 }));
            cols.push(v);
            names.push((3 + j, i))
        }
    }
    let mut rest: Vec<F> = zerocheck(c, &g).iter().zip(&target).skip(4 * ETA - 4).map(|(a, b)| a ^ b).collect();
    rest.extend(&transpose(&tensor_rows(&t.e, slot(&g, Z)))[..96]);
    rest.extend([0; 4]);
    for ((j, i), x) in names.into_iter().zip(columns(cols).solve(&rest).unwrap()) {
        if j >= 3 {
            g[LO * U + 4 * i + j - 3] ^= x
        } else if x != 0 {
            for (p, b) in t.at_r.solve(&[x]).unwrap().into_iter().enumerate() {
                g[Z * U + 32 * p + 16 * !TALL[j].0 as usize + i / 32] ^= (b as F) << (32 * j + i % 32)
            }
        }
    }
    // c and sigma on Z, then steps (3) and (4)
    let x = t.on_n5.solve(&[0, 1].map(|i| dot(&t.reads[i], slot(&g, Z)))).unwrap();
    for (k, x) in t.n5.iter().zip(x) {
        for (&w, &b) in t.cells5.iter().zip(k) {
            if b {
                g[Z * U + w] ^= x
            }
        }
    }
    step3(sh, c, t, &mut g);
    step4(sh, c, &mut g);
    let mut out = moved(sh, c, &g);
    if zerocheck(c, &g) != target {
        out.push("target missed".into())
    }
    let zeros = (0..16).all(|w| g[Z * U + w] as u64 == 0 && g[Z * U + U - 16 + w] >> 64 & 0xffff_ffff == 0)
        && [0, 1, 2046, 2047].iter().all(|&w| g[LO * U + w] == 0);
    if !zeros {
        out.push("a zero of a mask".into())
    }
    out
}
fn main() {
    assert!((0..128).fold(0, |s, i| s ^ square(1 << 121, i)) == 1);
    let (basis, mut rng) = (cantor(21), Rng(1));
    let show =
        |v: Vec<String>| if v.is_empty() { "holds".to_string() } else { format!("fails, moved: {}", v.join(", ")) };
    let gates = |l: &[(usize, usize, usize)]| {
        l.iter().copied().chain((0..16).map(|i| (176 + i, 128 + i, 144 + i))).collect::<Vec<_>>()
    };
    let pairs = |a: [usize; 6], swap: usize| {
        a.iter()
            .enumerate()
            .flat_map(|(i, &p)| [0, 1].map(|b| (112 + 2 * i + (b ^ swap), p + b, p % 4 + b)))
            .collect::<Vec<_>>()
    };
    let good = gates(&pairs([72, 74, 8, 14, 20, 26], 0));
    for sh in [
        Shape { word: 8, f: 8, g: H, t: 76, delta: 19 },
        Shape { word: 8, f: 8, g: H + 1, t: 56, delta: 20 },
        Shape { word: 4, f: 9, g: H + 1, t: 76, delta: 19 },
        Shape { word: 16, f: 8, g: H, t: 122, delta: 20 },
    ] {
        let c = draw(&sh, &basis, &mut rng);
        let t = test_b(&sh, &c).unwrap();
        println!(
            "words of {} slots, f = {}, g = {}, t = {}, domain 2^{}: (R1) {}, (R2) {}",
            sh.word,
            sh.f,
            sh.g,
            sh.t,
            sh.delta,
            show(r1(&sh, &c, &t, &mut rng, &good, 0)),
            show(r2(&sh, &c, &t, &mut rng))
        )
    }
    let sh = Shape { word: 8, f: 8, g: H, t: 76, delta: 19 };
    let c = draw(&sh, &basis, &mut rng);
    let t = test_b(&sh, &c).unwrap();
    for (name, list, skip) in [
        ("the tags of slots 72 to 75 change places modulo 4", gates(&pairs([74, 72, 8, 14, 20, 26], 0)), 0),
        ("the tags of a pair in the other order", gates(&pairs([72, 74, 8, 14, 20, 26], 1)), 0),
        ("without step (1)", good.clone(), 1),
        ("without step (3)", good.clone(), 3),
        ("without step (4)", good.clone(), 4),
    ] {
        println!("control, {name}: (R1) {}", show(r1(&sh, &c, &t, &mut rng, &list, skip)))
    }
    println!(
        "control, t = 123 with f = 8: Test B fails at {}",
        test_b(&Shape { t: 123, ..sh }, &draw(&Shape { t: 123, ..sh }, &basis, &mut rng)).err().unwrap_or("nothing")
    );
    let n = 1000;
    let failures: Vec<_> = (0..n).filter_map(|_| test_b(&sh, &draw(&sh, &basis, &mut rng)).err()).collect();
    println!("Test B at t = 76, domain 2^19: {} failures in {n} draws", failures.len())
}
