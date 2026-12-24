//! The runs whose outputs the page quotes.
use crate::circuit::*;
use crate::expr::*;
use crate::field::*;
use crate::hash::*;
use crate::{mmask, multi, umask, uni};
use std::time::Instant;

fn sizes(p: &Prover) -> String {
    let of = |k: &[Kind]| 4 * p.kinds.iter().filter(|x| k.contains(x)).count();
    format!(
        "{} bytes (clear {}, leaves {}, nodes {}, salts and keys {})",
        4 * p.proof.len(),
        of(&[Kind::Clear, Kind::Nonce]),
        of(&[Kind::Leaf]),
        of(&[Kind::Node, Kind::KeyedNode]),
        of(&[Kind::Salt, Kind::Key])
    )
}
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
type Side<'a> = (&'a dyn Fn(u8) -> (Prover, f64, String), &'a dyn Fn(&Prover) -> Check<()>);
/// Nine runs of each prover in turn, each on another witness: the median size and the least times.
fn measure(sides: [Side; 2]) {
    let mut rows: [Vec<[f64; 4]>; 2] = Default::default();
    for i in 0..9 {
        for (j, (prove, verify)) in sides.iter().enumerate() {
            let (p, secs, remark) = prove(20 + i);
            let check = timed(|| verify(&p).unwrap()).1;
            rows[j].push([4.0 * p.proof.len() as f64, secs - p.grinding, check, p.grinding]);
            if i == 0 {
                println!("{}: first proof {}{remark}", ["plain", "masked"][j], sizes(&p))
            }
        }
    }
    let r = rows.map(|v| {
        let col = |k: usize| v.iter().map(|x| x[k]).collect::<Vec<f64>>();
        let least = |k| col(k).into_iter().fold(f64::MAX, f64::min);
        [median(col(0)), least(1), least(2), col(3).iter().sum::<f64>() / 9.0]
    });
    for (name, x) in ["plain", "masked"].iter().zip(r) {
        println!(
            "{name}: {:.1} kB, proving {:.2} s without grinding, verifying {:.1} ms; mean grinding {:.2} s",
            x[0] / 1e3,
            x[1],
            x[2] * 1e3,
            x[3]
        )
    }
    println!("ratios: size {:.3}, time {:.2}\n", r[1][0] / r[0][0], r[1][1] / r[0][1])
}
/// Changes one element of a proof at a time, at 300 random places.
fn tamper(proof: &[F], verify: &dyn Fn(&[F]) -> Check<()>) {
    let mut rng = Rng::test(7);
    let accepted = (0..300)
        .filter(|_| {
            let mut p = proof.to_vec();
            let i = rng.below(p.len());
            p[i] = p[i] + F::ONE;
            verify(&p).is_ok()
        })
        .count();
    println!(
        "honest proof: {}; with one element changed: {accepted} of 300 accepted",
        verify(proof).map_or_else(|e| e, |_| "accepted".into())
    )
}
fn verdict(r: Check<()>) -> String {
    r.map_or_else(|e| format!("rejected, {e}"), |_| "accepted".into())
}
/// A prover that changes one message and makes the rest of the proof on the changed transcript, for every message or
/// every step-th of those in sparse. Then an honest proof that is cut, lengthened, not reduced or shown for another
/// instance, and a proof for a false root.
fn cheat(
    prove: &dyn Fn(&[F], Option<usize>) -> Prover,
    verify: &dyn Fn(&[F], &[F]) -> Check<()>,
    inst: &[F],
    sparse: std::ops::Range<usize>,
    step: usize,
) {
    let honest = prove(inst, None);
    let mut tally = std::collections::BTreeMap::new();
    for i in (0..honest.sent).filter(|i| !sparse.contains(i) || i % step == 0) {
        *tally.entry(verdict(verify(inst, &prove(inst, Some(i)).proof))).or_insert(0) += 1
    }
    for (v, k) in tally {
        println!("one message changed, {k} cases: {v}")
    }
    let (p, mut other) = (&honest.proof, inst.to_vec());
    other[0] = other[0] + F::ONE;
    println!("one element fewer: {}", verdict(verify(inst, &p[..p.len() - 1])));
    println!("one element more: {}", verdict(verify(inst, &[p, &[F::ZERO][..]].concat())));
    let mut q = p.clone();
    q[honest.kinds.iter().position(|&k| k == Kind::Leaf).unwrap()].0 += P;
    println!("an element not reduced modulo p: {}", verdict(verify(inst, &q)));
    println!("another root: {}", verdict(verify(&other, p)));
    println!("proof made for a false root: {}", verdict(verify(&other, &prove(&other, None).proof)))
}
fn timed<X>(f: impl FnOnce() -> X) -> (X, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64())
}

pub fn u_cost() {
    let t = Forest::new();
    let inst = t.instance();
    for (plain, masked, paths) in [(14, 14, ((1 << 14) - umask::spare_rows()) / 16), (14, 15, 1 << 10)] {
        println!("Protocol U, {paths} paths");
        let c = Circuit::new(plain, (0..16 * paths).collect(), true);
        let key = uni::Key::new(uni::Air::plain(&c));
        let start = [&key.name[..], &inst].concat();
        let shape = |a: &uni::Air| {
            format!(
                "2^{} rows, {} main and {} public columns, {} groups, {} constraints, true degree {:.2} N, d = {}",
                a.logn,
                a.width,
                a.pubs.len(),
                a.groups.len(),
                a.constraints.len(),
                a.true_degree() as f64 / (1 << a.logn) as f64,
                a.d
            )
        };
        println!("plain: {}", shape(&key.air));
        let plain: Side = (
            &|s| {
                let w = c.trace(&t, &inst[9..], s);
                let mut ch = Prover::new(&start, None);
                let secs = timed(|| uni::prove(&key, &w, &inst, None, &mut ch).unwrap()).1;
                (ch, secs, String::new())
            },
            &|p| uni::verify(&key, &inst, &mut Verifier::new(&start, &p.proof, None)),
        );
        let c = Circuit::new(masked, (0..16 * paths).collect(), true);
        let (air, l) = umask::mask(&c);
        umask::check(&c, &air, &l).unwrap();
        let key = uni::Key::new(air);
        let start = [&key.name[..], &inst].concat();
        println!("masked: {}", shape(&key.air));
        let masked: Side = (
            &|s| {
                let w = c.trace(&t, &inst[9..], s);
                let ((ch, n), secs) =
                    timed(|| umask::prove_hiding(&key, &l, &w, &inst, &[[1; 32], [2; 32], [s; 32]]).unwrap());
                (ch, secs, format!("; {:.2} MB of random elements", 4.0 * n as f64 / 1e6))
            },
            &|p| uni::verify(&key, &inst, &mut Verifier::new(&start, &p.proof, None)),
        );
        measure([plain, masked])
    }
}
fn running_example() -> (Forest, Circuit) {
    (Forest::new(), Circuit::new(14, (0..((1 << 14) - umask::spare_rows()) / 16 * 16).collect(), true))
}

pub fn u_couple() {
    let (t, c) = running_example();
    let inst = t.instance();
    let (w0, w1) = (c.trace(&t, &inst[9..], 20), c.trace(&t, &inst[9..], 21));
    type Change = fn(&mut uni::Air, &mut umask::Layout);
    let cases: [(&str, Change, bool); 7] = [
        ("sizes of Theorem 5", |_, _| {}, true),
        ("one row fewer in A", |_, l| l.a.start += 1, true),
        (
            "one row fewer in B",
            |a, l| {
                a.pubs[l.on_b][l.b.start] = F::ZERO;
                l.b.start += 1
            },
            true,
        ),
        ("z* left out", |_, _| {}, false),
        (
            "without (U2)",
            |a, _| {
                for g in &mut a.groups {
                    g.truncate(g.len() - D)
                }
            },
            true,
        ),
        (
            "without (U3)",
            |a, l| {
                a.constraints.truncate(l.real);
                a.width -= 1
            },
            true,
        ),
        ("without (U4)", |_, l| l.batch = usize::MAX, true),
    ];
    for (name, change, blind) in cases {
        let (mut air, mut l) = umask::mask(&c);
        change(&mut air, &mut l);
        println!("{name}: {}", umask::couple(&uni::Key::new(air), &l, &w0, &w1, &inst, blind).unwrap_or_else(|e| e))
    }
}

pub fn u_keys() {
    let (t, c) = running_example();
    let inst = t.instance();
    type Fault = fn(&Circuit, &mut uni::Air, &mut umask::Layout);
    let ungate: Fault = |c, a, _| {
        for g in 2..5 {
            for i in 0..3 {
                if (7..13).contains(&(3 * g + i)) {
                    a.groups[g][i].count = c.terms[3 * g + i].count
                }
            }
        }
    };
    let faults: [(&str, Fault); 23] = [
        ("no fault", |_, _, _| {}),
        ("a constraint without the gate", |c, a, _| a.constraints[20] = c.constraints[20]),
        ("the counts of the writes without the gate", ungate),
        ("the gate is 0 on a real row", |_, a, l| a.pubs[l.gate][5] = F::ZERO),
        ("the gate is 1 on a row of A", |_, a, l| a.pubs[l.gate][l.a.start + 3] = F::ONE),
        ("A is one row short", |_, _, l| l.a.start += 1),
        ("B is one row short", |_, _, l| l.b.start += 1),
        ("A begins among the real rows", |_, a, l| {
            l.a.start = 1 << 13;
            a.pubs[l.gate][l.a.start..].fill(F::ZERO)
        }),
        ("the tables have half the height", |c, a, l| {
            let mut half = c.clone();
            half.logn -= 1;
            half.pubs.iter_mut().for_each(|p| p.truncate(1 << half.logn));
            (*a, *l) = umask::mask(&half);
            l.a.start -= l.a.start % 16;
            a.pubs[l.gate][l.a.start..].fill(F::ZERO)
        }),
        ("a group without count masks", |_, a, _| a.groups[4].truncate(1)),
        ("two count masks share a column", |_, a, _| a.groups[1][3].count = a.groups[0][3].count),
        ("the reserved index is in another entry", |_, a, _| {
            for j in 3..8 {
                a.groups[0][j].tuple.swap(0, 1)
            }
        }),
        ("no separating entry", |_, a, _| {
            for t in a.groups.iter_mut().flatten() {
                t.tuple[1 + D] = int(0)
            }
        }),
        ("two quotient masks share a shift", |_, a, l| a.monomials[D] += l.ell),
        ("quotient masks not at consecutive powers", |_, a, l| a.constraints.swap(l.real + 1, l.real + D)),
        ("a quotient mask on the first-row selector", |_, a, l| {
            a.constraints[l.real] = selector(uni::HALF) * selector(FIRST) * main(l.star)
        }),
        ("a quotient mask without its monomial", |_, a, _| a.monomials.truncate(1)),
        ("too few chunks for the true degree", |_, a, _| a.d = 2),
        ("a constraint reads f*", |_, a, l| a.constraints[0] = a.constraints[0] + public(l.gate) * main(l.star)),
        ("a constraint reads the batch mask", |_, a, l| {
            a.constraints[0] = a.constraints[0] + public(l.gate) * main(l.batch)
        }),
        ("a tuple reads the tag outside its places", |_, a, l| a.groups[0][0].tuple[1] = main(l.tag)),
        ("tags at other places in one tuple", |_, a, l| a.groups[0][0].tuple.swap(l.places.start, l.places.start + 1)),
        ("a count reads a selector", |_, a, _| {
            a.groups[0][0].count = a.groups[0][0].count * (selector(FIRST) + int(1) - selector(FIRST))
        }),
    ];
    for (name, fault) in faults {
        let (mut air, mut l) = umask::mask(&c);
        fault(&c, &mut air, &mut l);
        println!(
            "{name}: {}",
            umask::check(&c, &air, &l).map_or_else(|e| format!("refused, {e}"), |_| "accepted".into())
        )
    }
    for (name, e) in [
        ("the original circuit has a last-row rule", selector(LAST) * main(0)),
        ("the last real row reads the next row", next(0) - main(0)),
    ] {
        let mut c = c.clone();
        c.constraints.push(e);
        let (air, l) = umask::mask(&c);
        println!(
            "{name}: {}",
            umask::check(&c, &air, &l).map_or_else(|e| format!("refused, {e}"), |_| "accepted".into())
        )
    }
    let (air, l) = umask::mask(&c);
    let key = uni::Key::new(air);
    let start = [&key.name[..], &inst].concat();
    let proof = umask::prove_hiding(&key, &l, &c.trace(&t, &inst[9..], 20), &inst, &[[1; 32]; 3]).unwrap().0.proof;
    tamper(&proof, &|p| uni::verify(&key, &inst, &mut Verifier::new(&start, p, None)));
    // A false statement: the first leaf is not in the tree. A free row writes the digest that the second row expects.
    let mut false_inst = inst.clone();
    false_inst[9] = false_inst[9] + F::ONE;
    let (honest, mut w) = (c.trace(&t, &inst[9..], 20), c.trace(&t, &false_inst[9..], 20));
    for k in 0..2 {
        w[MULT + k][0] = F::ZERO
    }
    for (name, fault) in [("with the gate", faults[0].1), ("without the gate on the writes", ungate)] {
        let (mut air, mut l) = umask::mask(&c);
        fault(&c, &mut air, &mut l);
        let mut cells = umask::fill(&air, &l, &w, &mut Rng::test(5));
        for k in 0..c.width {
            cells[k][l.a.start] = honest[k][0]
        }
        for k in 0..D {
            cells[l.tag + k][l.a.start] = cells[l.tag + k][0]
        }
        for r in l.a.clone() {
            for k in 0..6 {
                if r > l.a.start || k > 1 {
                    cells[MULT + k][r] = F::ZERO
                }
            }
        }
        let key = uni::Key::new(air);
        let start = [&key.name[..], &false_inst].concat();
        let mut ch = Prover::new(&start, None);
        uni::prove(&key, &cells, &false_inst, Some(&mut Rng::test(6)), &mut ch).unwrap();
        let r = uni::verify(&key, &false_inst, &mut Verifier::new(&start, &ch.proof, None));
        println!("forgery {name}: {}", verdict(r))
    }
    let c = Circuit::new(12, (0..((1 << 12) - umask::spare_rows()) / 16 * 16).collect(), true);
    let (air, l) = umask::mask(&c);
    let cells = umask::fill(&air, &l, &c.trace(&t, &inst[9..], 20), &mut Rng::test(5));
    let key = uni::Key::new(air);
    let start = |x: &[F]| [&key.name[..], x].concat();
    cheat(
        &|x, lie| {
            let mut ch = Prover::new(&start(x), None);
            ch.lie = lie;
            uni::prove(&key, &cells, x, Some(&mut Rng::test(6)), &mut ch).unwrap();
            ch
        },
        &|x, p| uni::verify(&key, x, &mut Verifier::new(&start(x), p, None)),
        &inst,
        0..0,
        1,
    )
}

pub fn m_cost() {
    let t = Forest::new();
    let inst = t.instance();
    for (plain, masked, paths) in [(13, 13, mmask::usable(13).len() / 16), (13, 14, 1 << 9)] {
        println!("Protocol M, {paths} paths");
        let c = Circuit::new(plain, (0..16 * paths).collect(), false);
        let key = multi::Key::new(multi::Air::plain(&c));
        let start = [&key.name[..], &inst].concat();
        let shape = |a: &multi::Air| {
            format!(
                "tables (log height, columns) {:?}, {} cells used of 2^{}, degree {}",
                a.tables.iter().map(|t| (t.logh, t.width)).collect::<Vec<_>>(),
                a.tables.iter().map(|t| t.width << t.logh).sum::<usize>(),
                a.offsets().1,
                a.degree()
            )
        };
        println!("plain: {}", shape(&key.air));
        let plain: Side = (
            &|s| {
                let w = [c.trace(&t, &inst[9..], s)];
                let mut ch = Prover::new(&start, None);
                let secs = timed(|| multi::prove(&key, &w, &inst, None, &mut ch).unwrap()).1;
                (ch, secs, String::new())
            },
            &|p| multi::verify(&key, &inst, &mut Verifier::new(&start, &p.proof, None)),
        );
        let c = Circuit::new(masked, mmask::usable(masked)[..16 * paths].to_vec(), false);
        let air = mmask::mask(&c);
        mmask::check(&c, &air).unwrap();
        let key = multi::Key::new(air);
        let start = [&key.name[..], &inst].concat();
        println!("masked: {}", shape(&key.air));
        let masked: Side = (
            &|s| {
                let w = c.trace(&t, &inst[9..], s);
                let ((ch, n), secs) =
                    timed(|| mmask::prove_hiding(&key, &w, &inst, &[[1; 32], [2; 32], [s; 32]]).unwrap());
                (ch, secs, format!("; {:.2} MB of random elements", 4.0 * n as f64 / 1e6))
            },
            &|p| multi::verify(&key, &inst, &mut Verifier::new(&start, &p.proof, None)),
        );
        measure([plain, masked])
    }
}
fn prime_instance() -> (Forest, Circuit) {
    let rows = mmask::usable(13);
    (Forest::new(), Circuit::new(13, rows[..rows.len() / 16 * 16].to_vec(), false))
}

pub fn m_couple() {
    use mmask::*;
    let (t, c) = prime_instance();
    let inst = t.instance();
    let (w0, w1) = (c.trace(&t, &inst[9..], 20), c.trace(&t, &inst[9..], 21));
    let key = multi::Key::new(mask(&c));
    let cases: [(&str, _, Vec<(usize, usize)>); 10] = [
        ("layout W", FREE, vec![]),
        ("seven free rows in a block", 8..15, vec![]),
        ("six free rows in a block", 8..14, vec![]),
        ("O_1 unused", FREE, vec![(NULL, 0)]),
        ("O_2 unused", FREE, vec![(TALL, 4)]),
        ("R_2 unused", FREE, vec![(TALL, 1)]),
        ("R_3 unused", FREE, vec![(TALL, 2)]),
        ("R' unused", FREE, vec![(TALL, 3)]),
        ("U_3 unused", FREE, vec![(SHORT, 2)]),
        ("all short masks unused", FREE, (0..6).map(|c| (SHORT, c)).collect()),
    ];
    for (name, positions, unused) in cases {
        println!("{name}: {}", couple(&key, &w0, &w1, &inst, positions, &unused).unwrap_or_else(|e| e))
    }
}

pub fn m_keys() {
    use mmask::*;
    let (t, c) = prime_instance();
    type Fault = fn(&Circuit, &mut multi::Air);
    let faults: [(&str, Fault); 15] = [
        ("no fault", |_, _| {}),
        ("a constraint without the gate", |c, a| a.tables[0].constraints[20] = c.constraints[20]),
        ("the gate is 0 on a real row", |c, a| a.tables[0].pubs[c.pubs.len()][5] = F::ZERO),
        ("the gate is 1 on a free row", |c, a| a.tables[0].pubs[c.pubs.len()][9] = F::ONE),
        ("a free row writes for a real one", |_, a| {
            let p = &mut a.tables[0].pubs;
            p[0][9] = p[0][0];
            p[12][9] = p[12][0];
            p[12][0] = F::ZERO
        }),
        ("a wire does not balance", |_, a| a.tables[0].pubs[12][0] = F::new(2)),
        ("a count reads the trace", |_, a| a.tables[0].terms[0].count = a.tables[0].terms[0].count * main(0)),
        ("a payload is not affine", |_, a| a.tables[0].terms[0].tuple[1] = main(0) * main(1)),
        ("a payload reads a next view", |_, a| a.tables[0].terms[0].tuple[1] = next(POS)),
        ("two terms share their tag columns", |c, a| a.tables[0].terms[1].tuple[1 + D] = main(c.width)),
        ("a constraint reads a tag", |c, a| {
            a.tables[0].constraints[0] = a.tables[0].constraints[0] + public(c.pubs.len()) * main(c.width)
        }),
        ("a tall mask has the wrong exponent", |_, a| {
            a.tables[TALL].constraints[2] = selector(0) * selector(0) * main(2)
        }),
        ("O_2 has no next view", |_, a| a.tables[TALL].next.clear()),
        ("the short selectors read K bits", |_, a| a.tables[SHORT].sels[0].0.start += 1),
        ("O_1 is too short", |_, a| a.tables[NULL].logh -= 1),
    ];
    for (name, fault) in faults {
        let mut air = mask(&c);
        fault(&c, &mut air);
        println!("{name}: {}", check(&c, &air).map_or_else(|e| format!("refused, {e}"), |_| "accepted".into()))
    }
    for (name, e) in [
        ("every row reads the next row", next(POS) - main(0)),
        ("a constraint reads an undeclared next view", public(5) * next(0)),
    ] {
        let mut c = c.clone();
        c.constraints.push(e);
        println!("{name}: {}", check(&c, &mask(&c)).map_or_else(|e| format!("refused, {e}"), |_| "accepted".into()))
    }
    let late = Circuit::new(13, c.rows.iter().map(|&r| if r < 128 { r } else { r + 128 }).collect(), false);
    println!(
        "paths run into the last block: {}",
        check(&late, &mask(&late)).map_or_else(|e| format!("refused, {e}"), |_| "accepted".into())
    );
    let key = multi::Key::new(mask(&c));
    let mut inst = t.instance();
    let start = [&key.name[..], &inst].concat();
    let proof = prove_hiding(&key, &c.trace(&t, &inst[9..], 20), &inst, &[[1; 32]; 3]).unwrap().0.proof;
    tamper(&proof, &|p| multi::verify(&key, &inst, &mut Verifier::new(&start, p, None)));
    // A false statement: the first leaf is not in the tree, so the second row reads a digest that the first does not
    // write.
    inst[9] = inst[9] + F::ONE;
    let (start, cells) =
        ([&key.name[..], &inst].concat(), fill(&key.air, &c.trace(&t, &inst[9..], 20), &mut Rng::test(5)));
    let mut ch = Prover::new(&start, None);
    multi::prove(&key, &cells, &inst, Some(&mut Rng::test(6)), &mut ch).unwrap();
    println!("false statement: {}", verdict(multi::verify(&key, &inst, &mut Verifier::new(&start, &ch.proof, None))));
    let (rows, inst) = (usable(12), t.instance());
    let c = Circuit::new(12, rows[..rows.len() / 16 * 16].to_vec(), false);
    let key = multi::Key::new(mask(&c));
    let cells = fill(&key.air, &c.trace(&t, &inst[9..], 20), &mut Rng::test(5));
    let start = |x: &[F]| [&key.name[..], x].concat();
    // GKR sends 136 messages, after the key and the root.
    cheat(
        &|x, lie| {
            let mut ch = Prover::new(&start(x), None);
            ch.lie = lie;
            multi::prove(&key, &cells, x, Some(&mut Rng::test(6)), &mut ch).unwrap();
            ch
        },
        &|x, p| multi::verify(&key, x, &mut Verifier::new(&start(x), p, None)),
        &inst,
        3..138,
        10,
    )
}
