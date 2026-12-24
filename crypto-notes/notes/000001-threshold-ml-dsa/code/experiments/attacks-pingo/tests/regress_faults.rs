//! A wrong value of Shape at one honest signer, as a fault in memory or a wrong program leaves it. No equation of a proof
//! reads the rest, inv or phi. The plain form at 5 of 7 with three active signers, a dealt key and the real engine: the
//! signer at place 0 holds the wrong value, and those at 1 and 2 are corrupt.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use attacks_pingo::fit::{C, Roots, cosine, roots, roots_of};
use attacks_pingo::plain::whole;
use attacks_pingo::{expect, say};
use common::keys;
use harness::seed::Seeds;
use pingo::engine::Layout;
use pingo::names;
use pingo::params::{self, CELL};
use pingo::shape::Shape;
use rayon::prelude::*;
use regress_support::*;
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("faults");
type Eleven = [C; 11];

/// The eigenvector of the largest or least eigenvalue of the mean of z z* at one root.
fn axis(z: &[Eleven], largest: bool) -> Eleven {
    let mut m = [[C::default(); 11]; 11];
    for v in z {
        (0..121).for_each(|x| m[x / 11][x % 11] += v[x / 11] * v[x % 11].conj());
    }
    let trace = (0..11).map(|l| m[l][l].0).sum::<f64>();
    let mut u = z[0];
    for _ in 0..300 {
        let times = |l: usize| (0..11).fold(C::default(), |s, j| s + m[l][j] * u[j]);
        u = std::array::from_fn(|l| if largest { times(l) } else { u[l].times(trace / 5.0) - times(l) });
        let size = u.iter().map(|e| e.norm2()).sum::<f64>().sqrt();
        u = u.map(|e| e.times(1.0 / size));
    }
    u
}

fn along(u: &Eleven, v: &Eleven) -> C {
    (0..11).fold(C::default(), |s, l| s + u[l].conj() * v[l])
}

/// Runs pools of one attempt with the wrong value. After each marked count of calls it compares an axis of the summed
/// responses at each root with the rest, and their slope on c along this axis with the one piece that the cheaters lack.
fn play(what: &str, spoil: fn(&mut Shape), sides: &[bool], marks: &[usize]) -> [f64; 2] {
    let (row, set) = (params::row(5, 7, 3).unwrap(), [0, 1, 2, 3, 4]);
    let seed = (0..8).map(|s| S.get("deal", 0, s)).find(|s| keys::deal(&row, &set, s).is_ok()).unwrap();
    let (g, mut held) = keys::deal(&row, &set, &seed).unwrap();
    let truth = rest(&held[0], 0);
    spoil(&mut Arc::get_mut(&mut held[0]).unwrap().turns[0].as_mut().unwrap().shape);
    // The cheaters sum the pieces that they hold, less the fraction, which the record opens. The judge reads the last piece.
    let dealt = keys::pieces(&row, &[], &seed).unwrap();
    let mut known: Vec<f64> = dealt.total.iter().map(|x| -(x & 1023) as f64 / 1024.0).collect();
    let mut hidden = vec![0.0; known.len()];
    for (&holders, seed) in dealt.holders.iter().zip(&dealt.seeds) {
        let (mut piece, to) = ([[0; 256]; 11], if holders & 6 == 0 { &mut hidden } else { &mut known });
        assert!(g.ramp.piece(&g.sid, &g.salt, holders, seed, &mut piece));
        to.iter_mut().zip(piece.as_flattened()).for_each(|(x, &y)| *x += f64::from(y) / 1024.0);
    }
    let layout = Layout { blocks: 1, attempts: 1 };
    let pool = |number: u64| {
        let (c, mut pools, _) = whole(&held, layout, S, [number; 2]);
        let mut x = scored(&c, &held, &mut pools, 0, S, number);
        let call = x.answered(&c, &held[1], &mut pools, layout)?.0;
        let (z, challenge) = (shown(&g, &set, &call, &[&held[1], &held[2]]), names::challenge(&call.hash).1);
        let valid = |sig: Vec<u8>| harness::stock::verifies(&g.public.pk, b"", MESSAGE, &sig);
        Some((z, challenge, c.answered(x.s, &call.replies).unwrap().is_some_and(valid)))
    };
    let last = marks[marks.len() - 1];
    let all: Vec<_> = (0..7 * last as u64 / 2 + 30).into_par_iter().filter_map(pool).collect();
    let signed = all[..last].iter().filter(|x| x.2).count();
    let width = widths(&g).0;
    let white = |l: usize| 1.0 / (width[l] + if l < 5 { 0.0 } else { (CELL * CELL) as f64 / 12.0 }).sqrt();
    let by_root = |p: &[Roots]| -> Vec<Eleven> {
        (0..128).map(|r| std::array::from_fn(|l| p[l][r].times(white(l)))).collect()
    };
    let of = |p: &[f64]| by_root(&Vec::from_iter(p.chunks(256).map(|x| roots(x.try_into().unwrap()))));
    let (rest, hidden, known) = (of(truth.as_flattened()), of(&hidden), of(&known));
    let seen: Vec<_> = all[..last].iter().map(|x| (by_root(&at_roots(&x.0)), roots_of(&x.1))).collect();
    let mut out = [0.0; 2];
    say!("{what}: {last} calls, all proved and answered, and {signed} sums fit the format and verify");
    for (&n, &largest) in marks.iter().flat_map(|n| sides.iter().map(move |s| (n, s))) {
        let column = |r: usize| Vec::from_iter(seen[..n].iter().map(|x| x.0[r]));
        let axes: Vec<_> = (0..128).into_par_iter().map(|r| axis(&column(r), largest)).collect();
        let slope = |r: usize| {
            let top =
                seen[..n].iter().fold(C::default(), |s, x| s + x.1[r].conj() * along(&axes[r], &x.0[r]));
            top.times(1.0 / seen[..n].iter().map(|x| x.1[r].norm2()).sum::<f64>())
                - along(&axes[r], &known[r])
        };
        let flat = |f: &dyn Fn(usize) -> C| Vec::from_iter((0..128).map(f).flat_map(|x| [x.0, x.1]));
        out = [alike(&axes, &rest), cosine(&flat(&slope), &flat(&|r| along(&axes[r], &hidden[r])))];
        let [direction, piece] = out;
        if largest {
            say!("  after {n}: the largest axis has the median cosine {direction:.3} with the rest");
        } else {
            say!(
                "  after {n}: the least axis {direction:.3}; the slope along it {piece:.2} with the hidden piece"
            );
        }
    }
    out
}

#[test]
fn one_release_shows_the_direction() {
    expect(
        play("inv times 40", |s| s.inverse.iter_mut().for_each(|x| *x *= 40), &[true], &[1, 10])[0] > 0.99,
    );
    expect(play("control, true values", |_| {}, &[true], &[1, 10])[0] < 0.4);
}

#[test]
#[ignore = "about nine minutes on four cores"]
fn releases_show_the_direction_and_a_slope() {
    expect(play("the rest doubled", |s| s.scale /= 2, &[true], &[10, 100])[0] > 0.97);
    expect(play("phi zero", |s| s.phi = [0; 256], &[true], &[100, 400])[0] > 0.9);
    let [direction, piece] = play("inv zero", |s| s.inverse = [0; 256], &[false], &[30, 125, 500, 2000]);
    expect(direction > 0.999 && piece > 0.5);
    let [direction, piece] = play("control, true values", |_| {}, &[true, false], &[400]);
    expect(direction < 0.5 && piece.abs() < 0.15);
}
