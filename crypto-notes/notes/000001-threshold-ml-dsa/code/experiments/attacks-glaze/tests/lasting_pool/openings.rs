//! The slots of all coins, from the openings of two runs on equal shares and other squares.
use crate::desk::{Run, Seat};
use glaze_lasting::layout::Layout;
use glaze_lasting::params::product_bits;
use glaze_lasting::program::Program;
use glaze_lasting::ring;
use moulin_core::field::{Fp, P};
use moulin_core::pack::read_values;
use moulin_mpc::wire::Vector;

/// What Decode gives for all slots, and the sums of each round of openings.
pub type Opened = (Vec<Fp>, Vec<Vec<Fp>>);

/// A run from its products to its end. With older squares, party 1 sets its products so that each opened square is
/// the old one times another square.
pub fn opened(run: &mut Run, seats: &mut [Seat], shape: &Layout, old: Option<(&[Fp], Fp)>) -> Opened {
    let (opens, bits) = (shape.plan(5).opened, product_bits(5));
    let (n, mask) = (opens.len(), (1u64 << bits) - 1);
    let form = Vector { count: n, bits, modulus: 1 << bits };
    let mut all = Vec::from_iter(run.sent[6].iter().map(|m| form.read_words(m)));
    if let Some((old, minus_q)) = old {
        let square = |i: usize| if opens[i] { Fp::reduce(i as u64 + 2).pow(2) } else { Fp::ONE };
        let wanted = ring::from_slots(&Vec::from_iter((0..n).map(|i| old[i] * square(i))));
        for i in 0..n {
            let sum = ((((wanted[i] * minus_q.inv()).value() as u128) << bits) + P as u128 / 2) / P as u128;
            all[1][i] = [0, 2, 3, 4].iter().fold(sum as u64, |x, &p| x.wrapping_sub(all[p][i])) & mask;
        }
        run.open()[1].clear();
        form.write_words(&mut run.open()[1], &all[1]);
    }
    let sums = Vec::from_iter((0..n).map(|i| all.iter().fold(0u64, |x, m| x.wrapping_add(m[i])) & mask));
    run.upto(seats, 8 + shape.rounds()).expect("a ready pool");
    let round = |r: usize| read_values::<Fp>(&run.replies[7 + r][0])[..shape.openings(r)].to_vec();
    (ring::decode(&sums, bits), (0..=shape.rounds()).map(round).collect())
}

/// The values that the program opens on these totals of slots, if it is fed these squares and sums.
fn formed(
    shape: &Layout,
    far: u64,
    slots: &[Fp],
    one: bool,
    squares: &[Fp],
    fed: &[Vec<Fp>],
) -> Vec<Vec<Fp>> {
    let hidden = Vec::from_iter(slots.iter().map(|&x| x * x));
    let mut program = Program::start(shape, far, slots, &hidden, one, squares.to_vec()).expect("a program");
    let step = |sums: &Vec<Fp>| {
        let out = program.next().expect("a round").to_vec();
        program.take(sums);
        out
    };
    fed.iter().map(step).collect()
}

/// A source is a root of its old square. Masks cancel between the first openings of the two runs, which fixes the signs
/// of the sources that they read. The other signs are tried. The old openings then give masks and u.
pub fn slots(shape: &Layout, far: u64, old: &Opened, new: &Opened) -> Vec<Fp> {
    let (opens, coins, sources) = (shape.plan(5).opened, shape.coins(), shape.sources());
    let pick = |x: &[Fp]| Vec::from_iter(x.iter().zip(&opens).filter(|y| *y.1).map(|y| *y.0));
    let (squares, n) = ([pick(&old.0), pick(&new.0)], opens.len());
    let roots = Vec::from_iter(squares[0].iter().map(|x| x.root().expect("a root")));
    let signed = |k: usize, i: usize, minus: usize| {
        if minus & 1 == 1 { -roots[k * sources + i] } else { roots[k * sources + i] }
    };
    let each = |r: usize| shape.openings(r) / coins;
    let factors = |i: usize| {
        let mut unit = vec![Fp::ZERO; n];
        (0..coins).for_each(|k| unit[shape.source(k, i)] = Fp::ONE);
        let [a, b] =
            [(old, 0), (new, 1)].map(|(x, e)| formed(shape, far, &unit, false, &squares[e], &x.1[..1]));
        Vec::from_iter((0..coins * each(0)).map(|x| b[0][x] - a[0][x]))
    };
    let (factors, mut fixed, mut read) =
        (Vec::from_iter((0..sources).map(factors)), vec![Fp::ZERO; n], vec![false; sources]);
    for x in 0..coins * each(0) {
        let (k, on) = (x / each(0), Vec::from_iter((0..sources).filter(|&i| factors[i][x] != Fp::ZERO)));
        let sum = |m: usize| {
            on.iter().enumerate().fold(Fp::ZERO, |s, (e, &i)| s + factors[i][x] * signed(k, i, m >> e))
        };
        let signs = (0..1 << on.len()).find(|&m| sum(m) == new.1[0][x] - old.1[0][x]).unwrap_or(0);
        for (e, &i) in on.iter().enumerate() {
            (fixed[shape.source(k, i)], read[i]) = (signed(k, i, signs >> e), true);
        }
    }
    let (left, mut found) = (Vec::from_iter((0..sources).filter(|&i| !read[i])), fixed.clone());
    for signs in 0..1 << left.len() {
        let (mut tried, mut used) = (fixed.clone(), 0);
        for (k, (e, &i)) in (0..coins).flat_map(|k| left.iter().enumerate().map(move |x| (k, x))) {
            tried[shape.source(k, i)] = signed(k, i, signs >> e);
        }
        for r in 0..old.1.len() {
            let bare = formed(shape, far, &tried, true, &squares[0], &old.1[..=r]);
            for x in 0..coins * each(r) {
                tried[shape.mask(x / each(r), used + x % each(r))] = bare[r][x] - old.1[r][x];
            }
            used += each(r);
        }
        let due = formed(shape, far, &tried, true, &squares[1], &new.1);
        let fits = |k: usize| {
            (0..due.len()).all(|r| (k * each(r)..(k + 1) * each(r)).all(|x| due[r][x] == new.1[r][x]))
        };
        for k in (0..coins).filter(|&k| fits(k)) {
            let own = shape.source(k, 0)..shape.plain(k) + 1;
            found[own.clone()].copy_from_slice(&tried[own]);
        }
    }
    found
}
