//! Cheating provers and weakened verifiers for tests. The feature adds this module and changes no step of an honest call.
use super::*;

/// A change to the values of all entries, with those of the spare places after them.
pub type Change<'a> = Option<&'a dyn Fn(&mut [Fp])>;

/// What a test changes.
#[derive(Default)]
pub struct Cheat<'a> {
    /// The values to which the block commits.
    pub mask: Change<'a>,
    /// The witness, after it is made.
    pub witness: Change<'a>,
    /// A number added to the first entry of z.
    pub shift: i64,
    /// A lucky oracle: each row of G is drawn again until the number divides its product with the vector.
    pub lucky: Option<(&'a [i64], i64)>,
    /// The test is off: the matrix is zero on both sides.
    pub untested: bool,
    /// The mask y is a quarter longer, z is true and past its bound, and the verifier of this module skips the bound.
    pub long: bool,
}

fn matrix(s: &mut Stream, cheat: &Cheat) -> Vec<i16> {
    let mut g = vec![0i16; TEST.rows * DIM];
    if cheat.untested {
        return g;
    }
    for j in 0..TEST.rows {
        loop {
            let row = &mut g[j * DIM..(j + 1) * DIM];
            short::matrix_row(s, row);
            match cheat.lucky {
                Some((a, d)) if (0..DIM).map(|i| row[i] as i64 * a[i]).sum::<i64>() % d != 0 => {}
                _ => break,
            }
        }
    }
    g
}

/// The witness of an honest prover, whether or not it meets its ranges, and whether it does.
pub fn witness_of(st: &Statement, block: &Block, pre: &Pre, radius: i64) -> (Vec<Fp>, bool) {
    let (w, off) = witness(st, block, pre, radius);
    (w.to_vec(), off == 0)
}

/// Writes the bits of a group for a value, and says whether it lies in the range.
pub fn put(w: &mut [Fp], numbers: &Numbers, group: usize, value: i64) -> bool {
    let mut bits = [0u8; 33];
    let left = range::split(value, reach(numbers, group), &mut bits[..GROUPS[group]]);
    for i in 0..GROUPS[group] {
        w[bit(group) + i] = Fp::new(bits[i] as u64);
    }
    left == 0
}

/// The first entry of a group of bits.
pub fn bit(group: usize) -> usize {
    at::BITS + first_bit(group)
}

/// phi at the roots, f' and the inner product, as residues, for any residues a.
pub fn products(st: &Statement, w: &mut [Fp]) -> Fp {
    let f: Vec<Fp> = (0..DIM)
        .map(|t| {
            (0..DIM).fold(Fp::ZERO, |s, i| s + Fp::from_i64(st.rotation[t * DIM + i] as i64) * w[at::A + i])
        })
        .collect();
    let (c, phi) = (at_roots(residues(&st.c)), at_roots(f[..256].to_vec()));
    let mut inner = w[at::PAD] * f[256];
    for j in 0..128 {
        w[at::PHI + j] = (c[j] * phi[255 - j] + c[255 - j] * phi[j]) * Fp::new(256).inverse();
        inner += w[at::KAPPA + j] * w[at::PHI + j];
    }
    w[at::LAST] = f[256];
    inner
}

/// The first entry and the count of the bits of coefficient t of kappa.
pub fn bits_of(t: usize) -> (usize, usize) {
    (digits(t).0, digits(t).1)
}

/// Writes what a block holds of this kappa, and says whether it lies in range.
pub fn held(kappa: &[i32; 128], w: &mut [Fp]) -> bool {
    hold(kappa, w) == 0
}

/// The left side less the right side of constraint k on these entries, where d is each sent bit and each entry of G, and 3 d each entry of z.
pub fn miss(p: &Params, st: &Statement, w: &[Fp], k: usize, d: u8) -> Fp {
    let (su, c, g) = (setup(p), at_roots(residues(&st.c)), vec![d as i16; TEST.rows * DIM]);
    let (test, leaf, masked, later) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (z, flips) = (vec![3 * d as i64; TEST.rows], vec![d; BITS]);
    let m = Sent { root: [0; 64], test, block: [0; 64], leaf, salt: [0; 32], masked, z, later, flips };
    let mut gamma = vec![Fp::ZERO; CONSTRAINTS];
    gamma[k] = Fp::ONE;
    sum(&su, st, &c, &g, &m, &gamma).miss(&su, &placed(p, w))
}

/// The constraints from the norm to the link, and those for kappa at the roots, that the witness misses. The entry of
/// a bit may hold any residue here.
pub fn missed(p: &Params, st: &Statement, w: &[Fp]) -> Vec<usize> {
    (NORMED..TESTS).chain(HATS..DIGITS).filter(|&k| miss(p, st, w, k, 0) != Fp::ZERO).collect()
}

/// The digests of block and leaf that a cheater lists, and its plain proof for any witness, on a layout that may ask
/// for other work. It keeps the first trial within the bounds, or clamps each entry of z to at most sigma in size
/// after 40 trials. For a committed bit it sends the low bit of the witness plus that of the mask, modulo 2.
pub fn prove(p: &Params, st: &Statement, block: &Block, witness: &[Fp], cheat: &Cheat) -> (Opened, Vec<u8>) {
    let (su, mut coins) = (setup(p), argument::coins(&block.context, &block.seed));
    let (mut mask, mut w) = (committed(p, block, &mut coins), witness.to_vec());
    cheat.mask.inspect(|change| change(&mut mask));
    cheat.witness.inspect(|change| change(&mut w));
    let cap = argument::commit(&su, &block.context, &placed(p, &mask), &mut coins).1;
    let mut coins = argument::coins(&block.context, &block.seed);
    committed(p, block, &mut coins);
    let c = argument::reopen(&su, &block.context, &placed(p, &mask), &mut coins, &cap).expect("a cap");
    let m = open_leaf(p, block, &c, &mask, &w, &salt(block, st.attempt));
    let listed =
        Opened { block: m.block, leaf: leaf_digest(p, &block.context, st.attempt, &m.salt, &m.leaf) };
    let t = opening(st, &m);
    let kept = trial(st, block, &mask, &w, &t, cheat);
    (listed, conclude(&su, st, &c, &mask, &w, m, &t, kept).expect("a proof"))
}

/// The trial that such a cheater keeps.
pub(super) fn trial(
    st: &Statement,
    block: &Block,
    mask: &[Fp],
    w: &[Fp],
    t: &Transcript,
    cheat: &Cheat,
) -> Trial {
    let (rows, sigma) = (TEST.rows, TEST.sigma);
    let (mut d, rounder, mut tries) = (draws(st, block, &[0; 32]), Rounder::new(), 0);
    loop {
        let (mut y, mut z) = (vec![0i64; rows], vec![0i64; rows]);
        short::mask(&TEST, &mut d, &rounder, &mut y);
        y.iter_mut().for_each(|x| *x += if cheat.long { *x / 4 } else { 0 });
        let masked: Vec<Fp> = (0..rows).map(|j| Fp::from_i64(y[j]) - mask[at::Y + j]).collect();
        let g = matrix(&mut with_mask(t, &masked).1, cheat);
        let mut fits = true;
        for j in 0..rows {
            let v = (0..DIM).fold(Fp::ZERO, |s, i| s + Fp::from_i64(g[j * DIM + i] as i64) * w[at::A + i]);
            z[j] = (Fp::from_i64(y[j]) + v).centered();
            fits &= z[j].abs() <= 4 * sigma;
        }
        tries += 1;
        fits = fits && short::bounded(&TEST, &z) != cheat.long;
        if fits || tries == 40 {
            for j in 0..rows {
                z[j] = if fits { z[j] } else { z[j].clamp(-sigma, sigma) };
            }
            z[0] += cheat.shift;
            break Trial { g, masked, z };
        }
    }
}

/// The plain verifier on a layout, under the oracle of the cheat and with no test on the form of the statement.
pub fn verify(p: &Params, st: &Statement, proof: &[u8], cheat: &Cheat) -> Option<Opened> {
    let mut r = Reader::new(proof);
    let m = read(&st.context, &mut r);
    if !short::bounded(&TEST, &m.z) && !cheat.long {
        return None;
    }
    let (t, mut s) = with_mask(&opening(st, &m), &m.masked);
    accept(&setup(p), st, &m, t, &matrix(&mut s, cheat), &mut r)
}

/// What a tossed verifier holds in memory: the root, the coefficients of the degree test and the positions.
pub type Held<'a> = (&'a Short, &'a [Vec<Fp>], &'a [usize]);

/// Whether a proof passes where the constraints are combined under the given coefficients, and not under drawn ones.
pub fn passes_under(st: &Statement, held: Option<Held>, proof: &[u8], gamma: &[Vec<Fp>]) -> bool {
    let (p, cut) = if held.is_some() { (&TOSSED, tossed::FIRST) } else { (&PLAIN, proof.len()) };
    let (su, mut first, mut second) = (setup(p), Reader::new(&proof[..cut]), Reader::new(&proof[cut..]));
    let m = match held {
        Some((root, ..)) => {
            read_entries(p, &st.context, *root, second.fps(p.tests * p.test_length()), &mut first)
        }
        None => read(&st.context, &mut first),
    };
    let (mut t, mut s) = with_mask(&opening(st, &m), &m.masked);
    let (g, c) = (short::matrix(&TEST, &mut s), at_roots(residues(&st.c)));
    absorb_later(&mut t, &m);
    let (sums, d) = (Vec::from_iter(gamma.iter().map(|row| sum(&su, st, &c, &g, &m, row))), offsets(p, &m));
    let Some((root, tests, positions)) = held else {
        return argument::check(&su, &st.context, &m.root, &m.test, &d, &sums, t, &mut first).is_some();
    };
    let claimed = argument::check_front(&su, &d, &sums, &mut t, &mut first);
    let back = |x| argument::check_back(&su, &st.context, root, &m.test, tests, &x, positions, &mut second);
    claimed.and_then(back).is_some()
}
