//! Cheating provers and weakened verifiers for tests. The feature adds this module and changes no step of an honest call.
use super::*;

/// A change to the values at all places.
pub type Change<'a> = Option<&'a dyn Fn(&mut [Fp])>;

/// What a test changes.
#[derive(Default)]
pub struct Cheat<'a> {
    /// The values to which the block commits.
    pub mask: Change<'a>,
    /// The witness, after it is made.
    pub witness: Change<'a>,
    /// A number added to one entry of z.
    pub shift: i64,
    /// The place of that entry.
    pub row: usize,
    /// A lucky oracle: each row of G is drawn again until the number divides its product with the vector.
    pub lucky: Option<(&'a [i64], i64)>,
    /// The test is off: the matrix is zero on both sides.
    pub untested: bool,
    /// The mask y is a quarter longer, z is true and past its bound, and the verifier of this module skips the bound.
    pub long: bool,
}

fn matrix(l: &Layout, s: &mut Stream, cheat: &Cheat) -> Vec<i16> {
    let mut g = vec![0i16; l.test.rows * DIM];
    if cheat.untested {
        return g;
    }
    for j in 0..l.test.rows {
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
        w[bit(&numbers.layout, group) + i] = Fp::new(bits[i] as u64);
    }
    left == 0
}

/// The place of the first bit of a group.
pub fn bit(l: &Layout, group: usize) -> usize {
    bits_at(l) + first_bit(group)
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

/// The constraints, other than those of the test and those on committed bits, that the witness misses. A place of a
/// bit may hold any residue here.
pub fn missed(st: &Statement, w: &[Fp]) -> Vec<usize> {
    let l = &st.numbers.layout;
    let (su, c, g) = (setup(l), at_roots(residues(&st.c)), vec![0i16; l.test.rows * DIM]);
    let (test, leaf, masked, later) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let m = Sent {
        root: [0; 64],
        test,
        block: [0; 64],
        leaf,
        salt: [0; 32],
        masked,
        z: vec![0; l.test.rows],
        later,
        flips: vec![0; BITS],
    };
    let mut out = Vec::new();
    for k in BITS..TESTS {
        let mut gamma = vec![Fp::ZERO; constraints(l)];
        gamma[k] = Fp::ONE;
        if sum(&su, st, &c, &g, &m, &gamma).miss(&su, w) != Fp::ZERO {
            out.push(k - BITS);
        }
    }
    out
}

/// The digests of block and leaf that a cheater lists, and its proof for any witness. It keeps the first
/// trial within the bounds, or clamps each entry of z to at most sigma in size after 40 trials. At a bit's
/// place it sends the low bit of the witness plus that of the mask, modulo 2, also where these are no bits.
pub fn prove(st: &Statement, block: &Block, witness: &[Fp], cheat: &Cheat) -> (Opened, Vec<u8>) {
    let l = &block.layout;
    let (su, mut coins) = (setup(l), argument::coins(&block.context, &block.seed));
    let (mut mask, mut w) = (committed(block, &mut coins), witness.to_vec());
    if let Some(change) = cheat.mask {
        change(&mut mask);
    }
    if let Some(change) = cheat.witness {
        change(&mut w);
    }
    let cap = argument::commit(&su, &block.context, &mask, &mut coins).1;
    let mut coins = argument::coins(&block.context, &block.seed);
    committed(block, &mut coins);
    let c = argument::reopen(&su, &block.context, &mask, &mut coins, &cap).expect("a cap");
    let m = open_leaf(block, &c, &mask, &w, &salt(block, st.attempt));
    let listed =
        Opened { block: m.block, leaf: leaf_digest(l, &block.context, st.attempt, &m.salt, &m.leaf) };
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
    let (l, rows, sigma) = (&block.layout, block.layout.test.rows, block.layout.test.sigma);
    let (mut d, rounder, mut tries) = (draws(st, block, &[0; 32]), Rounder::new(), 0);
    loop {
        let (mut y, mut z) = (vec![0i64; rows], vec![0i64; rows]);
        short::mask(&l.test, &mut d, &rounder, &mut y);
        y.iter_mut().for_each(|x| *x += if cheat.long { *x / 4 } else { 0 });
        let masked: Vec<Fp> = (0..rows).map(|j| Fp::from_i64(y[j]) - mask[at::Y + j]).collect();
        let g = matrix(l, &mut with_mask(t, &masked).1, cheat);
        let mut fits = true;
        for j in 0..rows {
            let v = (0..DIM).fold(Fp::ZERO, |s, i| s + Fp::from_i64(g[j * DIM + i] as i64) * w[at::A + i]);
            z[j] = (Fp::from_i64(y[j]) + v).centered();
            fits &= z[j].abs() <= 4 * sigma;
        }
        tries += 1;
        fits = fits && short::bounded(&l.test, &z) != cheat.long;
        if fits || tries == 40 {
            for j in 0..rows {
                z[j] = if fits { z[j] } else { z[j].clamp(-sigma, sigma) };
            }
            z[cheat.row] += cheat.shift;
            break Trial { g, masked, z };
        }
    }
}

/// The verifier, under the oracle of the cheat and with no test on the form of the statement.
pub fn verify(st: &Statement, proof: &[u8], cheat: &Cheat) -> Option<Opened> {
    let (l, mut r) = (&st.numbers.layout, Reader::new(proof));
    let m = read(l, &st.context, &mut r);
    if !short::bounded(&l.test, &m.z) && !cheat.long {
        return None;
    }
    let (t, mut s) = with_mask(&opening(st, &m), &m.masked);
    accept(st, &m, t, &matrix(l, &mut s, cheat), &mut r)
}
