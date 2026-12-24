//! Cheating provers for tests. Under the feature an honest proof sends the same bytes and fills Proof::seen.
use super::*;

/// Both parts of the rotation.
pub fn parts(st: &Statement) -> [Vec<i16>; 2] {
    split(st)
}

/// A proof on chosen values, which keeps its first trial. The mask y takes this share of its width, in quarters, and
/// the number is added to the first entry of z.
#[allow(clippy::too_many_arguments)]
pub fn prove_on(
    st: &Statement,
    places: &Places,
    own: &[i32],
    block: &Block,
    mut w: Witness,
    [quarters, shift]: [i64; 2],
    to: &[[usize; 2]],
    towards: &[Toward],
) -> Proof {
    let (split, mut b) = (split(st), begin(st, places, own, block, &w.values, &[1; 32], to.len()));
    let (mut z, mut v) = (vec![0; ROWS], vec![0; ROWS]);
    short::mask(&TEST, &mut b.d, &Rounder::new(), &mut z);
    z.iter_mut().for_each(|y| *y = *y * quarters / 4);
    (0..ROWS).for_each(|j| w.values[at::Y + j] = residue(z[j]));
    w.values[at::SIGN] = Fp::ONE;
    let er = b.of_call.chain("first", 0, ERROR, 66);
    let sent = samples::commit(&b.held[at::Y..at::TOP], &w.values[at::Y..at::TOP], &er);
    let g = signed::matrix(&mut matrix_stream(&b.opened, &packed(&sent.samples)));
    signed::times(&g, &w.x, &mut v);
    (0..ROWS).for_each(|j| z[j] += v[j]);
    z[0] += shift;
    let kept = Kept { sent, g, z, trial: 0 };
    let (listed, after) = list(st, &split, places.prover, own, &[], to.len(), b, &w, &kept);
    finish(st, &split, listed, after, to, towards, 0)
}

/// The first 99 entries of G, pd with the top coefficient of each weight, and the last lane of the column test.
pub fn hashed(st: &Statement, parts: [&[u8]; 7], parties: [usize; 2]) -> [Vec<u64>; 3] {
    let g = signed::matrix(&mut matrix_stream(&opening(b"glaze-samples/matrix", st, parts[0]), parts[1]));
    let (pd, chi) = weights(st, [parts[0], parts[1], parts[2]], parts[3]);
    let lanes = lanes(parts[4].try_into().expect("64 bytes"), parties, parts[5], parts[6], 25);
    let both = pd.iter().map(|&x| x as u64).chain(chi.iter().map(|x| x.0[4].value()));
    [
        g[..99].iter().map(|&x| x as u64).collect(),
        both.collect(),
        lanes[4].iter().map(|x| x.value()).collect(),
    ]
}

/// The count of trials of an honest prover.
pub fn count_trials(w: &mut Witness, seed: &[u8]) -> Result<usize, Fail> {
    let (opened, d) =
        (Xof::labelled(b"glaze-samples/test").with(seed), Draw::new("glaze-samples/test", &[seed]));
    let zeros = |n| Secret::new(vec![I192::ZERO; n]);
    let label = Label { setup: [0; 64], prover: 0, run: [0; 64], using: Use::Setup };
    let mut b = Begun {
        vectors: Vectors::new(&label, 1, 0, 0),
        held: zeros(at::TOP),
        first: Sent { samples: zeros(0), rests: zeros(0) },
        salt: Zeroizing::new([0; SALT]),
        of_call: Draws::new(&[1; 64], &[2; 64]),
        d,
        opened,
    };
    Ok(trials(&mut b, w)?.trial + 1)
}
