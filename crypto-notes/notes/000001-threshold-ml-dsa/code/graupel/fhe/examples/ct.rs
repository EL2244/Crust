//! Runs each call that meets a share of the opening key, with the share marked secret, for the check on
//! branches, addresses and divisions. The outputs are opened at the end, which shows that the secret reached them.
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{DEGREE, LIMBS, ROW, Ring};

fn main() {
    let word = |k: usize| (k as u32).wrapping_mul(2_654_435_761) >> 5;
    let (ring, reader) = (Ring::new(), NonceReader::new());
    let residues: Vec<u32> = (0..LIMBS * DEGREE).map(|k| ct::secret(word(k + 7))).collect();
    let mut share = ring.from_residues(&residues);
    ring.scale(&mut share, &[3; LIMBS]);

    let ciphertexts: Vec<u32> = (0..2 * 2 * LIMBS * 4 * DEGREE).map(word).collect();
    for first in [false, true] {
        let fractions = ring.residue_fractions(&reader.shares(&ciphertexts, &share, first));
        ct::open_slice(&fractions);
        println!("{}", fractions.len());
    }

    let public = Vec::from_iter((0..LIMBS * DEGREE).map(word));
    let mut phase = ring.mul(&public, &ring.from_plain(&ring.plain(&share)));
    ring.add(&mut phase, &public);
    ring.subtract(&mut phase, &ring.from_integers(&[ct::secret(-5), ct::secret(1 << 40)]));
    let matrix = ring.multipliers(&[vec![vec![-384; ROW]; 4]], &[1; 4]);
    let mask = ring.multiply_columns(&matrix, &[ring.lock_coefficients(&phase)]);
    let sum = ring.combine(&[share, phase], &[[2; LIMBS], [5; LIMBS]]);
    let (fractions, residues) = (ring.fractions(&sum, 1_280), ring.residues(&sum, DEGREE));
    ct::open_slice(&mask);
    ct::open_slice(&fractions);
    ct::open_slice(&residues);
    println!("{}", mask.len() + fractions.len() + residues.len());
}
