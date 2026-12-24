//! Digests of the cheap parts on fixed inputs: the small ring, the lock, rows of a dealer and the model. The
//! file vectors/README.md defines the inputs. The digests of a whole block stand in tests/block.rs.
mod common;

use common::*;
use graupel_fhe::P4;
use graupel_fhe::lock::Lock;
use graupel_fhe::model::mix;
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, Ring};
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use harness::Vectors;
use std::array::from_fn;

fn wide(x: &[u128]) -> Vec<u8> {
    x.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn signed(x: &[i64]) -> Vec<u8> {
    x.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// A ciphertext whose halves have uniform coefficients.
fn uniform(ring: &Ring, seed: u64) -> Ciphertext {
    let (mut r, row) = (Rng(seed), small_row(RowKind::Zero, 0));
    Ciphertext { c0: ring.from_residues(&r.uniform(&row)), c1: ring.from_residues(&r.uniform(&row)) }
}

/// Both halves of each ciphertext by coefficient.
fn coefficients(ring: &Ring, cts: &[Ciphertext]) -> Vec<u8> {
    cts.iter().flat_map(|ct| [&ct.c0, &ct.c1]).flat_map(|half| bytes(&ring.residues(half, DEGREE))).collect()
}

#[test]
fn vectors() {
    let mut out =
        Vectors::open("vectors/parts.txt", "The values that tests/vectors.rs forms, as README.md says.");
    // The certificate's floating-point steps on fixed inputs: an embedding, a division and a read-out, bit for bit.
    let probe = graupel_fhe::certificate_probe();
    out.digest("certificate steps", &Vec::from_iter(probe.iter().flat_map(|x| x.to_bits().to_le_bytes())));
    let (secrets, ring) = (Secrets::draw(5), Ring::new());
    let rows = [vec![small_row(RowKind::SigningKey, 0)], lock_rows(), main_rows()].concat();
    let shape = |row: &Row| format!("{} {} {:?};", row.kind.label(), row.number, row.primes);
    out.digest("shapes", rows.iter().map(shape).collect::<String>().as_bytes());

    let (mut a, b) = (uniform(&ring, 11), uniform(&ring, 12));
    out.digest("evaluation form", &bytes(&ring.plain(&a.c0)));
    out.digest(
        "integers",
        &bytes(&ring.residues(&ring.from_integers(&Rng(13).small(1_000, 1 << 61)), DEGREE)),
    );
    out.digest("product", &bytes(&ring.residues(&ring.mul(&a.c0, &b.c0), DEGREE)));
    let sum = ring.combine(&[a.c0.clone(), b.c0.clone()], &[[3; LIMBS], [1 << 27; LIMBS]]);
    out.digest("combination", &bytes(&ring.residues(&sum, DEGREE)));
    out.digest("fractions", &wide(&ring.fractions(&a.c0, 1_280)));
    assert_eq!(ring.fractions(&a.c0, 1_280), ring.residue_fractions(&ring.residues(&a.c0, 1_280)));
    out.text("scaled", &format!("{:?}", ring.scaled(123_456_789_012, P4)));
    ring.add_constant(&mut a, 123_456_789_012, P4);
    out.digest("constant", &coefficients(&ring, &[a.clone()]));
    out.digest("times polynomial", &coefficients(&ring, &[ring.times_x(&from_fn(|i| i as i64 % 3 - 1), &a)]));

    let mut r = Rng(14);
    let lock = Lock::load(&mut |row| Some(secrets.lock_row(row, &mut r))).unwrap();
    out.digest("lock row 7", &bytes(&secrets.lock_row(&lock_rows()[7], &mut Rng(15))[0]));
    let products = lock.products(&a, &b, true);
    out.digest("lock products", &coefficients(&ring, &products));
    let read = Vec::from_iter(products.iter().map(|ct| ring.lock_coefficients(&secrets.phase(&ring, ct))));
    out.digest("lock coefficients", &Vec::from_iter(read.iter().flat_map(|x| bytes(x))));
    let mut r = Rng(16);
    let matrix = Vec::from_iter((0..2).map(|_| Vec::from_iter((0..20).map(|_| r.small(256, 384)))));
    let scale = Vec::from_iter((0..20).map(|column| 769u64.pow(column / 4 % 4)));
    out.digest("lock mask", &wide(&ring.multiply_columns(&ring.multipliers(&matrix, &scale), &read)));

    let dealer = secrets.dealer();
    for kind in [RowKind::ToOpening, RowKind::InvertZeta5, RowKind::ConjugateKey, RowKind::Gamma] {
        let row = rows.iter().rfind(|row| row.kind == kind).unwrap();
        out.digest(kind.label(), &bytes(&dealer.stored(row, &Rng(17).uniform(row), &Secrets::small(row))));
    }

    let mut r = Rng(18);
    out.digest("mixer", &signed(&mix(&from_fn(|_| r.small(5_120, 1_000))).concat()));
    let (model, vectors) = (secrets.model(), Rng(19).vectors());
    out.digest("residues", &bytes(&model.residues(&vectors).concat()));
    let block = model.block(&vectors);
    for (k, attempt) in block.iter().enumerate() {
        out.digest(&format!("nonce {k}"), &signed(&attempt.x));
    }
    out.text("masked exponentials", &format!("{:?}", block.each_ref().map(|a| a.masked_exponential)));
    out.text("cells", &format!("{:?}", block.each_ref().map(|a| a.cell)));
    out.finish();
}
