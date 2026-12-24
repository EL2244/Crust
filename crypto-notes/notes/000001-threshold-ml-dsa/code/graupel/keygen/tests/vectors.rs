//! Known answers of the parts of key generation. tests/run.rs holds those of whole runs, and a build with no threads
//! meets one of them here too. WRITE_VECTORS=1 writes the files anew.
mod common;
#[cfg(not(any(feature = "parallel", lean)))]
#[path = "common/whole.rs"]
mod whole;

use graupel::hash::Digest;
use graupel_fhe::opening::LIMBS;
use graupel_keygen::Coordinator;
use graupel_keygen::claims::{claims, digit_sums, groups, listed};
use graupel_keygen::draws::places::{A, MAIN, PROJECTION, S};
use graupel_keygen::draws::{Streams, chain, row_errors, weights};
use graupel_keygen::engine::Plain;
use graupel_keygen::hash::{coin_stream, dealt, label, pair_key_part};
use graupel_keygen::projection::{Projection, masked, tie};
use graupel_keygen::rounds::POINT;
use graupel_keygen::upload::{adjust_digits, gamma_opened, gamma_share, joined, public_key, seeds, t_part};
use harness::seed::{Seeds, fixed};
use harness::vectors::Vectors;
use moulin_core::field::{Fp, P};
use moulin_mpc::error::Abort;
use moulin_mpc::hash::{Stream, prf};

/// Streams under a fixed key, in the form of the errors' key.
struct Key([u8; 64]);

impl Streams for Key {
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Abort> {
        Ok(prf(&self.0, moulin_mpc::labels::DRAW, &[step, &number.to_le_bytes()]))
    }
}

fn list<T: ToString>(values: impl IntoIterator<Item = T>) -> String {
    Vec::from_iter(values.into_iter().map(|x| x.to_string())).join(" ")
}

fn first(mut stream: mldsa::Stream) -> [u8; 32] {
    let mut out = [0; 32];
    stream.squeeze(&mut out);
    out
}

#[test]
fn the_parts_meet_their_vectors() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors/parts.txt");
    let mut v = Vectors::open(path, "The parts of key generation. See README.md.");
    let (sid, digest): (Digest, Digest) = (fixed("sid", 0), fixed("digest", 0));
    let (key, coin) = (Key(fixed("key", 0)), Vec::from_iter((1..=12).map(|k| Fp::from_i64(-k * k * k))));
    v.bytes(
        "task",
        &Coordinator::<Plain>::start(&common::committee(Seeds::Fixed("vectors"), 2, 3)).unwrap().1,
    );
    v.bytes("pair key part", &first(pair_key_part(&key.0[..32], 2, 1, &digest, b"low", b"high")));
    for (name, label) in [("projection", label::PROJECTION), ("claim", label::CLAIM), ("forms", label::FORMS)]
    {
        v.bytes(&format!("stream {name}"), &first(coin_stream(label, &sid, &coin, 3)));
    }
    for (name, label) in [("point", label::POINT), ("encrypt", label::ENCRYPT)] {
        v.bytes(&format!("stream {name}"), &first(dealt(label, &key.0[..32], &sid, 1, 3, &digest)));
    }

    let draws = |line: u8, number: u16, count: usize, first: usize, named: &[i128]| {
        let mut stream = key.stream(&[b'u', line], number).unwrap();
        Vec::from_iter((0..count).map(|_| chain(&mut stream, first, named)))
    };
    let masks = draws(1, 0, S.len(), weights::MASK.0, &weights::MASK.1);
    let noise = draws(2, 0, A.len(), weights::GAMMA_NOISE.0, &weights::GAMMA_NOISE.1);
    v.text("masks", &list(&masks[..4]));
    v.text("noise of gamma", &list(&noise[..4]));
    let lines = [
        ("long", 3, 0, weights::PROJECTION_LONG.0, &weights::PROJECTION_LONG.1[..]),
        ("seed", 3, 51, weights::PROJECTION_SEED.0, &weights::PROJECTION_SEED.1),
        ("tie low", 4, 0, weights::TIE_LOW.0, &weights::TIE_LOW.1),
        ("tie high", 4, 1, weights::TIE_HIGH.0, &weights::TIE_HIGH.1),
        ("m2", 5, 0, weights::M2.0, &weights::M2.1),
        ("m3", 5, 1, weights::M3.0, &weights::M3.1),
        ("of digits", 6, 0, weights::MASK.0, &weights::MASK.1),
    ];
    for (name, line, number, first, named) in lines {
        v.text(&format!("masks {name}"), &list(draws(line, number, 4, first, named)));
    }
    let errors = row_errors(&key, 5, MAIN, false).unwrap();
    v.text("errors of row 5", &list(&errors[..16]));
    v.text("errors of row 30 as a seed row", &list(row_errors(&key, 30, 8, true).unwrap().iter()));

    let (wide, all) = (Vec::from_iter(masks.iter().map(|&x| x as i64)), claims());
    let gamma = gamma_share(&masks, &noise);
    v.text("gamma share", &list(&gamma[..4]));
    v.text("gamma opened", &list(&gamma_opened(&wide)[..4]));
    v.text("claims", &list(all.iter().map(|claim| format!("{}/{}", claim.prime, claim.digits))));
    v.text("groups", &list(groups().iter().map(|[group, quarter]| format!("{group}/{quarter}"))));
    let mut digits = wide[..all[0].digits].to_vec();
    v.text("joined digits", &joined(&digits, all[0].prime).to_string());
    adjust_digits(&mut digits, &all[..1]);
    v.text("moves of the digits", &list(digits.iter().zip(&wide).map(|(new, old)| new - old)));
    let (rho, seed) = seeds(&std::array::from_fn(|k| coin[k].value()), P);
    v.bytes("rho", &rho);
    v.bytes("seed of the table", &seed);
    let t = t_part(&rho, &wide);
    v.text("part of t", &list(&t[..4]));
    v.digest("public key", &public_key(&rho, &t));

    let matrix = Projection::new(&sid, &coin);
    let projected = matrix.of_errors(&Vec::from_iter(errors.iter().map(|&e| e as i16)));
    v.text("projected errors", &list(&projected[..8]));
    v.text("raised", &list(&masked(&projected, &[7; PROJECTION]).unwrap()[..8]));
    v.text("projected tie", &list(&matrix.of_integers(&tie(&gamma, &wide))[..4]));
    let values = Vec::from_iter(wide.iter().map(|&x| Fp::from_i64(x)));
    v.text("projected values", &list(matrix.of_values(&values)[..4].iter().map(|x| x.value())));
    let weights = Vec::from_iter((0..values.len() as u64).map(|i| i * i * i % all[0].prime));
    v.text("digit sums", &list(digit_sums(all[0], &weights, &values).iter().map(|x| x.value())));
    let points = Vec::from_iter((0..LIMBS * POINT).map(|i| (i as u32).wrapping_mul(2_654_435_761) >> 5));
    v.text("listed", &list(listed(&sid, &coin, &points)));
    v.finish();
}

#[test]
#[cfg(not(any(feature = "parallel", lean)))]
fn a_run_with_no_threads_meets_its_vectors() {
    whole::on_the_plain_engine();
}
