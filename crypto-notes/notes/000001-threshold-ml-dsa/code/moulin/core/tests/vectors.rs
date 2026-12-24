//! Test vectors. pick.txt comes from a second program (vectors/make.py). core.txt pins this crate's own outputs, so that
//! builds by other compilers can be compared.
use harness::vectors::Vectors;
use moulin_core::field::{F3, F4, F8, Fp, Fq, Scalar, weigh};
use moulin_core::fips::{LEN_K, Matrix, ball};
use moulin_core::gauss::key::DrawKey;
use moulin_core::gauss::scan::SmallScan;
use moulin_core::gauss::widths::WIDE_MASK;
use moulin_core::hash::{Four, Stream, draws_into, g, hash, hash_long, prf, seeded, shake};
use moulin_core::pack::{Vector, write_values};
use moulin_core::params::{FIPS_LARGE_NARROW, FIPS_SMALL_NARROW, PARAM_SETS};
use moulin_core::pick::{OffsetTable, RANKED, pick, scores, self_product};
use moulin_core::shamir::{Fit, symbols};
use moulin_core::statistic::Gram;
use moulin_core::{dist, gauss, hadamard, lift, ntt, statistic};

/// One line of pick.txt, from A, w and mu that follow from its number.
fn pick_line(i: u8, margin: i32) -> String {
    let tagged = |name: &str| shake(136, &[b"moulin-core/test/pick/", name.as_bytes(), &[i]]);
    let mut bytes = tagged("w");
    let w = Vec::from_iter((0..LEN_K).map(|_| u16::from_le_bytes(bytes.bytes()) & 0x3fff));
    let table = OffsetTable::new(&Matrix::expand(&tagged("rho").bytes()));
    let mut order = Vec::from_iter(scores(&table, margin, &w).into_iter().zip(0..));
    order.sort();
    let top = Vec::from_iter(order[..RANKED].iter().map(|(score, k)| format!("{k}:{score}"))).join(" ");
    let picked = pick(&table, margin, &tagged("mu").bytes(), &w).map_or("none".into(), |pick| {
        let rank = order.iter().position(|&(_, k)| k == pick.offset).unwrap();
        let sum: i64 = pick.cc[1..128].iter().map(|x| x * x).sum();
        let mut encoded = Vec::new();
        Vector::integers(LEN_K, 4).write(&mut encoded, pick.w1.iter().map(|&x| x as u64));
        let w1 = harness::hex(&shake(136, &[&encoded]).bytes::<16>());
        format!("{rank} {} sum {sum} w1 {w1} ctilde {}", pick.offset, harness::hex(&pick.ctilde))
    });
    format!("vector {i} margin {margin} top {top} pick {picked}")
}

#[test]
fn the_pick_meets_the_vectors_of_a_second_program() {
    let lines = Vec::from_iter(include_str!("../vectors/pick.txt").lines());
    assert_eq!(lines.len(), 48);
    for (i, line) in (0..).zip(&lines) {
        assert_eq!(pick_line(i, line.split(' ').nth(3).unwrap().parse().unwrap()), *line);
    }
    // Control: another margin moves the scores.
    assert_ne!(pick_line(0, 121)[20..], lines[0][20..]);
}

fn stream(name: &str) -> Stream {
    g("core/test", &[name.as_bytes()])
}

fn words(values: impl IntoIterator<Item = i128>) -> Vec<u8> {
    values.into_iter().flat_map(i128::to_le_bytes).collect()
}

#[test]
fn the_crate_gives_its_pinned_vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/core.txt");
    let mut out =
        Vectors::open(path, "Outputs of moulin-core on fixed inputs. Long values stand by their digests.");
    let long = stream("long").bytes::<2_000>();
    out.bytes("hash", &hash("core/test", &[b"a", &long]));
    out.bytes("hash_long", &hash_long("core/test", &long));
    out.bytes("prf", &prf(&[7; 64], "core/test", &[b"a", &long]).bytes::<32>());
    out.bytes("seeded", &seeded(&[1; 64], &[], 3).bytes::<32>());
    let (p, q) = (stream("p").values::<Fp>(dist::BLOCK), stream("q").values::<Fq>(3_000));
    let mut sums = vec![Fp::ONE; 1_000];
    draws_into(
        vec![stream("a"), stream("b"), stream("c")],
        500,
        &mut sums,
        &[0, 0, 500],
        &[true, false, true],
    );
    out.digest("draws_into", &write_values(&sums));
    out.digest("values mod q", &write_values(&q));
    let squares = Vec::from_iter(p[..999].iter().map(|&x| x * x));
    out.digest("inverse roots", &write_values(&Fp::inverse_roots(&[&squares, &p[..99]].concat())));
    let cubic = (1..300).fold(F3::at(&p, 0), |x, i| x * F3::at(&p, i) + F3::Y);
    let quartic = weigh(F4::at(&p, 0), &p[..1_000], &p[1_000..1_300]);
    let octic = weigh(F8(core::array::from_fn(|i| q[i])), &q[..700], &q[700..800]);
    out.bytes(
        "extensions",
        &[write_values(&cubic.0), write_values(&quartic.0), write_values(&octic.0)].concat(),
    );
    let (mut slots, mut mixed) = (p[..dist::COORDINATES].to_vec(), p.to_vec());
    ntt::forward_each(&mut slots);
    hadamard::on_blocks(&mut mixed);
    out.digest("ntt", &write_values(&slots));
    out.digest("hadamard", &write_values(&mixed));
    let key = DrawKey::fresh(stream("key"));
    out.digest("wide masks", &words(gauss::wide(&key, "wide", 0, WIDE_MASK, 1_301).iter().copied()));
    let mut scan = SmallScan::new(Four::new(core::array::from_fn(|j| key.stream("small", j as u16))));
    out.digest("small draws", &words((0..500).flat_map(|_| scan.next()).map(i128::from)));
    let c = ball(&stream("c").bytes());
    for (number, params) in PARAM_SETS.iter().chain(&[FIPS_SMALL_NARROW, FIPS_LARGE_NARROW]).enumerate() {
        let streams = core::array::from_fn(|j| gauss::stream(&key, "dither", number, j));
        let dithers = gauss::sample(streams, params.dithers[0], 1_280);
        let lifted =
            (0..1_280).map(|g| lift::round_to_q(p[g] * Fp::reduce(params.lift(g)), dithers[g].into()));
        let lifted = Vec::from_iter(lifted);
        out.digest(&format!("set {} lift", params.id), &write_values(&lifted));
        out.digest(
            &format!("set {} phases", params.id),
            &words(lifted.iter().map(|&w| lift::phase(w).into())),
        );
        for (form, name) in [(Gram::Scaled, "factors"), (Gram::ScaleFree, "scale-free factors")] {
            let factors = statistic::factors_on(form, params, &c, &self_product(&c), &slots);
            out.digest(&format!("set {} {name}", params.id), &write_values(&factors));
        }
        let cells = p[..200].iter().flat_map(|&v| statistic::admitted(params, v)).map(u8::from);
        out.digest(&format!("set {} cells", params.id), &Vec::from_iter(cells));
    }
    let parties = [2, 3, 5, 7, 11, 128];
    let rows = symbols(&p[..1_000], &parties, 2);
    out.digest("symbols", &write_values(&rows));
    assert_eq!(Fit::coefficients(&parties, 2).open(&rows).unwrap()[..1_000], p[..1_000]);
    out.digest("values at zero", &write_values(&Fit::at_zero(&parties, 2).open(&rows).unwrap()));
    out.digest("A y", &write_values(&Matrix::expand(&[5; 32]).apply(&q[..1_280])));
    out.text("dot", &<Fp as Scalar>::dot(&p[..5_000], &p[5_000..]).value().to_string());
    out.finish();
}

#[test]
fn a_call_that_appends_keeps_what_the_list_holds() {
    let (values, mut bytes) = (Vec::from_iter((1..=9).map(Fp::from_i64)), vec![7; 3]);
    Vector::of::<Fp>(9).write_values(&mut bytes, &values);
    assert_eq!(bytes, [&[7; 3], &write_values(&values)[..]].concat());
}
