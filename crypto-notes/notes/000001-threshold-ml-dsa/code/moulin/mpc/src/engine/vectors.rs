//! Known answers of the engine's functions, which vectors/engine.txt holds. A long value is given by its
//! length and SHA3-256 hash. Inputs come from the tape of a name, SHAKE256 of a zero byte, "moulin vectors "
//! and the name. tests/vectors.rs compares them with the file, and WRITE_VECTORS=1 writes it afresh.
use core::fmt::{Display, Write};

use num_bigint::BigInt;
use sha3::{Digest, Sha3_256};

use super::multiply::{Pairs, decode, top_bits};
use super::openings;
use super::params::*;
use super::project::{self, Links, Projector, SPANS};
use super::relations::{Challenge, cut, cut_form, split, uncut};
use super::sample::{self, Draws, big, interval, near, residues_of, small, uniform};
use crate::crs::Crs;
use crate::field::Fp;
use crate::hash::{Stream, Uniform, shake};
use crate::layout::Layout;
use crate::ring::{BASE, ESCROW, FIELD, I192, Modulus, N, PRIMES, Residues, from_slots, slots};
use crate::toss::Coin;
use crate::wire::write_values;

/// Lower-case hexadecimal digits of bytes.
fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        write!(out, "{byte:02x}").unwrap();
    }
    out
}

fn tape(name: &str) -> Stream {
    shake(136, &[&[0], b"moulin vectors ", name.as_bytes()])
}

/// The low bits of 8 bytes a value.
fn unsigned(name: &str, bits: u32, count: usize) -> Vec<u64> {
    let mut tape = tape(name);
    (0..count).map(|_| u64::from_le_bytes(tape.bytes()) & (u64::MAX >> (64 - bits))).collect()
}

/// Integers in [-2^bits, 2^bits).
fn short(name: &str, bits: u32, count: usize) -> Vec<i64> {
    unsigned(name, bits + 1, count).iter().map(|&x| x as i64 - (1 << bits)).collect()
}

fn residues(name: &str, modulus: Modulus) -> Residues {
    let (mut tape, mut x) = (tape(name), Residues::zero(modulus, N));
    for g in modulus.first()..modulus.end() {
        x.row_mut(g).iter_mut().for_each(|x| *x = PRIMES[g].draw(&mut tape));
    }
    x
}

fn words(values: &[i64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn triples(values: impl Iterator<Item = I192>) -> Vec<u8> {
    values.flat_map(|x| x.0).flat_map(u64::to_le_bytes).collect()
}

fn decimal(x: &I192) -> BigInt {
    BigInt::from_signed_bytes_le(&triples([*x].into_iter()))
}

#[derive(Default)]
struct Lines(String);

impl Lines {
    fn long(&mut self, name: &str, bytes: &[u8]) {
        writeln!(self.0, "{name}: {} {}", bytes.len(), hex(&Sha3_256::digest(bytes))).unwrap();
    }

    fn numbers<T: Display>(&mut self, name: &str, numbers: impl Iterator<Item = T>) {
        writeln!(self.0, "{name}: {}", numbers.map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    }
}

fn ring(out: &mut Lines) {
    out.long("slots", &write_values(&slots(&short("element", 50, N))));
    out.long("unslot", &words(&from_slots(&tape("weights").uniform::<Fp>(N))));
    let (q, qk, q0) = (residues("x", Modulus::Q1), residues("x", Modulus::Q2), residues("x", Modulus::Q3));
    for b in [2, 128].map(product_bits) {
        out.long(
            &format!("top bits {b}"),
            &words(&Vec::from_iter((0..N).map(|i| top_bits(q.lift(i), b) as i64))),
        );
    }
    out.long("decode", &write_values(&decode(3, &unsigned("sums", product_bits(3), N))));
    for k in [KEY_CUT, KEY_MASK_CUT] {
        out.long(&format!("cut {k}"), &cut(&qk, k));
        out.long(&format!("uncut {k}"), &uncut(k, cut_form(k), &cut(&qk, k)).write());
    }
    let near_gap = short("ko high", 44, N).into_iter().zip(short("ko low", 58, N));
    let near_gap = Vec::from_iter(near_gap.map(|(high, low)| UPSILON.mul_i64(high).low_i128() + low as i128));
    out.long(
        "over upsilon",
        &words(&split(&Residues::of_wide(Modulus::Q2, &near_gap), UPSILON, THETA, THETA).0),
    );
    out.long("over theta", &words(&split(&q0, THETA, THETA, THETA).0));
    let targets = tape("y").uniform::<Fp>(N);
    out.long("near", &triples((0..N).map(|i| near(q.centred(i), targets[i]))));
}

fn reference_string(out: &mut Lines, crs: &Crs, seed: [u8; 64]) {
    for (name, x) in
        [("ct 0", crs.a(0)), ("ct 23", crs.a(23)), ("ka", &crs.ka), ("ca", &crs.ca), ("cb", &crs.cb)]
    {
        out.long(&format!("crs {name}"), &x.write());
    }
    for (name, x) in [
        ("cm", &crs.cm),
        ("ae", &crs.ae),
        ("w 2", crs.escrow(Some(seed), 2)),
        ("w 2 keygen", crs.escrow(None, 2)),
    ] {
        out.long(&format!("crs {name}"), &x.write());
    }
}

fn pairs(out: &mut Lines, crs: &Crs) {
    let (sk, lk, ms) = (short("sk", 5, N), short("lk", 43, N), short("omega", 44, N));
    let (ct, zeros) =
        (Vec::from_iter((0..24).map(|k| residues(&format!("ct {k}"), Modulus::Q1))), vec![0; 24 * N]);
    for (pair, place) in [([1, 5], 1), ([1, 5], 0), ([23, 23], 1), ([23, 23], 0)] {
        let w = Vec::from_iter((0..N).map(|i| if place == 0 { ms[i] } else { 0 } - lk[i]));
        let product = Pairs::new(place, &sk, &w).product(crs, &ct, &zeros, pair).0;
        out.long(&format!("pair {} {} at place {place}", pair[0], pair[1]), &product.write());
    }
    let phases = [short("phase 0", 48, N), short("phase 1", 48, N)].concat();
    let own = Pairs::new(1, &sk, &lk).product(crs, &ct, &phases, [0, 1]).1;
    out.long("own product", &triples(own.iter().map(|&x| I192::from_i128(x))));
}

fn tosses(out: &mut Lines) {
    let toss = |number| Coin::on(tape("rid").bytes(), number, tape("sum").bytes());
    let ym = Vec::from_iter((0..3).flat_map(|i| short(&format!("ym {}", i + 1), [59, 15, 15][i], ROWS)));
    let lists = [short("v 1", 48, 2 * N), short("v 2", 5, 4 * N), short("v 3", 5, 44 * ESCROW)];
    let mut projections = Vec::from_iter(ym.iter().map(|&x| x as i128));
    for i in 0..3 {
        let mut projector = Projector::new(&toss(1), i);
        projector.add(&lists[i]);
        projector.finish(&mut projections[ROWS * i..ROWS * (i + 1)]);
    }
    let fields = project::write(&projections).unwrap();
    (0..3).for_each(|i| out.long(&format!("projection {}", i + 1), &fields[i]));
    let mut links = Links::new(toss(1), projections, 1).unwrap();
    links.weigh(&toss(2));
    for i in 0..3 {
        let mut pass = links.pass(i, 1);
        pass.add(0, &Residues::of(Modulus::Q1, &ym), ROWS * i);
        for span in 0..lists[i].len() / SPANS[i] {
            pass.next_span();
            pass.add_integers(0, &lists[i], SPANS[i] * span);
        }
        let claims = pass.finish().remove(0);
        for c in 0..LINKS_EACH {
            out.long(
                &format!("link {}", LINKS_EACH * i + c),
                &claims.slice(claims.modulus, BASE * c, BASE).write(),
            );
        }
    }
    let (ch, one) = (Challenge::new(&toss(3)), Vec::from_iter((0..BASE).map(|i| (i == 0) as i64)));
    out.numbers("challenge", ch.times(&one, BASE).iter());
    out.long("challenge times v 1", &words(&ch.times(&lists[0], N)));
}

fn draws(out: &mut Lines) {
    let draws = Draws::fresh(tape("draw"));
    out.numbers("draw small", small(&draws, "x", 0, 16).iter());
    let [ym1, ym2, ym3] = PROJECTION_MASKS;
    for (name, chain) in
        [("nz", NOISE), ("ym 1", ym1), ("ym 2", ym2), ("ym 3", ym3), ("kd", KEY), ("dr", KEY_MASK)]
    {
        out.numbers(&format!("draw {name}"), big(&draws, "x", 1, chain, 5).iter().map(decimal));
    }
    for (name, chain) in [("masks", MASK), ("wide", WIDE), ("lg", OPENING_TAIL)] {
        out.numbers(&format!("draw {name}"), big(&draws, "x", 1, chain, 5).iter().map(decimal));
    }
    let (pm, (mod_q, mod_p)) =
        (big(&draws, "x", 2, PRODUCT_MASK, N), residues_of(&draws, "x", 2, PRODUCT_MASK, N));
    assert!((0..N).all(|i| mod_q.centred(i) == pm[i] && mod_p[i] == FIELD.of_big(pm[i])));
    out.long("draw pm", &triples(pm.iter().copied()));
    out.numbers("draw key interval", interval(&draws, "x", 4, KEY_INTERVAL, 9).iter().map(decimal));
    out.numbers("draw lane interval", interval(&draws, "x", 5, OPENING_INTERVAL, 9).iter().map(decimal));
    out.long("draw uniform", &write_values(&uniform(&draws, "x", 6, N)));
    out.long("draw residues", &sample::residues(&draws, "x", 8, Modulus::Q1, N).write());
    out.numbers("draw lm", openings::masks(&draws).1.iter().map(decimal));
}

/// The lines of vectors/engine.txt.
pub fn engine_vectors() -> String {
    let (mut out, mut crs, seed, layout) =
        (Lines::default(), Crs::new(), tape("string").bytes(), Layout::new(24, &[], &[], 3, 0));
    crs.expand_for(None, &[1, 2], &layout);
    crs.expand_for(Some(seed), &[2], &layout);
    ring(&mut out);
    reference_string(&mut out, &crs, seed);
    pairs(&mut out, &crs);
    tosses(&mut out);
    draws(&mut out);
    out.0
}

/// Three lines for each named layout: its counts, its pairs and its opened products.
pub fn layout_vectors(layouts: &[(String, Layout)]) -> String {
    let mut out = Lines::default();
    for (name, layout) in layouts {
        let counts = [layout.ciphertexts(), layout.pairs(), layout.shown_count()];
        out.numbers(&format!("layout {name} counts"), counts.iter());
        out.numbers(&format!("layout {name} pairs"), (0..layout.pairs()).flat_map(|p| layout.pair(p)));
        let opened = layout.shown_ranges().iter().flat_map(|range| [range.start as i64, range.end as i64]);
        out.long(&format!("layout {name} opened"), &words(&Vec::from_iter(opened)));
    }
    out.0
}
