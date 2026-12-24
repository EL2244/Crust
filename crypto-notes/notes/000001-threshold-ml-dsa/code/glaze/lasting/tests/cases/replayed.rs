//! The transcript of a proof, formed again from the text.
use crate::world::{World, f, places, world};
use glaze::draw::Draw;
use glaze_joined::form::NARROW;
use glaze_lasting::relation::lab::{Held, passes_under};
use glaze_lasting::relation::{self, CONSTRAINTS, PLAIN, Statement, TOSSED, tossed};
use glaze_lasting::short;
use glaze_proof::Fp;
use glaze_proof::hash::{Transcript, sample_rows};
use mldsa::keccak::Xof;

/// Numbers of so many bits from a string, lowest bit first.
struct Bits<'a>(&'a [u8], usize);

impl Bits<'_> {
    fn take(&mut self, bits: usize, count: usize) -> Vec<u64> {
        let bit = |x: usize| (self.0[x / 8] >> (x % 8) & 1) as u64;
        let out = (0..count).map(|i| (0..bits).fold(0, |v, e| v | bit(self.1 + bits * i + e) << e)).collect();
        self.1 += bits * count;
        out
    }

    fn fps(&mut self, count: usize) -> Vec<Fp> {
        self.take(44, count).into_iter().map(Fp::new).collect()
    }

    fn bytes(&mut self, count: usize) -> Vec<u8> {
        self.take(8, count).into_iter().map(|x| x as u8).collect()
    }
}

/// Salt, leaf, transcript and trials, formed again from the text. It gives the count of trials, and the coefficients
/// of the combinations before and after z, the later entries and the bits enter the transcript.
fn replayed(
    w: &World,
    [block, leaf_digest, fresh]: [&[u8]; 3],
    r: &mut Bits,
    degree: usize,
) -> (usize, [Vec<Vec<Fp>>; 2]) {
    let (test, attempt) = (NARROW.test, w.attempt.to_le_bytes());
    let (leaf, salt, masked) = (r.fps(264), r.bytes(32), r.fps(70));
    let z: Vec<i64> = r.take(26, 70).iter().map(|&x| x as i64 - (1 << 25)).collect();
    let (later, flips) = (r.fps(133), Vec::from_iter(r.take(1, 215).iter().map(|&x| x as u8)));
    let strings = |label: &[u8], parts: &[&[u8]]| {
        let mut x = Xof::labelled(label);
        parts.iter().for_each(|p| x.absorb_string(p));
        x
    };
    assert_eq!(strings(b"glaze-lasting/leaf-salt", &[&w.context, &w.seed, &attempt]).digest32()[..], salt);
    let elements = Vec::from_iter(leaf.iter().flat_map(|x| x.to_bytes()));
    let x = strings(b"glaze-lasting/leaf", &[&w.context]).with(&attempt).with(&salt).with(&elements);
    assert_eq!(x.digest64()[..48], leaf_digest[..48]);
    let t = w.opening(block, &leaf, &salt);
    let moved = |masked: &[Fp], y: &[i64]| {
        let (mut t, mut z) = (t.clone(), vec![0; 70]);
        t.absorb_fps(b"masked y", masked);
        short::respond(&short::matrix(&test, &mut t.stream(b"matrix")), &w.pre.a, y, &mut z);
        (t, z)
    };
    // The kept y is z less G a, which gives the mask. The first trial that the rule keeps is the one that was sent.
    let (mut after, product) = moved(&masked, &[0; 70]);
    let mask = Vec::from_iter((0..70).map(|j| f(z[j] - product[j]) - masked[j]));
    let mut d = Draw::new("glaze-lasting/trials", &[&w.context, &attempt, &w.seed, fresh]);
    let (rounder, mut y) = (glaze::normal::Rounder::new(), vec![0; 70]);
    let kept = |_: &usize| {
        short::mask(&test, &mut d, &rounder, &mut y);
        let tried = moved(&Vec::from_iter((0..70).map(|j| f(y[j]) - mask[j])), &y).1;
        let kept = short::keep(&test, &mut d, &y, &tried);
        assert_eq!(kept, tried == z);
        kept
    };
    let trials = (1..200).find(kept).expect("a trial is kept");
    let rows = |t: &Transcript| sample_rows(&mut t.stream(b"combinations"), 5, CONSTRAINTS);
    let early = rows(&after);
    after.absorb_fps(b"z", &Vec::from_iter(z.iter().map(|&x| f(x))));
    after.absorb_fps(b"later", &later);
    after.absorb(b"bits", &flips);
    let due = rows(&after);
    // The work on the points reads all that came before.
    (0..5).for_each(|_| after.absorb_fps(b"polynomial", &r.fps(degree)));
    let (mut digest, mut first) = ([0; 64], [0; 1]);
    after.stream(b"work").squeeze(&mut digest);
    let counter = r.take(32, 1)[0].to_le_bytes();
    Xof::labelled(b"glaze-joined/points").with(&digest).with(&counter).finish().squeeze(&mut first);
    assert_eq!(first[0], 0);
    (trials, [early, due])
}

/// A proof passes under the coefficients of the text, and neither under earlier ones nor with one row for two.
fn combined(st: &Statement, held: Option<Held>, proof: &[u8], [early, mut due]: [Vec<Vec<Fp>>; 2]) {
    assert!(passes_under(st, held, proof, &due) && !passes_under(st, held, proof, &early));
    due[4] = due[3].clone();
    assert!(!passes_under(st, held, proof, &due));
}

/// A trial is kept with chance 1 in 7.3.
#[test]
fn transcript_trials_and_coefficients_are_those_of_the_text() {
    let (w, mut trials) = (world(3), 0);
    let (st, b, gamma) = (w.statement(), w.block(), w.gamma(0));
    let leaf = |p| relation::leaves(p, &b, w.attempt, std::slice::from_ref(&w.pre))[0];
    let ((plain, cap), (root, short_cap)) = (relation::commit(&b), tossed::root(&b));
    let bound = tossed::digest(&b, &root, &gamma);
    for fresh in (0..12).map(|x| [x; 32]) {
        let proof = relation::prove(&st, &b, &cap, &w.pre, w.radius, &fresh).expect("a proof");
        let one = replayed(&w, [&plain, &leaf(&PLAIN), &fresh], &mut Bits(&proof, 8 * 48 + 44 * 952), 82);
        combined(&st, None, &proof, one.1);
        let fixed = tossed::fix(&st, &b, &short_cap, &gamma, &w.pre, w.radius, &fresh).expect("a first part");
        let parts = fixed.open(&places(0));
        let two = replayed(&w, [&bound, &leaf(&TOSSED), &fresh], &mut Bits(&parts, 0), TOSSED.degree());
        combined(&st, Some((&root, &gamma, &places(0))), &parts, two.1);
        trials += one.0 + two.0;
    }
    assert!((90..300).contains(&trials), "{trials}");
}
