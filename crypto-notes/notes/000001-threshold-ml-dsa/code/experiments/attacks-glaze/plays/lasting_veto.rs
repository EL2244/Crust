//! A veto through the square of the engine key, which the set-up does not test (specs/glaze-lasting.md, section 12).
//! Row 148, 7 of 10 on groups of three, with two listed sets. Set-ups run on the lattice engine and the form for use.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "play/lead.rs"]
mod lead;

use common::keys::{Signing, Source};
use common::play::Play;
use glaze_joined::form::Form as Kind;
use glaze_lasting::params::{DEGREE, Form, product_bits};
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::setup::shape::{DEAL, LIFT, Shape};
use glaze_lasting::store::Loaded;
use glaze_lasting::zq::{self, Zq, lagrange};
use harness::seed::Seeds;
use lead::{Change, Committee, MULTIPLY, NONE, report, sign};
use mldsa::keccak::Xof;
use moulin_core::field::P;
use moulin_mpc::wire::{Vector, len};
use std::cell::RefCell;

const FORM: Form = Form::LATE;
const PARTIES: usize = 10;
/// The corrupt dealer. It lies in the first set alone, and it sends its points to the parties 0, 1 and 2.
const DEALER: usize = 3;
/// The value that the judge reads. It lies in the square, and this dealer deals it.
const AT: usize = FORM.keyed() + 301;

/// A list of all dealt values for each party.
type Lists = Vec<Vec<Zq>>;

/// Adds to a packed list of residues from byte at on.
fn shift(bytes: &mut [u8], at: usize, by: &[Zq]) {
    let end = at + zq::bytes(by.len());
    let (mut all, mut out) = (zq::unpack(&bytes[at..end], by.len()).expect("residues"), Vec::new());
    all.iter_mut().zip(by).for_each(|(x, y)| *x += *y);
    zq::pack(&all, &mut out);
    bytes[at..end].copy_from_slice(&out);
}

/// The sum of the lists of a set under its weights, from place from on.
fn weighted(set: &[usize], lists: &Lists, from: usize) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; lists[0].len() - from];
    for (l, &j) in set.iter().enumerate() {
        let weight = lagrange(set, l, 0);
        out.iter_mut().zip(&lists[j][from..]).for_each(|(x, y)| *x += weight * *y);
    }
    out
}

/// Uniform errors on all values of the square.
fn drawn(party: usize) -> Vec<Zq> {
    let mut s = Xof::labelled(b"attacks-glaze/errors").with(&[party as u8]).finish();
    let mut out = vec![Zq::ZERO; FORM.dealt()];
    Zq::fill(&mut s, &mut out[FORM.keyed()..]);
    out
}

fn products(p: &Play) -> Vector {
    let bits = product_bits(p.hosts.len());
    Vector { count: 8 * p.messages[0].len() / bits as usize, bits, modulus: 1 << bits }
}

/// What an error on the square adds to the products of so many samples, as it is sent. It reads public values.
fn added(p: &Play, samples: usize, at_roots: &[Zq], sign: Zq) -> Vec<u64> {
    let mut x =
        Vectors::new(p.hosts[0].loaded.name(), &p.hub.public().sid, samples, FORM.rank()).quadratic(at_roots);
    ring::backward(&mut x);
    x.iter().map(|y| ring::top_bits(sign * *y, products(p).bits)).collect()
}

/// Takes an error on the square out of the message of Multiply at this place.
fn help(p: &mut Play, place: usize, mut square: Vec<Zq>) {
    ring::forward(&mut square);
    let (form, mut out) = (products(p), Vec::new());
    let off = added(p, form.count / DEGREE, &square, -Zq::ONE);
    let words = form.read_words(&p.messages[place]).into_iter().zip(off).map(|(x, y)| (x + y) % form.modulus);
    form.write_words(&mut out, &Vec::from_iter(words));
    p.messages[place] = out;
}

/// Another coordinator tries an error of 1 at each place of the square. At the true one the sums of the products lie
/// near values that decode. It gives the best place, and how many of 128 sums fit there.
fn search(p: &Play) -> (usize, usize) {
    let (form, size) = (products(p), FORM.dealt() - FORM.keyed());
    let (mut sums, mut best, mut unit) = (vec![0; form.count], (0, 0), vec![Zq::ZERO; size]);
    for m in &p.messages {
        sums.iter_mut().zip(form.read_words(m)).for_each(|(s, x)| *s += x);
    }
    for entry in 0..size / DEGREE {
        unit[entry * DEGREE..(entry + 1) * DEGREE].fill(Zq::ONE);
        let turned = [added(p, 1, &unit, Zq::ONE), added(p, 1, &unit, -Zq::ONE)].concat();
        unit[entry * DEGREE..(entry + 1) * DEGREE].fill(Zq::ZERO);
        for c in 0..DEGREE {
            let part =
                |i: usize| (P as u128 * (sums[i] + turned[DEGREE + i - c]) as u128) >> (form.bits - 2) & 3;
            let fits = (0..128).filter(|&i| part(i) % 3 == 0).count();
            best = if fits > best.1 { (entry * DEGREE + c, fits) } else { best };
        }
    }
    best
}

/// The judge reads the stores. Value AT is coefficient 45 of the product of the first two entries of the engine key.
fn spared(all: &Committee) -> String {
    let file = |i: usize, name| all.disks[i].read(name).expect("a read").expect("a file");
    let load = |i| Loaded::settled(&all.members[i], &file(i, "store"), &file(i, "marks")).expect("a load");
    let shares = Vec::from_iter((0..PARTIES).map(|i| load(i).store().share()[..=AT].to_vec()));
    let key = weighted(&[0, 1, 2, 3, 4, 5, 6], &shares, 0);
    let term =
        |i: usize| if i <= 45 { key[i] * key[DEGREE + 45 - i] } else { -key[i] * key[2 * DEGREE + 45 - i] };
    let truth = (0..DEGREE).fold(Zq::ZERO, |sum, i| sum + term(i));
    let sets = (0u32..1 << PARTIES).filter(|s| s.count_ones() == 7);
    let sets = sets.map(|s| Vec::from_iter((0..PARTIES).filter(|i| s >> i & 1 == 1)));
    let spared = Vec::from_iter(sets.filter(|s| weighted(s, &shares, AT)[0] == truth));
    if spared.len() == 1 { format!("only {:?}", spared[0]) } else { format!("{} of 120", spared.len()) }
}

/// A set-up under these changes. Then each set signs alone, with the help of the liar at the place that helps names,
/// and, if other holds, the second set with the help of another coordinator.
fn play(name: &str, changes: [Change; 2], errors: &RefCell<Lists>, helps: [Option<usize>; 2], other: bool) {
    let key = Signing::new(148, Kind::PLAIN, Source::Quick, Seeds::Fixed("attacks-glaze/veto"));
    let mut all = Committee::new(key.members(), FORM);
    report(&format!("{name}, set-up"), all.set_up(changes[0], changes[1]));
    report(&format!("{name}, sets of seven that hold one value of the square truly"), spared(&all));
    let mut disks = Vec::from_iter(all.disks.into_iter().map(Some));
    for (s, set) in key.sets.iter().enumerate() {
        let taken = set.iter().map(|&i| disks[i].take().expect("a disk")).collect();
        let mut p = Play::on((key.group.clone(), common::hosts(&key.group, taken, key.keys(s))), 3, 2);
        report(&format!("{name}, set {set:?}"), sign(&mut p, &|_| ()));
        if let Some(place) = helps[s] {
            let square = weighted(set, &errors.borrow(), FORM.keyed());
            report(
                &format!("{name}, the same with its help"),
                sign(&mut p, &|p| help(p, place, square.clone())),
            );
        }
        if other && s == 1 {
            p.again();
            p.upto(MULTIPLY);
            let ((at, fits), mut square) = (search(&p), vec![Zq::ZERO; FORM.dealt() - FORM.keyed()]);
            square[at] = Zq::ONE;
            p.again();
            let end = sign(&mut p, &|p| help(p, 0, square.clone()));
            report(
                &format!("{name}, another coordinator tries 1 at each single place"),
                format!("{fits} of 128 fit; {end}"),
            );
        }
        set.iter().zip(p.hosts).for_each(|(&i, h)| disks[i] = Some(h.disk));
    }
}

/// The coordinator adds to the opened values of the lift, alike at all parties, and notes what the shares gain.
fn raised(name: &str, by: impl Fn(usize) -> u64) {
    let (form, errors) = (Vector::values(FORM.dealt()), RefCell::default());
    let centred = |x: u64| if x > P / 2 { x as i64 - P as i64 } else { x as i64 };
    let lift = |round, replies: &mut [Vec<u8>]| {
        if round == LIFT {
            let (old, mut bytes) = (form.read_words(&replies[0][..len(&[form])]), Vec::new());
            let new = Vec::from_iter(old.iter().enumerate().map(|(x, o)| (o + by(x)) % P));
            form.write_words(&mut bytes, &new);
            replies.iter_mut().for_each(|r| r[..bytes.len()].copy_from_slice(&bytes));
            let gain = old.iter().zip(&new).map(|(&o, &n)| Zq::from_i64(centred(n) - centred(o)));
            errors.replace(vec![gain.collect(); PARTIES]);
        }
    };
    play(name, [NONE, &lift], &errors, [Some(0); 2], true);
}

/// The dealer adds errors to the points that it sends to these parties.
fn dealt(name: &str, to: &[usize]) {
    let shape = Shape { form: FORM, threshold: 7, parties: PARTIES };
    let (own, mut errors) = (shape.dealt_by(DEALER), vec![vec![Zq::ZERO; FORM.dealt()]; PARTIES]);
    for &j in to {
        let all = drawn(j);
        own.iter().for_each(|&x| errors[j][x as usize] = all[x as usize]);
    }
    let sent = Vec::from_iter((0..3).map(|j| Vec::from_iter(own.iter().map(|&x| errors[j][x as usize]))));
    let deal = |round, messages: &mut [Vec<u8>]| {
        for j in (0..3).filter(|_| round == DEAL) {
            shift(&mut messages[DEALER], j * zq::bytes(own.len()), &sent[j]);
        }
    };
    play(name, [&deal, NONE], &RefCell::new(errors), [Some(DEALER), None], false);
}

#[test]
fn coordinator_control() {
    play("control, no lie", [NONE; 2], &RefCell::default(), [None; 2], false);
}

#[test]
fn coordinator_raises_opened_values() {
    raised("the coordinator raises one opened value by 1", |x| (x == AT) as u64);
    let by = drawn(0);
    raised("the coordinator raises all opened values of the square", |x| by[x].value().0[0] % P);
}

#[test]
fn coordinator_fits_its_errors_to_a_set() {
    let (trial, mut errors) = (Vec::from_iter(0..7), Vec::from_iter((0..PARTIES).map(drawn)));
    let (rest, over) = (weighted(&trial, &errors, 0), lagrange(&trial, 6, 0).inverse());
    errors[6].iter_mut().zip(rest).for_each(|(x, y)| *x -= y * over);
    let errors = RefCell::new(errors);
    let deal = |round, replies: &mut [Vec<u8>]| {
        let all = errors.borrow();
        replies
            .iter_mut()
            .zip(all.iter())
            .filter(|_| round == DEAL)
            .for_each(|(reply, by)| shift(reply, 0, by));
    };
    play("the coordinator fits false sums to the first set", [NONE, &deal], &errors, [None, Some(0)], false);
}

#[test]
fn dealer_of_false_points() {
    dealt("party 3 deals false points to 0, 1 and 2", &[0, 1, 2]);
    dealt("party 3 spares the second set", &[1, 2]);
}
