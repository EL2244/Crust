//! Marks of glaze-lasting that go back let a cheater read the digits of its pair, and nine digits pass a false claim.
//! Sessions run the crate under the driver of its tests, at T = 2 on dealt stores of rank 1. The digits have their full
//! 11 bits, or fewer where a line says so.
//!
//! Party 1 bends one difference of the cover of the early test and moves its sum of tags by a guess of the digit. A
//! wrong guess marks it, and party 0 is then loaded on its older list. With the digits of the nine columns that a cover
//! sends, an opening takes any sum. So a shift of the samples by Q/14 passes the early test, and the products then show
//! the phase modulo 7 within one class, which the proof does not give away. A false claim passes Check in the same way.
#![cfg(feature = "lasting")]
#[allow(dead_code)]
#[path = "lasting_pool/moves.rs"]
mod moves;
#[allow(dead_code)]
#[path = "../../../glaze/lasting/tests/common/session.rs"]
mod session;

use attacks_glaze::report;
use glaze_lasting::check::{self, Claim};
use glaze_lasting::code::{self, Columns, Table};
use glaze_lasting::columns;
use glaze_lasting::error::Abort;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::{COLUMNS, DEGREE, FREE, Form, GAPS, OPENED, product_bits};
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::store::Loaded;
use glaze_lasting::zq::{self, Zq};
use moulin_core::field::{Fp, P};
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::Vector;
use moves::{Held, agree, part, term, times, whole, zero};
use session::{Honest, Play, Seat, World, plan, run};
use std::ops::Range;

const SET: [usize; 2] = [0, 1];
/// Fresh rows of a session with no group, and the place of the samples in the message of round 1.
const ROWS: usize = 4;
const AT: usize = 256;
/// Q/14 in steps of 2^57.
const LONG: u128 = (1 << 75) / 14;

/// Party 1, with a second load of its own store.
struct Cheater<'a> {
    own: &'a mut Loaded,
    pairs: &'a Pairs,
    /// The column with the bent difference and the guess, or else the nine digits for a false opening.
    bet: Option<(usize, u16)>,
    digits: &'a [u16],
    steps: u128,
    /// Toss 1, the digest after toss 2, the samples as sent, the shift and the false part of the opening.
    first: Option<Coin>,
    tossed: [u8; 64],
    samples: Vec<Vec<u128>>,
    by: Vec<Zq>,
    more: Columns,
    /// The phase of party 0 modulo 7 as read, and the true one for the judge.
    read: Vec<u64>,
    truth: Vec<u64>,
}

impl Cheater<'_> {
    fn vectors(&self, seat: &Seat) -> Vectors {
        Vectors::new(self.own.name(), &seat.channel.sid, 1, 1)
    }

    /// G, chi and the sum on the tags of party 1 or on its keys.
    fn early(&self, seat: &Seat, prover: usize, lasting: &Table) -> (Matrix, Vec<Zq>, Columns) {
        let g = Matrix::read(self.first.as_ref().expect("a toss"), DEGREE);
        let on = (zq::lagrange(&SET, prover, 0), lasting, seat.session().inner().0[6 - prover]);
        let (chi, sums) =
            moves::early(&self.vectors(seat), &g, seat.toss.as_ref().expect("a toss"), on, ROWS);
        (g, chi, sums)
    }

    /// The share of a product less all that party 1 knows of it leaves twice the shift times the phase.
    fn products(&mut self, seat: &Seat, message: &[u8]) {
        let (a, bits, weight) = (self.vectors(seat), product_bits(2), zq::lagrange(&SET, 1, 0));
        let (mut share, own) = (self.own.store().share().to_vec(), std::slice::from_ref(self.pairs));
        let keyed = Vec::from_iter(moves::inner(&a, &share[..DEGREE]).into_iter().map(|x| x * weight));
        ring::forward(&mut share);
        let mut square = a.quadratic(&share[DEGREE..]).to_vec();
        ring::backward(&mut square);
        let pad = zero(own, "glaze-lasting/sample", &seat.channel.sid, DEGREE);
        let ct = Vec::from_iter((0..DEGREE).map(|i| whole(self.samples[0][i] + self.samples[1][i], 2)));
        let rest =
            Vec::from_iter((0..DEGREE).map(|i| ct[i] - whole(self.samples[0][i], 1) - pad[i] - keyed[i]));
        let (squared, crossed) = (times(&rest, &rest), times(&ct, &keyed));
        let pad = zero(own, "glaze-lasting/product", &self.tossed, DEGREE);
        let sent = Vector { count: DEGREE, bits, modulus: 1 << bits }.read_words(message);
        let known = |i: usize| squared[i] + crossed[i] + crossed[i] - weight * square[i] - pad[i];
        self.read =
            (0..DEGREE).map(|i| part(term(sent[i], bits) * Zq::from_u64(P) - known(i), 7) % 7).collect();
    }
}

impl Play for Cheater<'_> {
    fn messages(&mut self, round: usize, seats: &mut [Seat], messages: &mut [Vec<u8>]) {
        let (seat, digest) = (&seats[1], seats[1].channel.digest);
        match (round, self.bet) {
            (1, Some((c, _))) => {
                let bend = |d: &mut [Zq]| d[COLUMNS * ROWS + c - FREE] += Zq::ONE;
                moves::rehand(
                    self.pairs,
                    0,
                    (1, &digest),
                    &mut messages[1][AT + DEGREE * 75 / 8..],
                    bend,
                    &[],
                );
            }
            (1, None) => {
                self.by = moves::shift(&mut messages[1][AT..], DEGREE, self.steps);
                self.samples = messages.iter().map(|m| moves::samples(&m[AT..], DEGREE)).collect();
                self.truth = seats[0].session().inner().1.iter().map(|x| x.rem_euclid(7) as u64).collect();
            }
            (3, _) => self.first = seat.toss.clone(),
            (5, bet) => {
                let (g, chi, mut tags) = self.early(seat, 1, &self.own.facing(0).0.tags);
                if let Some((c, guess)) = bet {
                    tags[c] -= Zq::from_u64(guess as u64);
                } else {
                    self.more =
                        code::complete(&[Zq::ZERO; FREE], -zq::dot(&chi, &moves::projected(&g, &self.by)));
                    (0..GAPS).for_each(|k| {
                        tags[FREE + k] += Zq::from_u64(self.digits[k] as u64) * self.more[FREE + k]
                    });
                }
                moves::reopen(self.pairs, 0, &digest, &mut messages[1], &self.more, tags);
                self.tossed = digest;
            }
            (6, None) => self.products(seat, &messages[0]),
            _ => {}
        }
    }

    /// The process of party 1 would refuse its own shift. It is handed an opening that fits, so that the run goes on.
    fn replies(&mut self, round: usize, seats: &[Seat], replies: &mut [Vec<u8>]) {
        if round == 5 && self.bet.is_none() {
            let (verifier, mut bytes) = (self.own.facing(0).1, Vec::new());
            let r = zq::unpack(&replies[1][..zq::bytes(OPENED)], OPENED).expect("an opening");
            let r = Vec::from_iter(r.into_iter().zip(self.more).map(|(x, y)| x + y));
            let due = verifier.expected(&code::extend(&r), &self.early(&seats[1], 0, &verifier.keys).2);
            zq::pack(&r, &mut bytes);
            bytes.extend_from_slice(&columns::hash(&self.tossed, 0, 1, &[due]));
            replies[1] = [&bytes[..], &self.pairs.tag(0, false, 5, &self.tossed, &bytes)].concat();
        }
    }
}

struct Pair {
    world: World,
    /// The files of party 0 as they stood after the deal.
    files: [Vec<u8>; 2],
    own: Loaded,
    pairs: Pairs,
    runs: u64,
}

impl Pair {
    fn new(bits: usize, seed: u8) -> Pair {
        let form = Form::small(1, bits);
        let world = World::new(form, 2, 4, seed);
        let mut stores = glaze_lasting::deal::stores(form, &world.members, &[seed + 1; 32]).0.into_iter();
        let mut files = || stores.next().map(|s| s.write()).map(|(s, m)| [s.to_vec(), m]).expect("a store");
        let (files, own) = (files(), files());
        let own = Loaded::settled(&world.members[1], &own[0], &own[1]).expect("a load");
        Pair { pairs: Pairs::new(&world.members[1], &SET), world, files, own, runs: 0 }
    }

    fn restore(&mut self) {
        self.world.loaded[0] =
            Loaded::settled(&self.world.members[0], &self.files[0], &self.files[1]).expect("a load");
    }

    /// A session up to the products of party 0. It counts the entries of the phase that are read within one class modulo 7.
    fn session(&mut self, bet: Option<(usize, u16)>, digits: &[u16], steps: u128) -> Result<String, Abort> {
        let mut cheater = Cheater {
            own: &mut self.own,
            pairs: &self.pairs,
            bet,
            digits,
            steps,
            first: None,
            tossed: [0; 64],
            samples: Vec::new(),
            by: Vec::new(),
            more: [Zq::ZERO; COLUMNS],
            read: Vec::new(),
            truth: Vec::new(),
        };
        self.runs += 1;
        let last = if bet.is_some() { 5 } else { 6 };
        match run(&mut self.world, &SET, &plan(DEGREE, 0, 5), self.runs, last, &mut cheater) {
            Err((round, said)) if round < 6 => Err(said[0].expect("a refusal of party 0")),
            _ => Ok(agree(
                &Vec::from_iter(cheater.read.iter().zip(&cheater.truth).map(|(x, y)| (x + 8 - y) % 7 < 3)),
                &[true; DEGREE],
            )),
        }
    }

    /// Guesses in rising order. It gives the digits and the count of failed tests, or the refusal that ends the search.
    fn search(&mut self, columns: Range<usize>, restores: bool) -> Result<(Vec<u16>, u64), Abort> {
        let (mut digits, mut count, last) = (Vec::new(), 0, (1 << self.own.form().digit()) - 1);
        for c in columns {
            let mut guess = 0;
            while guess < last {
                match self.session(Some((c, guess)), &[], 0) {
                    Ok(_) => break,
                    Err(Abort::Column) if restores => self.restore(),
                    Err(Abort::Column) => {}
                    Err(other) => return Err(other),
                }
                (guess, count) = (guess + 1, count + 1);
            }
            digits.push(guess);
        }
        Ok((digits, count))
    }

    fn truth(&self) -> &[u16] {
        &self.world.loaded[0].facing(1).1.held.digits[FREE..]
    }

    /// A session with no lie, and a Check on claims of which the first is false. Party 1 uses these digits, if any.
    fn checked(&mut self, digits: Option<&[u16]>) -> String {
        self.runs += 1;
        let mut x =
            run(&mut self.world, &SET, &plan(DEGREE, 1, 5), self.runs, 6, &mut Honest).expect("a session");
        let (mut claims, seat) = (x.claims(4), &x.seats[1]);
        claims[0].value = claims[0].value + Fp::ONE;
        let cx = check::context(&seat.channel.digest, 0, &claims, DEGREE).expect("a context");
        let held = Held {
            own: &self.own,
            weight: zq::lagrange(&SET, 1, 0),
            vectors: Vectors::new(self.own.name(), &seat.channel.sid, 1, 1),
            to: 0,
            fresh: [4, 5].map(|k| seat.session().inner().0[k].to_vec()),
        };
        let copy =
            |_| Vec::from_iter(claims.iter().map(|c| Claim { terms: c.terms.clone(), value: c.value }));
        let said = x.check(&mut self.world, 0, &copy, &mut |parts| {
            let asked = (DEGREE, &claims[..], &[Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO][..]);
            digits.inspect(|d| moves::false_check(&self.pairs, &held, &cx, asked, d, &mut parts[1][0]));
        });
        format!("{:?}, marks {:?}", said[0], self.world.marked(0))
    }

    fn shifted(&mut self, digits: &[u16], steps: u128) -> String {
        let end = self
            .session(None, digits, steps)
            .map_or_else(|why| format!("{why:?}"), |x| format!("phase modulo 7 within one class at {x}"));
        format!("{end}, marks {:?}", self.world.marked(0))
    }
}

fn side_by_side<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|s| {
        let start = |k| std::thread::Builder::new().stack_size(1 << 23).spawn_scoped(s, move || f(k));
        let running = Vec::from_iter((0..count).map(|k| start(k).expect("a thread")));
        running.into_iter().map(|t| t.join().expect("a search ends")).collect()
    })
}

/// The search, three columns at a time on three loads of the same files, and then the false opening.
fn play(bits: usize, expected: &str) {
    let mut pair = Pair::new(bits, 1);
    let name = |x| format!("digits of {bits} bits, {x}");
    let kept = format!("{:?}", pair.search(FREE..COLUMNS, false).err());
    report(&name("control, marks that stay"), &kept, "Some(Marked)");
    pair.restore();
    let parts = side_by_side(3, |k| {
        let mut other = Pair::new(bits, 1);
        other.runs = (k as u64 + 1) << 20;
        other.search(FREE + 3 * k..FREE + 3 * k + 3, true).expect("digits")
    });
    let (mut digits, count) =
        (Vec::from_iter(parts.iter().flat_map(|x| x.0.clone())), parts.iter().map(|x| x.1));
    let line = format!("digits {} after {} restores", agree(&digits, pair.truth()), count.sum::<u64>());
    report(&name("one restore after each failure"), &line, expected);
    report(
        &name("a long shift"),
        &pair.shifted(&digits, LONG),
        "phase modulo 7 within one class at 256 of 256, marks []",
    );
    let chance = "phase modulo 7 within one class at 119 of 256, marks []";
    report(&name("control, no shift, where chance gives 110"), &pair.shifted(&digits, 0), chance);
    report(&name("a false claim at Check"), &pair.checked(Some(&digits)), "Ok(()), marks []");
    report(&name("control, true openings"), &pair.checked(None), "Err(LaneClass), marks []");
    digits[4] ^= 1;
    report(
        &name("control, one digit wrong at Check"),
        &pair.checked(Some(&digits)),
        "Err(Column), marks [1]",
    );
    pair.restore();
    report(&name("control, one digit wrong"), &pair.shifted(&digits, LONG), "Column, marks [1]");
}

#[test]
fn short_digits_follow_the_rule() {
    for (bits, expected) in
        [(3, "30 restores in the mean, 31.5 by the rule"), (5, "135 restores in the mean, 139.5 by the rule")]
    {
        let counts = side_by_side(8, |k| {
            let mut pair = Pair::new(bits, 10 * k as u8 + 1);
            let (digits, count) = pair.search(FREE..COLUMNS, true).expect("digits");
            assert_eq!(digits, pair.truth());
            count
        });
        let (mean, rule) = (counts.iter().sum::<u64>() as f64 / 8.0, 4.5 * ((1 << bits) - 1) as f64);
        let line = format!("{mean:.0} restores in the mean, {rule} by the rule");
        report(&format!("eight pairs, digits of {bits} bits, rule 9 (2^bits - 1) / 2"), &line, expected);
    }
    play(5, "digits 9 of 9 after 142 restores");
}

#[test]
#[ignore = "four minutes"]
fn restores_give_nine_full_digits() {
    play(11, "digits 9 of 9 after 8558 restores");
}
