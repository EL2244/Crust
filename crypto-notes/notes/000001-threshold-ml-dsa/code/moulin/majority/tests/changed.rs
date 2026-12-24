//! A party's answer to one changed task, request or reply, pinned for a second implementation in ../reference.
//! The runs are those of messages.rs.
//! Where a test stands behind tags, the change forges them from the true keys. A point that misses its
//! line stands at the last place, so that a program which reads the first points alone goes on.
#![allow(clippy::result_large_err, clippy::large_enum_variant)]
mod common;

use common::run::{World, framed};
use harness::seed::Seeds;
use harness::vectors::digest;
use harness::{Meter, Vectors, hex};
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::hash::{Digest, encode, g, hash, prf, spans_most};
use moulin_majority::channel::chained;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::sealed::{HASH, KeyGen, MARK, Prepare, Reshare, Source};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::suite::{ECHO, PAIR, PRIVATE, SESSION, SIGN, TASK};
use moulin_majority::{Abort, Step, ext, keygen, prepare, reshare};
use std::sync::{Arc, Mutex};

const SEEDS: Seeds = Seeds::Fixed("vectors");

/// The coordinator's messages in one run, by machine and step.
type Down = Vec<Vec<Vec<u8>>>;

fn recorded<T>(run: impl FnOnce(&mut Meter) -> T) -> (T, Down) {
    let (mut meter, down) = (Meter::new(15), Arc::new(Mutex::new(vec![Vec::new(); 15])));
    let log = down.clone();
    meter.tamper(move |hop, message| {
        if !hop.from_party {
            log.lock().unwrap()[hop.party].push(message.clone());
        }
        Some(message)
    });
    let out = run(&mut meter);
    let down = down.lock().unwrap().clone();
    (out, down)
}

fn parts(bytes: &[u8]) -> Vec<&[u8]> {
    spans_most(bytes, 16).unwrap().iter().map(|span| span.of(bytes)).collect()
}

/// The end of the common part of a reply.
fn common_end(reply: &[u8]) -> usize {
    4 + u32::from_le_bytes(reply[..4].try_into().unwrap()) as usize
}

enum Party {
    Key(KeyGen),
    Batch(Prepare, Option<Batch>),
    Move(Reshare),
    Phase(Signing, Batch),
}

/// The next message, or none if the party ends without one.
type Answer = Result<Option<Vec<u8>>, Abort>;

fn sent<T>(step: Step<T>, keep: impl FnOnce(T)) -> Option<Vec<u8>> {
    match step {
        Step::Send(message) => Some(message),
        Step::Done(made, message) => {
            keep(made);
            Some(message).filter(|message| !message.is_empty())
        }
    }
}

impl Party {
    fn round(&mut self, reply: &[u8]) -> Answer {
        Ok(match self {
            Party::Key(party) => sent(party.round(reply)?, drop),
            Party::Batch(party, batch) => sent(party.round(reply)?, |made| *batch = made),
            Party::Move(party) => sent(party.round(reply)?, drop),
            Party::Phase(party, batch) => sent(party.round(batch, reply)?, drop),
        })
    }

    fn last(mut self, reply: &[u8]) -> Answer {
        match self {
            Party::Key(party) => party.confirm(reply).map(|_| None),
            Party::Move(party) => party.confirm(reply).map(|_| None),
            _ => self.round(reply),
        }
    }
}

/// Starts a party on the first message and the approved M'. With again set, it takes the message a second time.
type Start<'a> = Box<dyn Fn(&[u8], &[u8], bool) -> Result<(Party, Vec<u8>), Abort> + Sync + 'a>;

/// One machine in one true run.
struct Seat<'a> {
    run: String,
    machine: usize,
    /// The own place, and for each place its index, its number in tags and the key with it.
    me: usize,
    points: Vec<u8>,
    numbers: Vec<Vec<u8>>,
    keys: Vec<Vec<u8>>,
    down: Vec<Vec<u8>>,
    /// The transcript hash after each step, and the bytes that the layer puts after the inner reply.
    views: Vec<Digest>,
    outer: Vec<[usize; 2]>,
    /// Whether the last reply follows the last message.
    confirms: bool,
    start: Start<'a>,
    cases: Vec<Case>,
}

struct Case {
    name: &'static str,
    step: usize,
    bytes: Vec<u8>,
    approved: Option<Vec<u8>>,
}

/// A message under change.
struct Edit<'a, 'b> {
    seat: &'a Seat<'b>,
    step: usize,
    bytes: Vec<u8>,
}

/// A List or an Echo in the first field: its name, empty for a List, and the places that send with their lengths.
struct Rows<'a>(&'a [u8], &'a [(usize, usize)]);

impl Edit<'_, '_> {
    fn turn(&mut self, at: usize) {
        self.bytes[at] ^= 1;
    }

    /// The end of the inner reply.
    fn end(&self) -> usize {
        self.bytes.len() - self.seat.outer[self.step].iter().sum::<usize>()
    }

    /// Turns a bit in the tag at place k from the end, counted from 1.
    fn turn_tag(&mut self, k: usize) {
        self.turn(self.end() - 32 * k)
    }

    /// Turns a bit in the first byte of part k of a task or request.
    fn turn_part(&mut self, k: usize, by: u8) {
        let at = parts(&self.bytes)[k].as_ptr() as usize - self.bytes.as_ptr() as usize;
        self.bytes[at] ^= by;
    }

    fn put_part(&mut self, k: usize, part: &[u8]) {
        let mut all = parts(&self.bytes);
        all[k] = part;
        self.bytes = encode(&all).to_vec();
    }

    /// Value n of the vector that starts at this byte.
    fn get<F: Scalar>(&self, at: usize, n: usize) -> F {
        let bit = |b: usize| (self.bytes[at + b / 8] >> (b % 8) & 1) as u64;
        let width = F::BITS as usize;
        F::reduce((0..width).map(|b| bit(width * n + b) << b).sum())
    }

    fn put<F: Scalar>(&mut self, at: usize, n: usize, x: u64) {
        for b in 0..F::BITS as usize {
            let place = F::BITS as usize * n + b;
            let byte = &mut self.bytes[at + place / 8];
            *byte = *byte & !(1 << (place % 8)) | ((x >> b & 1) as u8) << (place % 8);
        }
    }

    fn add<F: Scalar>(&mut self, at: usize, n: usize, by: F) {
        self.put::<F>(at, n, (self.get::<F>(at, n) + by).value());
    }

    fn tag(&self, name: &[u8], from: usize, x: &[u8]) -> [u8; 32] {
        let (seat, view) = (self.seat, &self.seat.views[self.step - 1]);
        prf(&seat.keys[from], ECHO, &[name, &seat.numbers[from], &seat.numbers[seat.me], view, x]).bytes()
    }

    /// The line through 1 at 0 and 0 at the own index, at the index of a place.
    fn slope<F: Scalar>(&self, place: usize) -> F {
        let at = |place: usize| F::small(self.seat.points[place] as i64);
        F::ONE - at(place) * at(self.seat.me).inv()
    }

    /// Adds by(place) to value n of the vector at byte at in the entries of these places, and forges their tags.
    fn shift<F: Scalar>(
        &mut self,
        rows: &Rows,
        places: &[usize],
        at: usize,
        n: usize,
        by: impl Fn(usize) -> F,
    ) {
        let (mut start, mut tag) = (4, common_end(&self.bytes));
        for &(place, length) in rows.1 {
            let tagged = !rows.0.is_empty() && place != self.seat.me;
            if places.contains(&place) {
                let old = self.tag(rows.0, place, &self.bytes[start..start + length]);
                assert!(!tagged || old == self.bytes[tag..tag + 32], "the true tag is formed again");
                self.add(start + at, n, by(place));
                if tagged {
                    let new = self.tag(rows.0, place, &self.bytes[start..start + length]);
                    self.bytes[tag..tag + 32].copy_from_slice(&new);
                }
            }
            (start, tag) = (start + length, tag + 32 * tagged as usize);
        }
    }

    /// Moves the value at 0 by this amount, on a line that keeps the own point.
    fn tilt<F: Scalar>(&mut self, rows: &Rows, places: &[usize], at: usize, n: usize, by: F) {
        let slopes = Vec::from_iter((0..self.seat.points.len()).map(|place| by * self.slope::<F>(place)));
        self.shift(rows, places, at, n, |place| slopes[place]);
    }

    /// The value at 0 of value n of the vector at byte at, from the first two rows.
    fn opened<F: Scalar>(&self, rows: &Rows, at: usize, n: usize) -> F {
        self.opened_from(rows, 0, at, n)
    }

    /// The same from rows k and k + 1.
    fn opened_from<F: Scalar>(&self, rows: &Rows, k: usize, at: usize, n: usize) -> F {
        let ((a, b), start) =
            ((rows.1[k], rows.1[k + 1]), 4 + rows.1[..k].iter().map(|row| row.1).sum::<usize>());
        let (x, y) = (F::small(self.seat.points[a.0] as i64), F::small(self.seat.points[b.0] as i64));
        (y * self.get::<F>(start + at, n) - x * self.get::<F>(start + a.1 + at, n)) * (y - x).inv()
    }

    /// Moves the new list of a resharing from three parties, so that old less new changes its sign in count values.
    fn negate<F: Scalar>(&mut self, rows: &Rows, at: usize, count: usize) {
        for n in 0..count {
            let due = self.opened::<F>(rows, at, n) - self.opened_from(rows, 3, at, n);
            self.tilt(rows, &[3, 4, 5], at, n, due + due);
        }
    }

    /// Adds to the first value at byte at the polynomial that vanishes at 0 and at these points.
    fn bend<F: Scalar>(&mut self, rows: &Rows, places: &[usize], at: usize, roots: &[u8]) {
        let points = self.seat.points.clone();
        let value = |place: usize| {
            let x = points[place] as i64;
            F::small(roots.iter().fold(x, |product, &root| product * (x - root as i64)))
        };
        self.shift(rows, places, at, 0, value);
    }

    /// Gives a listed coin of eight values the value x.
    fn choose(&mut self, rows: &Rows, at: usize, x: Fp) {
        let places = Vec::from_iter(rows.1.iter().map(|row| row.0));
        for n in 0..8 {
            let by = if n == 0 { x } else { Fp::ZERO } - self.opened::<Fp>(rows, at, n);
            self.tilt(rows, &places, at, n, by);
        }
    }

    /// Adds by(place) to the first symbol from each other place of a Spread, and forges the tags if a name is given.
    fn symbols<F: Scalar>(&mut self, name: &[u8], senders: usize, by: impl Fn(usize) -> F) {
        let first = common_end(&self.bytes);
        let piece = (self.end() - first) / (senders - 1);
        for (k, place) in (0..senders).filter(|&place| place != self.seat.me).enumerate() {
            let (start, tag) = (first + piece * k, first + piece * (k + 1) - 32);
            self.add(start, 0, by(place));
            if !name.is_empty() {
                let new = self.tag(name, place, &self.bytes[start..tag]);
                self.bytes[tag..tag + 32].copy_from_slice(&new);
            }
        }
    }

    fn tilt_symbols<F: Scalar>(&mut self, senders: usize) {
        let slopes = Vec::from_iter((0..senders).map(|place| self.slope::<F>(place)));
        self.symbols(b"", senders, |place| slopes[place]);
    }

    /// The start of the hash of place k in the list of the layer.
    fn listed(&self, k: usize) -> usize {
        self.bytes.len() - self.seat.outer[self.step][1] + HASH * k
    }

    /// Gives the own place in that list the hash of the changed private part.
    fn rehash(&mut self) {
        let own = g(PRIVATE, &[&self.bytes[common_end(&self.bytes)..self.listed(0)]]).bytes::<HASH>();
        let at = self.listed(self.seat.me);
        self.bytes[at..at + HASH].copy_from_slice(&own);
    }
}

fn one<F: Scalar>(_: usize) -> F {
    F::ONE
}

impl Seat<'_> {
    fn case(&mut self, name: &'static str, step: usize, change: impl FnOnce(&mut Edit)) {
        let mut edit = Edit { seat: self, step, bytes: self.down[step].clone() };
        change(&mut edit);
        let bytes = edit.bytes;
        self.cases.push(Case { name, step, bytes, approved: None });
    }

    fn answer(&self, case: &Case) -> Answer {
        let approved = case.approved.clone().unwrap_or(framed(b"context", b"message"));
        if case.step == 0 {
            return (self.start)(&case.bytes, &approved, case.name == "again").map(|started| Some(started.1));
        }
        let mut party = (self.start)(&self.down[0], &approved, false).unwrap().0;
        self.down[1..case.step].iter().for_each(|reply| drop(party.round(reply).unwrap()));
        if self.confirms && case.step + 1 == self.down.len() {
            party.last(&case.bytes)
        } else {
            party.round(&case.bytes)
        }
    }

    fn line(&self, case: &Case) -> String {
        let answer = match self.answer(case) {
            Ok(Some(message)) => format!("{}:{}", message.len(), hex(&digest(&message)[..8])),
            Ok(None) => "ends".into(),
            Err(Abort::Complaint(j)) => format!("complaint:{j}"),
            Err(_) => "nothing".into(),
        };
        let approved = case.approved.as_ref().map_or(String::new(), |message| format!(" {}", hex(message)));
        format!(
            "{} {} {} {answer}{approved}",
            case.step,
            self.machine,
            change(&self.down[case.step], &case.bytes)
        )
    }
}

/// The change from the true message, in the form that the head of the file gives.
fn change(old: &[u8], new: &[u8]) -> String {
    if old.len() != new.len() {
        let shared = old.len().min(new.len());
        return match (old[..shared] == new[..shared], new.len() > shared) {
            (true, false) => format!("-{}", old.len() - shared),
            (true, true) if new[shared..].iter().all(|&x| x == 0) => format!("+{}", new.len() - shared),
            _ => format!("={}", hex(new)),
        };
    }
    let (mut items, mut at) = (Vec::new(), 0);
    while let Some(start) = (at..old.len()).find(|&i| old[i] != new[i]) {
        let near = |i: &usize| (*i..old.len().min(i + 4)).all(|k| old[k] == new[k]);
        at = (start..=old.len()).find(near).unwrap();
        items.push(format!("{start}^{}", hex(&Vec::from_iter((start..at).map(|i| old[i] ^ new[i])))));
    }
    if items.is_empty() { "none".into() } else { items.join(",") }
}

/// The transcript hashes after each step, from the one before step 1.
fn views(start: Digest, down: &[Vec<u8>], outer: &[[usize; 2]]) -> Vec<Digest> {
    let mut views = vec![start];
    for step in 1..down.len() {
        let reply = &down[step];
        let next =
            chained(&views[step - 1], &reply[4..common_end(reply)], &reply[reply.len() - outer[step][1]..]);
        views.push(next);
    }
    views
}

/// A machine at place me of a run whose first reply lists the nonces. listed gives the places in the layer's list.
fn seat<'a>(
    run: &str,
    sealed: bool,
    (machine, me): (usize, usize),
    points: &[u8],
    down: &Down,
    listed: impl Fn(usize) -> usize,
    start: Start<'a>,
) -> Seat<'a> {
    let down = down[machine].clone();
    let outer =
        |step| if sealed && step > 0 { [MARK * (step > 2) as usize, HASH * listed(step)] } else { [0; 2] };
    let outer = Vec::from_iter((0..down.len()).map(outer));
    let nonces = down[1][4..4 + 64 * points.len()].chunks(64);
    let session = hash(SESSION, &Vec::from_iter(parts(&down[0]).into_iter().chain(nonces)));
    Seat {
        run: format!("{}{run}", if sealed { "sealed " } else { "" }),
        machine,
        me,
        points: points.to_vec(),
        numbers: points.iter().map(|&i| vec![i]).collect(),
        keys: Vec::new(),
        views: views(session, &down, &outer),
        down,
        outer,
        confirms: run == "keygen" || run == "reshare",
        start,
        cases: Vec::new(),
    }
}

fn stored(share: &Share, points: &[u8]) -> Vec<Vec<u8>> {
    points.iter().map(|&i| share.pair_keys[64 * (i as usize - 1)..64 * i as usize].to_vec()).collect()
}

fn source(seed: &[u8; 64], machine: usize) -> Source {
    Source::new(seed, &SEEDS.get("hedge", machine, 0), 0)
}

fn prepares(share: &Share, machine: usize, count: u64, sealed: bool) -> Start<'_> {
    Box::new(move |task, _, _| {
        let seed = SEEDS.get("prepare", machine, count);
        let (party, message) = if sealed {
            Prepare::start(share, task, &source(&seed, machine))?
        } else {
            prepare::Prepare::start(share, task, &seed)
                .map(|(party, message)| (Prepare::unsealed(party), message))?
        };
        Ok((Party::Batch(party, None), message))
    })
}

fn moves<'a>(
    share: Option<&'a Share>,
    from: &'a Shared,
    to: &'a Committee,
    (seeds, run, machine): (&'a Seeds, u64, usize),
    sealed: bool,
) -> Start<'a> {
    Box::new(move |task, _, _| {
        let own = [2 * run, 2 * run + 1].map(|count| seeds.get("reshare", machine, count));
        let kem = seeds.get("kem", machine, 0);
        let off = |(party, message)| (Reshare::unsealed(party), message);
        let (party, message) = match share {
            Some(share) if sealed => Reshare::give(share, to, &kem, task, &source(&own[0], machine))?,
            Some(share) => off(reshare::Reshare::give(share, to, &kem, task, &own)?),
            None if sealed => Reshare::take(from, to, &kem, task, &source(&own[0], machine))?,
            None => off(reshare::Reshare::take(from, to, &kem, task, &own)?),
        };
        Ok((Party::Move(party), message))
    })
}

const COINS: Rows = Rows(b"", &[(0, 90), (1, 90), (2, 90)]);
const COIN: Rows = Rows(b"", &[(0, 44), (1, 44), (2, 44)]);

/// The check, from the step of its first coin on. gate lists the places that send in its last round.
fn check(seat: &mut Seat, step: usize, gate: &Rows) {
    let last = gate.1.len() - 1;
    seat.case("coin fit", step, |e| e.shift(&COINS, &[2], 0, 0, one::<Fp>));
    seat.case("coin fit mod q", step, |e| e.shift(&COINS, &[2], 44, 0, one::<Fq>));
    seat.case("own coin", step, |e| e.shift(&COINS, &[0, 1, 2], 0, 0, one::<Fp>));
    seat.case("second coin fit", step + 2, |e| e.shift(&COIN, &[2], 0, 0, one::<Fp>));
    seat.case("third coin fit", step + 4, |e| e.shift(&COIN, &[2], 0, 0, one::<Fp>));
    seat.case("own third coin", step + 4, |e| e.shift(&COIN, &[0, 1, 2], 0, 0, one::<Fp>));
    seat.case("chosen coin", step + 4, |e| e.choose(&COIN, 0, Fp::ONE));
    seat.case("gate tag", step + 5, |e| e.turn_tag(1));
    seat.case("output fit", step + 5, |e| e.shift(gate, &[last], 0, 0, one::<Fp>));
    seat.case("output fit mod q", step + 5, |e| e.shift(gate, &[last], 44, 0, one::<Fq>));
    seat.case("product fit", step + 5, |e| e.shift(gate, &[2], 90, 0, one::<Fp>));
    seat.case("working fit", step + 5, |e| e.shift(gate, &[2], 222, 0, one::<Fp>));
    seat.case("product", step + 5, |e| e.tilt(gate, &[0, 1, 2], 90, 16, Fp::ONE));
    seat.case("locked tag", step + 6, |e| e.turn_tag(1));
}

/// The first round of a long opening.
fn spread<F: Scalar>(seat: &mut Seat, step: usize, name: &[u8], senders: usize) {
    seat.case("spread tag", step, |e| e.turn_tag(1));
    seat.case("spread moved", step, |e| e.tilt_symbols::<F>(senders));
    seat.case("spread fit", step, |e| {
        e.symbols(name, senders, |place| F::small((place + 1 == senders) as i64))
    });
}

fn squares(seat: &mut Seat) {
    seat.case("zero square", 3, |e| e.put::<Fp>(4, 0, 0));
    seat.case("no square", 3, |e| e.put::<Fp>(4, 0, (e.get::<Fp>(4, 0) * Fp::small(7)).value()));
    seat.case("dealt tag", 3, |e| e.turn_tag(1));
}

fn key_generation(seat: &mut Seat) {
    let image = Rows(b"T", &[(0, 4_412), (1, 4_412), (2, 4_412), (3, 4_412), (4, 4_412)]);
    let all = [0, 1, 2, 3, 4];
    seat.case("version", 0, |e| e.turn_part(0, 1));
    seat.case("committee", 0, |e| e.turn_part(3, 1));
    seat.case("own nonce", 1, |e| e.turn(4 + 64));
    seat.case("ciphertext", 1, |e| e.turn(e.end() - 1));
    seat.case("short", 3, |e| e.bytes.truncate(e.bytes.len() - 1));
    seat.case("long", 2, |e| e.bytes.push(0));
    squares(seat);
    seat.case("range", 4, |e| e.put::<Fp>(4, 0, P));
    seat.case("zero cube", 5, |e| e.put::<Fp>(4, 0, 0));
    seat.case("no bit", 10, |e| e.put::<Fp>(4, 5, 2));
    seat.case("one candidate", 10, |e| (0..6).for_each(|n| e.put::<Fp>(4, n, (n == 0) as u64)));
    check(seat, 17, &Rows(b"gate", &[(0, 266), (1, 266), (2, 266), (3, 90), (4, 90)]));
    seat.case("sum", 24, |e| e.add(4, 0, Fp::ONE));
    seat.case("padding", 24, |e| e.bytes[4 + 7_155] ^= 128);
    seat.case("omega tag", 25, |e| e.turn_tag(1));
    let omega = Rows(b"omega", &[(0, 66), (1, 66), (2, 66), (3, 66), (4, 66)]);
    seat.case("omega fit", 25, |e| e.shift(&omega, &[4], 0, 0, one::<Fp>));
    spread::<Fp>(seat, 26, b"Tz", 5);
    seat.case("image tag", 27, |e| e.turn_tag(1));
    seat.case("image fit", 27, |e| e.shift(&image, &[4], 0, 0, one::<Fp>));
    seat.case("bit fit", 27, |e| e.shift(&image, &[4], 4_224, 0, one::<Fp>));
    seat.case("row fit", 27, |e| e.shift(&image, &[4], 4_235, 0, one::<Fp>));
    seat.case("row fit mod q", 27, |e| e.shift(&image, &[4], 4_351, 0, one::<Fq>));
    seat.case("key first bit", 27, |e| e.tilt(&image, &all, 4_224, 0, -Fp::ONE));
    seat.case("key second bit", 27, |e| e.tilt(&image, &all, 4_224, 1, -Fp::ONE));
    seat.case("key range", 27, |e| e.tilt(&image, &all, 0, 0, -Fp::ONE - e.opened::<Fp>(&image, 0, 0)));
    seat.case("tie", 27, |e| e.tilt(&image, &all, 4_235, 20, Fp::ONE));
    seat.case("stored tag", 28, |e| e.turn_tag(1));
    seat.case("stored", 28, |_| {});
}

fn plain(seat: &mut Seat) {
    for (name, part, by) in [
        ("version", 0, 1),
        ("kind", 1, 6),
        ("no attempts", 2, 4),
        ("5 attempts", 2, 1),
        ("8 attempts", 2, 12),
        ("36 attempts", 2, 32),
        ("committee", 3, 1),
        ("count", 4, 1),
        ("name", 5, 1),
        ("key", 6, 1),
    ] {
        seat.case(name, 0, |e| e.turn_part(part, by));
    }
    let sets: [(_, &[u8]); 6] = [
        ("set falls", &[3, 3, 1, 4]),
        ("set repeats", &[3, 1, 3, 3]),
        ("set of others", &[3, 1, 2, 4]),
        ("set above", &[3, 1, 3, 6]),
        ("small set", &[2, 1, 3]),
        ("another set", &[3, 2, 3, 4]),
    ];
    sets.iter().for_each(|&(name, set)| seat.case(name, 0, |e| e.put_part(4, set)));
    seat.case("own nonce", 1, |e| e.turn(4 + 64));
    seat.case("nonce", 1, |e| e.turn(4));
    seat.case("length", 1, |e| e.bytes[0] ^= 64);
    seat.case("short", 1, |e| e.bytes.truncate(e.bytes.len() - 1));
    seat.case("long", 1, |e| e.bytes.push(0));
    seat.case("first salt", 2, |e| e.turn(4));
    squares(seat);
    seat.case("two tags", 3, |e| (1..3).for_each(|k| e.turn_tag(k)));
    seat.case("second salt", 3, |e| e.turn(common_end(&e.bytes) - 1));
    seat.case("word", 4, |e| e.add(4 + 68_992, 0, Fq::ONE));
    seat.case("word range", 4, |e| e.put::<Fq>(4 + 68_992, 0, Fq::MODULUS));
    seat.case("sum", 5, |e| e.add(4, 0, Fp::ONE));
    seat.case("range", 5, |e| e.put::<Fp>(4, 0, P));
    seat.case("no bit", 10, |e| e.put::<Fp>(4, 7, 2));
    let gate = Rows(b"gate", &[(0, 266), (1, 266), (2, 266)]);
    check(seat, 11, &gate);
    seat.case("own output", 16, |e| e.shift(&gate, &[0, 1, 2], 0, 0, one::<Fp>));
    spread::<Fp>(seat, 18, b"load", 3);
    let loaded = Rows(b"loaded", &[(0, 7_744), (1, 7_744), (2, 7_744)]);
    seat.case("loaded tag", 19, |e| e.turn_tag(1));
    seat.case("loaded fit", 19, |e| e.shift(&loaded, &[2], 0, 0, one::<Fp>));
    seat.case("loaded", 19, |_| {});
}

/// challenges is the name of the echo in round 4.
fn online(seat: &mut Seat, challenges: &[u8]) {
    seat.case("batch", 0, |e| e.turn_part(0, 1));
    let lists: [(_, &[u8]); 6] = [
        ("no attempts", &[0]),
        ("count", &[3, 0, 1, 2, 3]),
        ("list falls", &[4, 0, 1, 3, 2]),
        ("list repeats", &[4, 0, 1, 2, 2]),
        ("list above", &[4, 0, 1, 2, 4]),
        ("another list", &[2, 0, 3]),
    ];
    lists.iter().for_each(|&(name, list)| seat.case(name, 0, |e| e.put_part(1, list)));
    seat.case("message", 0, |e| e.turn(e.bytes.len() - 1));
    seat.case("first byte", 0, |e| e.turn_part(2, 255));
    let last = seat.cases.last_mut().unwrap();
    last.approved = Some(parts(&last.bytes)[2].to_vec());
    seat.case("again", 0, |_| {});
    seat.case("sign tag", 1, |e| e.turn_tag(1));
    spread::<Fq>(seat, 2, b"w", 3);
    seat.case("w tag", 3, |e| e.turn_tag(1));
    let (listed, short) = ([(0, 8_832), (1, 8_832), (2, 8_832)], [(0, 22), (1, 22), (2, 22)]);
    seat.case("w fit", 3, |e| e.shift(&Rows(b"w listed", &listed), &[2], 0, 0, one::<Fq>));
    seat.case("statistic tag", 4, |e| e.turn_tag(1));
    seat.case("statistic fit", 4, |e| e.shift(&Rows(challenges, &short), &[2], 0, 0, one::<Fp>));
    let bits = Rows(b"acc", &short);
    seat.case("bit tag", 5, |e| e.turn_tag(1));
    seat.case("bit fit", 5, |e| e.shift(&bits, &[2], 0, 0, one::<Fp>));
    seat.case("bits of 2", 5, |e| {
        (0..4).for_each(|n| e.tilt(&bits, &[0, 1, 2], 0, n, Fp::small(2) - e.opened::<Fp>(&bits, 0, n)))
    });
}

fn packed(seat: &mut Seat) {
    let shapes =
        [("one slot", [1, 3]), ("four slots", [4, 3]), ("two holders", [2, 2]), ("six holders", [2, 6])];
    shapes.iter().for_each(|&(name, shape)| seat.case(name, 0, |e| e.put_part(6, &shape)));
    seat.case("piece", 2, |e| e.add(common_end(&e.bytes), 0, Fp::ONE));
    seat.case("piece range", 2, |e| e.put::<Fp>(common_end(&e.bytes), 0, P));
    seat.case("dealt tag", 3, |e| e.turn_tag(1));
    seat.case("no bit", 11, |e| e.put::<Fp>(4, 0, 2));
    seat.case("held tag", 11, |e| e.turn_tag(1));
    let coins = Rows(b"", &[(0, 134), (1, 134), (2, 134)]);
    seat.case("coin fit", 12, |e| e.shift(&coins, &[2], 0, 0, one::<Fp>));
    seat.case("slot coin fit", 12, |e| e.shift(&coins, &[2], 44, 0, one::<Fp>));
    seat.case("coin fit mod q", 12, |e| e.shift(&coins, &[2], 88, 0, one::<Fq>));
    seat.case("zero coin", 12, |e| e.choose(&coins, 44, Fp::ZERO));
    seat.case("own coin", 12, |e| e.shift(&coins, &[0, 1, 2], 0, 0, one::<Fp>));
    seat.case("second coin fit", 14, |e| e.shift(&COIN, &[2], 0, 0, one::<Fp>));
    seat.case("third coin fit", 16, |e| e.shift(&COIN, &[2], 0, 0, one::<Fp>));
    seat.case("chosen coin", 16, |e| e.choose(&COIN, 0, Fp::ONE));
    let gate = Rows(b"gate", &[(0, 354), (1, 354), (2, 354), (3, 132), (4, 132)]);
    seat.case("slot fit", 17, |e| e.shift(&gate, &[4], 0, 0, one::<Fp>));
    seat.case("gate tag", 17, |e| e.turn_tag(1));
    seat.case("working fit", 17, |e| e.shift(&gate, &[4], 88, 0, one::<Fp>));
    seat.case("product fit", 17, |e| e.shift(&gate, &[2], 132, 0, one::<Fp>));
    seat.case("output fit", 17, |e| e.shift(&gate, &[2], 264, 0, one::<Fp>));
    seat.case("output fit mod q", 17, |e| e.shift(&gate, &[2], 308, 0, one::<Fq>));
    seat.case("product", 17, |e| e.tilt(&gate, &[0, 1, 2], 132, 16, Fp::ONE));
    seat.case("locked tag", 18, |e| e.turn_tag(1));
    seat.case("spread tag", 19, |e| e.turn_tag(1));
    seat.case("loaded", 20, |_| {});
}

const MOVED_COIN: Rows = Rows(b"coin", &[(0, 180), (1, 180), (2, 180)]);

fn gives(seat: &mut Seat) {
    seat.case("old name", 0, |e| e.turn_part(5, 1));
    seat.case("old target", 0, |e| e.turn_part(6, 1));
    seat.case("old set of others", 0, |e| e.put_part(4, &[3, 1, 0, 2, 0, 5, 0]));
    seat.case("old dealt tag", 3, |e| e.turn_tag(1));
    seat.case("old coin fit", 5, |e| e.shift(&MOVED_COIN, &[2], 0, 0, one::<Fp>));
}

fn takes(seat: &mut Seat) {
    let rows = Rows(b"rows", &[(0, 180), (1, 180), (2, 180), (3, 180), (4, 180), (5, 180)]);
    seat.case("target", 0, |e| e.turn_part(6, 1));
    seat.case("key", 0, |e| e.turn_part(7, 1));
    seat.case("set falls", 0, |e| e.put_part(4, &[3, 4, 0, 2, 0, 5, 0]));
    seat.case("own nonce", 1, |e| e.turn(4 + 256));
    seat.case("piece", 2, |e| e.add(4, 0, Fp::ONE));
    seat.case("piece range", 2, |e| e.put::<Fp>(4, 0, P));
    seat.case("dealt tag", 3, |e| e.turn_tag(1));
    seat.case("sum", 4, |e| e.add(4, 0, Fp::ONE));
    seat.case("coin fit", 5, |e| e.shift(&MOVED_COIN, &[2], 0, 0, one::<Fp>));
    seat.case("coin tag", 5, |e| e.turn_tag(1));
    seat.case("coin fit mod q", 5, |e| e.shift(&MOVED_COIN, &[2], 88, 0, one::<Fq>));
    seat.case("rows tag", 6, |e| e.turn_tag(1));
    seat.case("old fit", 6, |e| e.shift(&rows, &[2], 0, 0, one::<Fp>));
    seat.case("old fit mod q", 6, |e| e.shift(&rows, &[2], 88, 0, one::<Fq>));
    seat.case("new fit", 6, |e| e.shift(&rows, &[5], 0, 0, one::<Fp>));
    seat.case("new fit mod q", 6, |e| e.shift(&rows, &[5], 88, 0, one::<Fq>));
    seat.case("agree", 6, |e| e.tilt(&rows, &[3, 4, 5], 0, 0, Fp::ONE));
    seat.case("agree mod q", 6, |e| e.tilt(&rows, &[3, 4, 5], 88, 0, Fq::ONE));
    seat.case("agree negated", 6, |e| e.negate::<Fp>(&rows, 0, 16));
    seat.case("agree negated mod q", 6, |e| e.negate::<Fq>(&rows, 88, 32));
    seat.case("stored tag", 7, |e| e.turn_tag(1));
    seat.case("stored", 7, |_| {});
}

/// The tests of the layer. The reply of step tagged ends with a tag, and last is the last step.
fn layer(seat: &mut Seat, tagged: usize, last: usize) {
    seat.case("plain task", 0, |e| e.bytes.truncate(e.bytes.len() - 8));
    seat.case("own hash", 1, |e| e.turn(e.listed(e.seat.me)));
    seat.case("another hash", 1, |e| e.turn(e.listed(0)));
    seat.case("short", 2, |e| e.bytes.truncate(e.bytes.len() - 64));
    seat.case("private part", tagged, |e| e.turn_tag(1));
    seat.case("inner tag", tagged, |e| {
        e.turn_tag(1);
        e.rehash();
    });
    for (name, step) in [("sum", 3), ("last sum", last)] {
        seat.case(name, step, |e| {
            e.turn(e.end());
            e.rehash();
        });
    }
    seat.case("last hash", last, |e| e.turn(e.listed(e.seat.me)));
    seat.case("last", last, |_| {});
}

/// The key of the new party at place me with the old party at place a of a resharing. machines gives the machine at each
/// place, of which the first olds are old parties.
fn across(
    (seeds, down): (&Seeds, &Down),
    (machines, olds): (&[usize], usize),
    [a, me]: [usize; 2],
    numbers: &[Vec<u8>],
) -> Vec<u8> {
    let [old, new] = [machines[a], machines[me]];
    let cut = |reply: &[u8], k: usize| -> [u8; 1_568] {
        reply[common_end(reply) + 1_568 * k..][..1_568].try_into().unwrap()
    };
    let (low, high, context) =
        (cut(&down[new][1], a), cut(&down[old][1], me - olds), hash(TASK, &parts(&down[new][0])));
    let half = |to: usize, got: &[u8; 1_568], i: usize, j: usize| -> [u8; 64] {
        let secret = ext::decapsulate(&seeds.get("kem", to, 0), got);
        prf(&secret, PAIR, &[&numbers[i], &numbers[j], &context, &low, &high]).bytes()
    };
    half(new, &low, a, me).iter().zip(half(old, &high, me, a)).map(|(x, y)| x ^ y).collect()
}

/// The numbers in the tags of a resharing from olds parties.
fn numbers(points: &[u8], olds: usize) -> Vec<Vec<u8>> {
    Vec::from_iter(points.iter().enumerate().map(|(place, &i)| vec![i + 128 * (place >= olds) as u8, 0]))
}

/// A resharing from six of seven parties between committees of unequal degree, at the second new party. The list of
/// lower degree takes the higher one, and keeps its value at 0 and the own point.
fn degrees(vectors: &mut Vectors, label: &'static str, [t, to, n]: [usize; 3], set: [u8; 6], run: u64) {
    let (seeds, mut world) = (Seeds::Fixed(label), World::unsealed(7 + n, Seeds::Fixed(label)));
    let (old, new) = (world.committee(t, 0, 7), world.committee(to, 7, n));
    let on = world.keygen(&mut Meter::new(15), &old, 0).ok().unwrap();
    world.count = run - 1;
    let moving = recorded(|meter| world.reshare(meter, &on, 0, &set, &new, 7).ok().unwrap()).1;
    let points = Vec::from_iter(set.into_iter().chain(1..=n as u8));
    let machines = Vec::from_iter(set.iter().map(|&i| i as usize - 1).chain(7..7 + n));
    let start = moves(None, &on, &new, (&seeds, run, 8), false);
    let mut seat = seat("reshare", false, (8, 7), &points, &moving, |_| 0, start);
    seat.numbers = numbers(&points, 6);
    let across = |a| across((&seeds, &moving), (&machines, 6), [a, 7], &seat.numbers);
    seat.keys =
        (0..6).map(across).chain(stored(world.nodes[8].share.as_ref().unwrap(), &points[6..])).collect();
    let lengths = Vec::from_iter((0..6 + n).map(|place| (place, 180)));
    let (rows, places) = (Rows(b"rows", &lengths), Vec::from_iter(if t < to { 0..6 } else { 6..6 + n }));
    let roots: &[u8] = if t < to { &[1, 3] } else { &[2] };
    seat.case("degree", 6, |e| e.bend::<Fp>(&rows, &places, 0, roots));
    seat.case("degree mod q", 6, |e| e.bend::<Fq>(&rows, &places, 88, roots));
    seat.case("rows", 6, |_| {});
    for case in &seat.cases {
        vectors.text(&format!("{label} reshare {}", case.name), &seat.line(case));
    }
}

fn form(vectors: &mut Vectors, sealed: bool) {
    let mut world = if sealed { World::new(8, SEEDS) } else { World::unsealed(8, SEEDS) };
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 3));
    let (on, keying) = recorded(|meter| world.keygen(meter, &old, 0).ok().unwrap());
    let message = framed(b"context", b"message");
    let mut batch = |set: &[u8], k, w| {
        let task = Task::batch(&on, set, 4, k, w).unwrap();
        let (mut batch, down) = recorded(|meter| world.prepare(meter, &on, 0, task.clone()).ok().unwrap());
        let left = batch.left();
        (down, recorded(|meter| world.sign(meter, &mut batch, 0, &task, &left, &message).ok().unwrap()).1)
    };
    let ((preparing, signing), (packing, _)) = (batch(&[1, 3, 4], 0, 0), batch(&[1, 2, 3, 4, 5], 2, 3));
    let moving = recorded(|meter| world.reshare(meter, &on, 0, &[2, 4, 5], &new, 5).ok().unwrap()).1;
    assert_eq!(world.count, 6);
    let share = |machine: usize| world.nodes[machine].share.as_ref().unwrap();

    let generates: Start = Box::new(|task, _, _| {
        let ([a, b, c], kem) = ([3, 4, 5].map(|count| SEEDS.get("keygen", 1, count)), SEEDS.get("kem", 1, 0));
        let (party, message) = if sealed {
            KeyGen::start(&old, &kem, task, &source(&a, 1))?
        } else {
            keygen::KeyGen::start(&old, &kem, task, &[a, b])
                .map(|(party, message)| (KeyGen::unsealed(party, &c), message))?
        };
        Ok((Party::Key(party), message))
    });
    let (all, set, both) = ([1, 2, 3, 4, 5], [1, 3, 4], [2, 4, 5, 1, 2, 3]);
    let narrowed = |step| if step > 18 { 3 } else { 5 };
    let mut seats = vec![
        seat("keygen", sealed, (1, 1), &all, &keying, |_| 5, generates),
        seat("plain", sealed, (2, 1), &set, &preparing, |_| 3, prepares(share(2), 2, 2, sealed)),
        seat("packed", sealed, (1, 1), &all, &packing, narrowed, prepares(share(1), 1, 4, sealed)),
        seat(
            "reshare",
            sealed,
            (6, 4),
            &both,
            &moving,
            |_| 6,
            moves(None, &on, &new, (&SEEDS, 6, 6), sealed),
        ),
        seat(
            "reshare",
            sealed,
            (3, 1),
            &both,
            &moving,
            |_| 6,
            moves(Some(share(3)), &on, &new, (&SEEDS, 6, 3), sealed),
        ),
    ];
    let numbers = numbers(&both, 3);
    (seats[0].keys, seats[1].keys, seats[2].keys) =
        (stored(share(1), &all), stored(share(2), &set), stored(share(1), &all));
    let across = |a| across((&SEEDS, &moving), (&[1, 3, 4, 5, 6, 7], 3), [a, 4], &numbers);
    seats[3].keys = (0..3).map(across).chain(stored(share(6), &both[3..])).collect();
    (seats[4].keys, seats[4].confirms) = (stored(share(3), &both[..3]), false);
    (seats[3].numbers, seats[4].numbers) = (numbers.clone(), numbers);
    if sealed {
        for (seat, [tagged, last]) in seats.iter_mut().zip([[26, 28], [18, 19], [11, 20], [5, 7]]) {
            layer(seat, tagged, last);
        }
        seats[1].case("set of others", 0, |e| e.put_part(4, &[3, 1, 2, 4]));
        seats[4].case("old target", 0, |e| e.turn_part(6, 1));
        seats[4].case("old set of others", 0, |e| e.put_part(4, &[3, 1, 0, 2, 0, 5, 0]));
        seats[1].case("coin fit", 11, |e| e.shift(&COINS, &[2], 0, 0, one::<Fp>));
    } else {
        let cases: [fn(&mut Seat); 5] = [key_generation, plain, packed, takes, gives];
        seats.iter_mut().zip(cases).for_each(|(seat, cases)| cases(seat));
        let start = prepares(share(2), 2, 2, false);
        let ready = move || {
            let mut party = start(&preparing[2][0], &[], false).unwrap().0;
            preparing[2][1..].iter().for_each(|reply| drop(party.round(reply).unwrap()));
            let Party::Batch(_, Some(batch)) = party else { panic!("the batch is ready") };
            batch
        };
        let (batch, down) = (ready(), signing[2].clone());
        let start = hash(SIGN, &[&batch.ch.view, parts(&down[0])[1], &message]);
        let signs: Start = Box::new(move |request, approved, again| {
            let mut batch = ready();
            let mut started = batch.sign(request, approved)?;
            if again {
                started = batch.sign(request, approved)?;
            }
            Ok((Party::Phase(started.0, batch), started.1))
        });
        let mut phase = seat("plain online", false, (2, 1), &set, &keying, |_| 0, signs);
        (phase.outer, phase.keys) = (vec![[0; 2]; down.len()], stored(share(2), &set));
        (phase.views, phase.down) = (views(start, &down, &phase.outer), down);
        let challenges = challenges(&phase, &batch, &message);
        online(&mut phase, &challenges);
        seats.insert(2, phase);
    }

    let cases = Vec::from_iter(seats.iter().flat_map(|seat| seat.cases.iter().map(move |case| (seat, case))));
    let threads = std::thread::available_parallelism().map_or(1, |count| count.get());
    let mut lines = vec![String::new(); cases.len()];
    std::thread::scope(|scope| {
        let share =
            |first: usize| (first..cases.len()).step_by(threads).map(|k| (k, cases[k].0.line(cases[k].1)));
        let all = Vec::from_iter((0..threads).map(|first| scope.spawn(move || Vec::from_iter(share(first)))));
        all.into_iter().flat_map(|thread| thread.join().unwrap()).for_each(|(k, line)| lines[k] = line);
    });
    for ((seat, case), line) in cases.iter().zip(lines) {
        vectors.text(&format!("{} {}", seat.run, case.name), &line);
    }
}

/// The name of the echo in round 4 of the online phase.
fn challenges(seat: &Seat, batch: &Batch, message: &[u8]) -> Vec<u8> {
    let (edit, rows) =
        (Edit { seat, step: 3, bytes: seat.down[3].clone() }, Rows(b"", &[(0, 8_832), (1, 8_832)]));
    let pair = |n: usize| [edit.opened::<Fq>(&rows, 0, n), edit.get::<Fq>(4, n) - edit.opened(&rows, 0, n)];
    let (w, mut name) = (Vec::from_iter((0..3_072).flat_map(pair)), b"gv".to_vec());
    for (attempt, w) in batch.attempts.iter().flatten().zip(w.chunks(1_536)) {
        let pick = moulin_majority::sign::challenge(batch, &batch.key.mu(message), attempt, w).unwrap();
        name.extend(pick.c.iter().map(|c| (c + 3) as u8 % 3));
    }
    name
}

#[test]
fn each_answer_repeats() {
    let head = "The answer of one machine to one changed message of the coordinator, in the runs of messages.txt and messages-sealed.txt.\nEach line gives step, machine, change and answer, and the approved message if it is another one.\nA change lists offset^bytes to XOR in, or it is -n (cut bytes), +n (append zeros), =bytes (the whole message) or none.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/refusals.txt"), head);
    form(&mut vectors, false);
    form(&mut vectors, true);
    degrees(&mut vectors, "wide", [5, 7, 8], [1, 3, 4, 5, 6, 7], 6);
    degrees(&mut vectors, "even", [6, 4, 5], [1, 2, 4, 5, 6, 7], 4);
    vectors.finish();
}
