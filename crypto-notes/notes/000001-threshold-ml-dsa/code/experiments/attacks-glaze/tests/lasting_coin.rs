//! A write of marks that shows the verdict gives a cheater the digits of its pair in glaze-lasting, and nine digits pass
//! a false coin. All parties run the signers of the crate at 5 of 5, on a dealt key and dealt stores of rank 1 with
//! digits of 3 bits. Party 0 is honest. The coordinator and the four other signers are corrupt.
//!
//! The file of marks of party 0 lies on a disk that fails just if the bytes are new, and its count lies elsewhere. So a
//! wrong guess ends in a stop that leaves the old list. With the digits the coordinator moves the last opening of an
//! attempt that lies under the window, and party 1 moves its message of Check by the errors of the claims. These pools
//! run on a sound disk. The play ends at one released answer.
#![cfg(feature = "lasting")]
#[allow(dead_code)]
#[path = "lasting_pool/desk.rs"]
mod desk;
#[allow(dead_code)]
#[path = "../../../glaze/lasting/support/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "lasting_pool/moves.rs"]
mod moves;

use attacks_glaze::report;
use desk::{Run, Seat, World, each};
use glaze::params::UNITS_PER_LN2;
use glaze_joined::sign::Approval;
use glaze_joined::wire;
use glaze_lasting::check;
use glaze_lasting::claims::Lanes;
use glaze_lasting::coordinator::{Block, Pool, commit_request};
use glaze_lasting::layout::Layout;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::params::{COLUMNS, DEGREE, FREE, Form, GAPS};
use glaze_lasting::program::Program;
use glaze_lasting::ring::Vectors;
use glaze_lasting::sign::Step;
use glaze_lasting::zq::{self, Zq};
use glaze_lasting::{store, strings};
use moulin_core::field::Fp;
use moulin_core::pack::{read_values, write_values};
use moves::{Held, agree};

const SET: [usize; 5] = [0, 1, 2, 3, 4];

/// The file of marks of party 0, and the test on old and new list that a write must pass.
struct Disk(Vec<u8>, fn(&[u8], &[u8]) -> bool);

impl Disk {
    fn write(&mut self, list: &[u8]) -> bool {
        let passes = self.1(&self.0, list);
        if passes {
            self.0 = list.to_vec();
        }
        passes
    }
}

/// Whether the sample host leaves the bytes of its file as they were when it writes the new list over the old one.
fn same_at_the_host(old: &[u8], new: &[u8]) -> bool {
    let path = std::env::temp_dir().join(format!("lasting-coin-{}", std::process::id()));
    let mut disk = host::Disk::folder(&path, [0, 0]).expect("a folder");
    let [old, new] = [old, new].map(|x| {
        disk.write("marks", x).expect("a write");
        std::fs::read(path.join("marks")).expect("a file")
    });
    std::fs::remove_dir_all(&path).expect("a folder");
    old == new
}

/// One bet on a digit, at a new process of party 0 on this disk. It tells whether party 0 sends its products.
fn bet(w: &World, disk: &mut Disk, count: u64, c: usize, guess: u16) -> Result<bool, String> {
    let (mut seats, pairs, request) = (w.seats(), w.pairs(1), w.request(&w.seat(1), 1, 1));
    let (loaded, write) = store::load(&w.member(0), &w.disks[0][0], &disk.0).expect("a store");
    disk.write(write.bytes()).then_some(()).ok_or("no load")?;
    let party = &mut seats[0];
    party.loaded = loaded;
    party.loaded.written(write).expect("a report");
    let started = party.signer.start(&party.loaded, &request, &Pool::new(&request).1, count, &[1; 64]);
    started.map_err(|why| format!("{why:?}"))?;
    let mut run = Run::start(&mut seats, &request, |p| (count, p as u8 + 1));
    run.upto(&mut seats, 1).expect("samples");
    let (digest, size) = (seats[1].signer.seen().1, zq::bytes(COLUMNS * 5 + GAPS) + 32);
    let at = run.open()[1].len() - 4 * size;
    let bend = |d: &mut [Zq]| d[COLUMNS * 5 + c - FREE] += Zq::ONE;
    moves::rehand(&pairs, 0, (1, &digest), &mut run.open()[1][at..at + size], bend, &[]);
    run.upto(&mut seats, 5).expect("openings");
    let (n, digest, cheater) = ((at - 368) * 8 / 75, seats[1].signer.seen().1, &mut seats[1]);
    let a = Vectors::new(cheater.loaded.name(), &run.hub.public().sid, n / DEGREE, 1);
    let on =
        (zq::lagrange(&SET, 1, 0), &cheater.loaded.facing(0).0.tags, cheater.signer.session().inner().0[5]);
    let mut tags = moves::early(&a, &Matrix::read(&run.toss(1), n), &run.toss(2), on, 5).1;
    tags[c] -= Zq::from_u64(guess as u64);
    let part = run.open()[1].len() / 4;
    moves::reopen(&pairs, 0, &digest, &mut run.open()[1][..part], &[Zq::ZERO; COLUMNS], tags);
    let (reply, party) = (run.close()[0].clone(), &mut seats[0]);
    let Ok(Step::Write(write)) = party.signer.round(&mut party.loaded, &reply) else {
        panic!("a write is owed")
    };
    Ok(disk.write(write.bytes()) && party.written(write).is_ok())
}

/// Guesses in rising order on one column. An error tells what ended the search.
fn search(w: &World, takes: fn(&[u8], &[u8]) -> bool, k: usize) -> Result<u16, String> {
    let mut disk = Disk(w.disks[0][1].clone(), takes);
    for guess in 0..7 {
        if bet(w, &mut disk, (8 * k) as u64 + guess as u64, FREE + k, guess)? {
            return Ok(guess);
        }
    }
    Ok(7)
}

fn plain(x: glaze_proof::Fp) -> Fp {
    Fp::reduce(x.to_u64())
}

/// A pool of four blocks, and a call on an attempt under the window. Party 1 uses these digits toward party 0, if any.
fn false_coin(w: &World, count: u64, moved: bool, digits: Option<&[u16]>) -> String {
    let (g, mut seats, score) = (&w.group, w.seats(), &w.group.follows.score);
    let shape = Layout::new(2, 4, 1, g.row.core.chain, g.row.comb, true).expect("a layout");
    let (request, n, far) = (w.request(&seats[1], 4, 1), shape.plan(5).opened.len(), g.follows.far);
    let mut run = Run::start(&mut seats, &request, |p| (count, p as u8 + 1));
    run.upto(&mut seats, request.rounds() - 1).expect("the last openings");
    let (public, approved) = (run.hub.public(), Approval { key: &g.digest, set: &SET, message: b"m" });
    let last = |k: usize| {
        run.sent.last().expect("a round").iter().fold(Fp::ZERO, |x, m| x + read_values::<Fp>(m)[k])
    };
    let scored = |b: usize| {
        let cells = each(&mut seats, |_, x| {
            x.signer.commit(&x.loaded, &commit_request(&public, b), &[7; 32]).expect("cells")
        });
        let mut block = Block::new(g, &public, b, &cells).expect("a block");
        let ask = block.reveal_request();
        assert!(block.take_seeds(
            b"m",
            &each(&mut seats, |_, x| x.signer.reveal(&x.loaded, &ask, &approved).expect("a seed"))
        ));
        let ask = block.score_request((0..2).map(|k| block.steer(k)).collect());
        let scores = each(&mut seats, |_, x| x.signer.score(&x.loaded, &ask, &[8; 32]).expect("scores"));
        assert!(block.take_scores(&scores));
        let of = |k: usize| Vec::from_iter(scores.iter().map(|s| wire::get_fps(s, 2).expect("scores")[k]));
        let value = |k| of(k).into_iter().fold(last(2 * b + k), |x, s| x + plain(s)).centred();
        let k = (0..2).find(|&k| value(k) < score.level && block.steer(k).is_some())?;
        Some((b, k, value(k), of(k), block))
    };
    let (b, k, value, scores, mut block) = (0..4).find_map(scored).expect("an attempt under the window");
    let (by, attempt) = (Fp::from_i64(score.level + score.window / 4 - value), 2 * b + k);
    let mut own = read_values::<Fp>(&run.open()[1])[..8].to_vec();
    own[attempt] = own[attempt] + if moved { by } else { Fp::ZERO };
    run.open()[1] = write_values(&own);
    run.upto(&mut seats, request.rounds()).expect("a ready pool");
    let record = |less: Fp| {
        let squares = read_values::<Fp>(&run.replies[6][1])[..8 * shape.sources()].to_vec();
        let mut program = Program::start(&shape, far, &[], &[], false, squares).expect("a program");
        (0..=shape.rounds())
            .for_each(|r| program.take(&read_values::<Fp>(&run.replies[7 + r][1])[..shape.openings(r)]));
        let mut record = program.record();
        let at = attempt * (shape.masks() + 1) + shape.masks();
        record.opened[at] = record.opened[at] - less;
        record
    };
    let proved = each(&mut seats, |_, x| x.signer.prove(&x.loaded, &block.prove_request(k, 0), &[9; 32]));
    let proved = match proved.into_iter().collect::<Result<Vec<_>, _>>() {
        Ok(all) => all,
        Err(why) => return format!("{why:?}"),
    };
    let ask = block.weigh_request(&run.hub, &proved).expect("a request");
    let ((_, dg, [toss, _]), bound) =
        (seats[1].signer.seen(), wire::arrays::<64>(&block.reveal_request()[12..])[0]);
    let content = strings::content(&public.sid, &toss, b, &SET, &glaze::fips::mu(&g.public, b"m"), &bound);
    let (first, (links, sums)) =
        (strings::first_view(&content, &dg, k, 0, &scores), ask[12..].split_at(5 * 22));
    let share =
        |l: usize, j: usize| plain(wire::get_fps(&links[22 * l..22 * (l + 1)], 4).expect("a share")[j]);
    let link = [0, 1, 2, 3].map(|j| (0..5).fold(Fp::ZERO, |x, l| x + share(l, j)));
    let (lambda, df) = (strings::lambda(&toss, attempt).map(plain), read_values::<Fp>(sums));
    let [claims, truth] = [record(Fp::ZERO), record(by)].map(|x| {
        Lanes::new(&shape, far, &x, attempt, 0, &first).claims(
            &shape,
            &x,
            &df[..Lanes::count(&shape)],
            &lambda,
            &link,
        )
    });
    let errors = Vec::from_iter(claims.iter().zip(&truth).map(|(x, y)| x.value - y.value));
    let cx =
        check::context(&strings::second_view(&first, links, &[], sums), 0, &claims, n).expect("a context");
    // The cheaters' own processes would refuse too, so each gets such a message on its own digits.
    let turns = [(1, 0), (1, 2), (1, 3), (1, 4), (2, 1)].map(|(from, to): (usize, usize)| {
        let (x, all) = (to - (to > from) as usize, seats[from].signer.session().inner().0);
        (from, to, x, [4, 5].map(|e| all[2 * x + e].to_vec()))
    });
    let mut weighed = each(&mut seats, |_, x| x.signer.weigh(&x.loaded, &ask).expect("a message"));
    for (from, to, x, fresh) in turns {
        let theirs = |to: usize| &seats[to].loaded.facing(from).1.held.digits[FREE..];
        let Some(digits) = (if to == 0 { digits } else { Some(theirs(to)) }) else { continue };
        let (own, size) = (&seats[from].loaded, check::bytes(5));
        let vectors = Vectors::new(own.name(), &public.sid, n / DEGREE, 1);
        let held = Held { own, weight: zq::lagrange(&SET, from, 0), vectors, to, fresh };
        let part = &mut weighed[from][size * x..size * (x + 1)];
        moves::false_check(&w.pairs(from), &held, &cx, (n, &claims, &errors), digits, part);
    }
    let asks = block.answer_requests(&run.hub, &weighed).expect("requests");
    let answer =
        |p: usize, x: &mut Seat| x.signer.answer(&mut x.loaded, &asks[p]).and_then(|write| x.written(write));
    let end = match each(&mut seats, answer).into_iter().collect::<Result<Vec<_>, _>>() {
        Ok(all) => match block.combine(k, &all) {
            Some(x) if harness::stock::verifies(&g.public.pk, b"", b"m", &x) => "a stock signature".into(),
            _ => "answers, and no signature".into(),
        },
        Err(why) => format!("{why:?}"),
    };
    let under = (score.level - value) as f64 * std::f64::consts::LN_2 / UNITS_PER_LN2 as f64;
    format!("{under:.2} nat under the level: {end}, marks {:?}", seats[0].loaded.marked().expect("written"))
}

#[test]
fn a_write_that_shows_the_verdict_gives_digits_and_a_false_coin() {
    let w = &World::new(Form::small(1, 3));
    let truth = w.seat(0).loaded.facing(1).1.held.digits[FREE..].to_vec();
    let mut digits = std::thread::scope(|s| {
        let running = Vec::from_iter((0..GAPS).map(|k| s.spawn(move || search(w, |old, new| old == new, k))));
        Vec::from_iter(running.into_iter().map(|t| t.join().expect("a search ends").expect("a digit")))
    });
    report("the list alone on the disk", &format!("digits {}", agree(&digits, &truth)), "digits 9 of 9");
    let k = digits.iter().position(|&x| x > 1).expect("a digit");
    report(
        "control, a disk that takes all writes",
        &format!("{:?}", search(w, |_, _| true, k)),
        "Err(\"Marked\")",
    );
    report(
        "control, the write of the sample host",
        &format!("{:?}", search(w, same_at_the_host, k)),
        "Err(\"no load\")",
    );
    let signed = "0.65 nat under the level: a stock signature, marks []";
    report("a call under the window", &false_coin(w, 200, true, Some(&digits)), signed);
    report("control, the last opening as sent", &false_coin(w, 200, false, None), "State");
    let refused = "0.46 nat under the level: LaneClass, marks []";
    report("control, a true message of Check", &false_coin(w, 201, true, None), refused);
    digits[4] ^= 1;
    let marked = "0.16 nat under the level: Column, marks [1]";
    report("control, one digit wrong", &false_coin(w, 202, true, Some(&digits)), marked);
}
