//! Twins of runs of key generation (specs/rime-earned.md, section 10, "Runs" and "The five rounds"). A twin is a copy of
//! a run, which a second run on the same bytes and the same replies stands for. The cheater reads openings in the first
//! line, and commits in the second to an image that cancels them. Marks lie in the drivers of the crate's tests, which
//! keep (S8): a twin has the disk of its first line, or one as it stood at the copy. Parties count from 0 on small groups
//! and else from 1, but for the last test, where all count from 1.
#[path = "common/earned.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_keys.rs"]
mod kit;
#[path = "common/earned_keys_pieces.rs"]
mod pieces;

use attacks_earned::{compare, source};
use common::fixed;
use harness::Meter;
use harness::seed::Seeds;
use kit::{KEM, POINT, PRIME, Run, Table, image, le2, packed, short, stopped, sum_q, unpacked, xor};
use mldsa::{Poly, Set, Xof, ring};
use rime_earned::fixed_set::{self, Relay};
use rime_earned::groups::run::{KeyGen, Next};
use rime_earned::{Abort, Row, groups, plays, units};

const STORED: &str = include_str!("../results/earned-keys-twins.txt");

/// The image of s less these images.
fn cancelled(set: Set, rho: &[u8], s: &[[i32; 256]], images: &[Vec<Poly>]) -> Vec<Poly> {
    images.iter().fold(image(set, rho, s), |sum, x| sum_q(&sum, x, false))
}
fn judged(pk: &[u8], s1: &[[i32; 256]]) -> &'static str {
    let s1: Vec<Poly> = s1.iter().map(ring::lifted).collect();
    if judge::forges(pk, &s1) {
        "all certify and load, and the cheater forges"
    } else {
        "all certify and load, no forgery"
    }
}

/// Whether the shares of parties 3 to 9 give the first part of the key.
fn held(keys: &common::runs::Keys) -> bool {
    kit::fits(
        keys.group().public_key(),
        &kit::joined(&[3, 4, 5, 6, 7, 8, 9], |i| kit::share(&keys.signer(i))),
    )
}
/// Small groups, 7 of 10, with party 0 corrupt. All parties have the bytes of the first line again, under this count.
fn plant_on_groups(row: u8, count: u32) -> String {
    let (mut first, s) = (Run::first(row, 0).until(4), short("planted", 15, 1));
    let mut second = Run::start(row, 0, |_| (count, 0)).until(3);
    second.open_as(0, &cancelled(Set::MlDsa87, &second.rho(), &s, &first.images()[1..])).unwrap();
    let (one, two) = (first.end(None).unwrap(), second.end(Some(0)).unwrap());
    let got = judged(two.group().public_key(), &s[..7]);
    format!("{got}; seven honest shares give the first key {}, the second {}", held(&one), held(&two))
}
/// The same with one run of party 9, which waits for the reply to round 3 while the first lines of the others open. Its
/// opening comes after the commitment, and bears masks under roots that the cheater lacks.
fn plant_beside_one_run(row: u8) -> String {
    let (mut first, s) = (Run::first(row, 0).until(3), short("planted", 15, 1));
    let (replies, single) = (first.relayed(), first.runs.pop().unwrap());
    first.take(&replies).unwrap();
    let mut second = Run::first(row, 0).until(3);
    second.runs[9] = single;
    second.open_as(0, &cancelled(Set::MlDsa87, &second.rho(), &s, &first.images()[1..])).unwrap();
    let left = sum_q(&image(Set::MlDsa87, &second.rho(), &s), &second.images()[9], true);
    let keys = second.end(Some(0)).unwrap();
    let stays = unpacked(&keys.record[288..], 23, 8) == left;
    format!(
        "{}; t is the planted image plus its opening: {stays}",
        judged(keys.group().public_key(), &s[..7])
    )
}
#[test]
fn twins_of_all_honest_runs_plant_a_key_on_groups() {
    let play = |row| {
        [
            format!("row {row}, twins of all nine honest runs: {}", plant_on_groups(row, 1)),
            format!("row {row}, the same bytes under raised counts: {}", plant_on_groups(row, 2)),
            format!("row {row}, twins but of party 9: {}", plant_beside_one_run(row)),
        ]
    };
    compare("plant on groups", &[215, 216].map(play).concat(), STORED);
}

/// Replicated pieces, 3 of 5, with party 5 corrupt. The copies are made before the reply to round 5.
fn plant_on_pieces(row: u8, how: &str) -> String {
    let (mut first, mut second) = (pieces::Run::start(row, 0), pieces::Run::start(row, 0));
    first.step(0..5).unwrap();
    let echo = first.sent[0].clone();
    first.step(0..5).unwrap();
    if how == "started again on the same disks" {
        let again = common::pieces::start(&mut first.parties[0], &source("run", 0, 0));
        return stopped((1, 1, again.unwrap_err()));
    }
    let (set, own) = (first.row.format(), second.sent[4].clone());
    let s = short("planted", set.params().l + set.params().k, 1);
    let opening = second.commit_to(&cancelled(set, &second.toss().1, &s, &first.images()[..4]));
    if how == "on the same disks" {
        (0..4).for_each(|i| second.parties[i].disk = first.parties[i].disk.clone());
    }
    if how.starts_with("but of party 1") {
        // Its one run has taken the first reply to round 5, so the second line can only relay this echo.
        if how.ends_with("the first commitment") {
            second.sent[4] = own;
        }
        second.relay = None;
        second.step(1..4).unwrap();
        second.sends(&[]);
        second.sent[0] = echo;
        let got = second.step(1..4).map_err(|e| assert_eq!(e.2, Abort::Nobody));
        return format!("the echo of party 1 {}", if got.is_ok() { "passes" } else { "is refused" });
    }
    match second.end(&opening) {
        Ok(keys) => judged(keys.group().public_key(), &s[..set.params().l]).to_string(),
        Err(e) => stopped(e),
    }
}
#[test]
fn twins_of_all_honest_runs_plant_a_key_on_pieces() {
    let play = |row| {
        let ways = [
            "on disks as at the copy",
            "on the same disks",
            "started again on the same disks",
            "but of party 1",
            "but of party 1, on the first commitment",
        ];
        ways.map(|how| format!("row {row}, twins {how}: {}", plant_on_pieces(row, how)))
    };
    compare("plant on pieces", &[213, 214].map(play).concat(), STORED);
}

/// HK and HR of Rime's key generation.
fn framed(head: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = Xof::shake256().with(head.as_bytes()).with(&vec![0; 64 - head.len()]);
    parts.iter().for_each(|p| x.absorb(&[&(p.len() as u64).to_le_bytes(), *p].concat()));
    let mut out = vec![0; len];
    x.finish().squeeze(&mut out);
    out
}
fn view(before: &[u8], round: usize, entries: &[&[u8]]) -> Vec<u8> {
    let digests: Vec<u8> = entries.iter().flat_map(|e| framed("rime/keygen/entry", &[e], 64)).collect();
    framed("rime/keygen/view", &[before, &le2(round), &digests, &[]], 64)
}
const IMAGE: usize = 736 * 6;
/// The holders of row 201 after round 3 on this draw, with the relay and the messages of the three rounds.
fn third(draw: u64) -> (Vec<fixed::Holder>, Relay, Vec<Vec<Vec<u8>>>) {
    let mut all = fixed::holders(&Row::find(201).unwrap(), Seeds::Fixed("cut")).unwrap();
    let mut relay = Relay::new(&all[0].description).unwrap();
    let mut wire: Vec<Vec<_>> =
        vec![(0..3).map(|i| all[i].start(&source("run", i, draw)).unwrap()).collect()];
    for r in 0..2 {
        let replies = relay.round(&wire[r]).unwrap();
        wire.push((0..3).map(|i| fixed::step(&mut all[i], &replies[i], 1).unwrap()).collect());
    }
    (all, relay, wire)
}
/// A fixed set of three. Party 1 cheats, party 2 runs once, and party 3 is copied before the reply to round 3. The
/// cheater holds two pieces from a key of its own, cancels the image of party 3 and plays both places.
fn cut_out(how: &str) -> String {
    let ((mut first, mut relay, mut wire), (mut all, mut second, _)) = (third(0), third(0));
    let replies = relay.round(&wire[2]).unwrap();
    let [own, shown] = [0, 2].map(|i| fixed::step(&mut first[i], &replies[i], 1).unwrap());
    if how == "started again on the same disk" {
        return stopped((1, 3, first[2].start(&source("run", 2, 0)).unwrap_err()));
    }
    let (d, entry) = (all[0].description.clone(), |j: usize| 64 * (2 - j) + 64 * (3 - j) + 64 + IMAGE);
    let one = view(&fixed_set::description_id(&d), 1, &[&wire[0][0], &wire[0][1], &wire[0][2]]);
    let two = view(&one, 2, &[0, 1, 2].map(|j| &wire[1][j][..KEM + 32]));
    let pad =
        |j: usize, seed: &[u8]| framed("rime/earned-65/dkg/image", &[&two, &le2(j + 1), seed], 64 + IMAGE);
    let open = |m: &[u8], j: usize, seed: &[u8]| xor(&m[entry(j) - IMAGE..entry(j)], &pad(j, seed)[64..]);
    let theirs =
        fixed::Keys::make(&mut Meter::new(3), &Row::find(201).unwrap(), Seeds::Fixed("own"), 1).unwrap();
    let [a, b] = [0, 2].map(|i| groups::probe::formed(&theirs.signer(i), 0b111).unwrap().0);
    let both: Vec<[i32; 256]> =
        (0..11).map(|l| std::array::from_fn(|c| ((a[l][c] >> 10) + (b[l][c] >> 10)) as i32)).collect();
    let false_image =
        cancelled(Set::MlDsa65, &[1; 32], &both, &[unpacked(&open(&wire[2][2], 2, &shown), 23, 6)]);
    wire[2][0][entry(0) - IMAGE..entry(0)]
        .copy_from_slice(&xor(&packed(&false_image, 23), &pad(0, &own)[64..]));
    match how {
        "on the same disk" => all[2].marks = first[2].marks.clone(),
        "not copied" => all[2] = first.remove(2),
        _ => (),
    }
    let replies = second.round(&wire[2]).unwrap();
    let mut fourth = vec![own, fixed::step(&mut all[1], &replies[1], 1).unwrap(), shown];
    if how != "not copied" {
        assert!(all[2].run.is_some());
        match fixed::step(&mut all[2], &replies[2], 1) {
            Ok(m) => fourth[2] = m,
            Err(e) => return stopped((4, 3, e)),
        }
    }
    let replies = second.round(&fourth).unwrap();
    let coins: Vec<u8> = wire[1].iter().flat_map(|m| m[KEM..KEM + 32].to_vec()).collect();
    let sid = &framed("rime/earned-65/dkg/rho", &[&one, &coins], 96)[32..];
    let ids = (0..3).flat_map(|j| wire[2][j][64 * (2 - j)..entry(j) - 64 - IMAGE].to_vec()).collect();
    let images = (0..3).rev().flat_map(|j| open(&wire[2][j], j, &fourth[j])).collect();
    let public = [vec![1; 32], sid.to_vec(), ids, images].concat();
    let three = view(&two, 3, &[0, 1, 2].map(|j| &wire[2][j][..entry(j)]));
    let four = view(&three, 4, &[&fourth[0], &fourth[1], &fourth[2]]);
    let digest = framed("rime/keygen/public", &[&public], 64);
    let gid = framed("rime/keygen/group", &[&fixed_set::description_id(&d), &four, &digest], 64);
    let (boxed, identity) = ([0; 32 * 4 + 65], framed("rime/keygen/identity", &[&all[0].seed], 32));
    let text = framed("rime/keygen/certify", &[&gid, &le2(1), &boxed], 64);
    let signature = rime::parts::sign(&identity.try_into().unwrap(), b"rime/keygen/certify", &text, &[0; 32]);
    let mut fifth = vec![[&boxed[..], &signature.unwrap()].concat()];
    fifth.extend([1, 2].map(|i| fixed::step(&mut all[i], &replies[i], 1).unwrap()));
    let data = [&(d.len() as u32).to_le_bytes()[..], &d, &four, &public, &fifth.concat()].concat();
    if fixed_set::recover(&all[1].seed, &d, &data).err() == Some(Abort::Nobody) {
        return "party 2 refuses the certifications".to_string();
    }
    let signer = |i: usize| {
        if i == 1 {
            return fixed_set::recover(&all[1].seed, &d, &data).unwrap();
        }
        let mut s = theirs.signer(i);
        *plays::group_of(&mut s) = *fixed_set::group(&d, &data).unwrap();
        units::session::reseal(&mut s);
        s
    };
    let mut table = Table::new(fixed_set::group(&d, &data).unwrap(), &[0, 1, 2], 0, signer);
    let n = table.signs(b"approved by party 2 alone", 6, true, &[]);
    format!("all certify, and party 2 and the cheater give {n} signature without party 3")
}
#[test]
fn a_twin_cuts_its_party_out_of_the_key_of_a_fixed_set() {
    let ways =
        ["on a disk as at the copy", "on the same disk", "started again on the same disk", "not copied"];
    compare("cut out", &ways.map(|how| format!("row 201, party 3 {how}: {}", cut_out(how))), STORED);
}

/// The disk of party 9. Its host raises the count before a start, and files a string under kid where none stands.
#[derive(Clone, Default)]
struct Disk {
    count: u32,
    strings: Vec<([u8; 64], Vec<u8>)>,
}
impl Disk {
    fn start(&mut self, run: &Run, draw: u64) -> (Box<KeyGen>, Vec<u8>) {
        self.count += 1;
        KeyGen::start(&run.own[9], &run.description, self.count, &source("run", 9, draw)).unwrap()
    }
    fn file(&mut self, kid: &[u8; 64], string: &[u8]) -> Vec<u8> {
        self.strings.push((*kid, string.to_vec()));
        self.strings.iter().find(|x| x.0 == *kid).unwrap().1.clone()
    }
}
/// After a run at 7 of 10, party 9 runs again on the recorded replies, where party 0 moves its point by a vector with
/// this bound and the coordinator puts the new digests and coin into the lists. A copy in memory is one from the start of
/// the first run.
fn replayed(how: &str, bound: i32) -> String {
    let (mut run, offset) = (Run::first(206, 0).until(3), short("offset", 7, bound));
    let sent = run.sent[0].clone();
    run.shift_point(0, 9, 1, &offset);
    let (at, moved) = (run.point(0, 9).unwrap(), std::mem::replace(&mut run.sent[0], sent));
    let mut run = run.until(4);
    let (mut keys, mut disk) = (run.end(None).unwrap(), Disk::default());
    let (backup, copy) = (disk.clone(), disk.start(&run, 0));
    disk.file(&keys.kid, &keys.strings[9]);
    if how.contains("restored") {
        disk = backup;
    }
    let (mut twin, mut out) =
        if how.contains("copy") { copy } else { disk.start(&run, u64::from(how.contains("new"))) };
    run.got[2][9][640..640 + POINT + 32].copy_from_slice(&moved[at..at + POINT + 32]);
    for r in 0..3 {
        run.got[r][9][576..640].copy_from_slice(&out[..64]);
        match twin.reply(&run.got[r][9]) {
            Ok(Next::Round(k, next)) => (twin, out) = (k, next),
            other => return stopped((r + 2, 9, other.err().unwrap())),
        }
    }
    let (Ok(Next::Certified(done)), old) = (twin.reply(&run.got[3][9]), kit::share(&keys.signer(9))) else {
        panic!("the end")
    };
    keys.strings[9] = disk.file(done.kid(), done.string(&keys.host_keys[9]).unwrap().bytes());
    let new = kit::share(&keys.signer(9));
    assert!(new == old || new == kit::plus(&old, 1, &offset, PRIME));
    let which = if new == old { "the first share" } else { "the share plus the offset" };
    format!("{which} loads under the first certificate; seven honest shares give the key {}", held(&keys))
}
#[test]
fn a_replayed_run_loads_another_share_under_the_true_certificate() {
    let ways = [
        ("the same bytes on a restored disk", 500_000),
        ("the same bytes on a restored disk", 0),
        ("new bytes on a restored disk", 500_000),
        ("the same bytes on the same disk", 500_000),
        ("a copy in memory on the same disk", 500_000),
    ];
    let line = |(how, bound)| format!("row 206, {how}, offset up to {bound}: {}", replayed(how, bound));
    compare("another share", &ways.map(line), STORED);
}

/// In round 1 the network hands the relay a message of an earlier run on the description in place of that of the second
/// party, and the relay takes it. On pieces this party keeps its run and then gets the true list.
#[test]
fn a_message_of_an_earlier_run_ends_or_stalls_a_run() {
    let play = |draw: u64| {
        let name = if draw == 1 { "late" } else { "true" };
        let word = |x: Result<(), kit::Stop>| x.map_or_else(stopped, |()| "all go on".to_string());
        let (mut all, old) =
            (fixed::holders(&Row::find(201).unwrap(), Seeds::Fixed("cut")).unwrap(), third(draw).2);
        let mut sent: Vec<_> = (0..3).map(|i| all[i].start(&source("run", i, 0)).unwrap()).collect();
        sent[1].clone_from(&old[0][1]);
        let replies = Relay::new(&all[0].description).unwrap().round(&sent).unwrap();
        let step = |i: usize| fixed::step(&mut all[i], &replies[i], 1).map(drop).map_err(|e| (2, i + 1, e));
        let one = format!("row 201, {name}: {}", word((0..3).try_for_each(step)));
        let (mut run, old) = (Run::first(205, 0), Run::start(205, 0, |_| (1, draw)));
        run.sent[1].clone_from(&old.sent[1]);
        let replies = run.relayed();
        let three = format!("row 205, {name}: {}", word(run.take(&replies).map_err(|e| (e.0, e.1 + 1, e.2))));
        let (mut run, mut old) = (pieces::Run::begin(204, 0), pieces::Run::begin(204, draw));
        let (list, mut relay) = (run.sent.concat(), run.relay.take().unwrap());
        run.sent[1].clone_from(&old.sent[1]);
        let (first, reply) = (relay.takes(2, &run.sent[1]), relay.round(&run.sent).unwrap());
        old.step(0..5).unwrap();
        let mut step = |i: usize, b: &[u8]| common::pieces::step(&mut run.parties[i], b, 1);
        let next: Vec<_> = (0..5).map(|i| step(i, &reply).or_else(|_| step(i, &list)).unwrap()).collect();
        let refuse = |i| step(i, &next.concat()).map_err(|e| assert_eq!(e, Abort::Nobody)).is_err();
        let waiting = (0..5).map(refuse).filter(|&x| x).count();
        assert!(run.parties.iter().all(|p| p.run.is_some()) && relay.takes(1, &next[0]));
        let second = relay.takes(1, &old.sent[0]);
        let taken = format!("the relay takes it in round 1 {first}, in round 2 {second}");
        [one, three, format!("row 204, {name}: {taken}; {waiting} of 5 refuse the list of round 2 and wait")]
    };
    compare("message of an earlier run", &[1, 0].map(play).concat(), STORED);
}
