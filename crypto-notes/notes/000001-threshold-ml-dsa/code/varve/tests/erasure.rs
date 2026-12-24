//! What the memory of a process holds once its member says that it is erased. A child process runs a session
//! and writes down the deliveries to party 1 and, masked, the secrets of its process. This process then runs
//! the votes of the late party, and party 1 alone on these deliveries, and searches its own memory.
#![cfg(target_os = "linux")]
mod common;
#[path = "common/memory.rs"]
mod memory;
use common::*;
use memory::*;
use varve::deal::{Sharing, coins};
use varve::ext::{self, CAPSULE, VERIFYING};
use varve::session::{phase_seed, process_seed};
use varve::setup::{COIN, Keyring, WIDTH};
use varve::table::{pair, short_key, tag};
use varve::{Member, Step, Table, Voter, count, field, hash, lab, log};
use zeroize::Zeroizing;

const N: usize = 7;
/// The views on which the late party votes, each with the number of helpers whose entries are spoiled.
const VOTES: [(usize, usize); 2] = [(1, 1), (2, 3)];
/// The depths, in rooms of 64 KiB, of a member that is dropped at once, of the voter and of its two fields. Each
/// lies below the reach of the calls that follow it: 3 rooms for the voter, 1 for a field and 11 for the session.
const ROOMS: [u8; 4] = [24, 18, 17, 16];

/// Runs a call at the depth rooms, of which left are still to go, under a mark that stays in a dead frame. A search
/// that finds the mark is a sign that no later call wrote over what this call left.
#[inline(never)]
fn down<T>(rooms: u8, left: u8, call: impl FnOnce() -> T) -> T {
    if left > 0 {
        return deep(|| down(rooms, left - 1, call));
    }
    let mark = hash::part(&[rooms]);
    std::hint::black_box(&mark);
    let value = call();
    std::hint::black_box(&mark);
    value
}

/// The deliveries to party 1 in a session that the last party misses, then the table and its root.
fn deliveries(world: &World) -> Vec<Vec<u8>> {
    let new = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut members: Vec<_> = (1..N as u16).map(new).collect();
    let (mut replies, mut out) = (vec![Vec::new(); N], Vec::new());
    while members[0].posted().0 != Some(Step::Show) {
        out.push(log::deliver(&replies, 1));
        let read = |j: u16| log::deliver(&replies, j);
        let next = |(j, m): (u16, &mut Member)| m.round(&world.setup, world.of(j), &read(j)).unwrap();
        replies = (1..).zip(&mut members).map(next).chain([Vec::new()]).collect();
    }
    let table = members[0].table().as_ref().unwrap();
    out.extend([table.to_bytes(), table.root().to_vec()]);
    out
}

fn table(world: &World, got: &[Vec<u8>]) -> Table {
    let root = got[got.len() - 1][..].try_into().unwrap();
    Table::from_bytes(&world.setup, root, &got[got.len() - 2]).unwrap()
}

/// The values of row u, and the place of the offset of each helper, which its tag follows.
fn entries(world: &World, table: &Table, u: usize) -> (Vec<u16>, impl Fn(usize) -> usize) {
    let (own, m) = (table.head.own_len(&world.setup, u), world.setup.plan.pad_len(u));
    let values = field::unpack(&table.rows[u - 1].to_bytes(), table.head.leaf_len(&world.setup, u));
    (values.unwrap(), move |helper| own + (m + WIDTH) * helper)
}

/// What the late party forms for its votes.
fn voter_secrets(world: &World, table: &Table) -> Vec<(String, Vec<u8>)> {
    let dk = ext::kem_expanded(&hash::kem_seed(&world.seeds.get("secret", N - 1, 0)));
    let mut out = Vec::new();
    for (at, &h) in table.head.helpers.iter().enumerate() {
        let shared = ext::decapsulate(&dk, &table.capsules[CAPSULE * at..CAPSULE * (at + 1)]).unwrap();
        out.push((format!("shared key of helper {h}"), shared.to_vec()));
        for (u, _) in VOTES {
            let (m, key) = (world.setup.plan.pad_len(u), short_key(&table.head.run, u, N as u16, h, &shared));
            let mut both = pair(&table.head.run, u, N as u16, h, m, &key);
            out.push((format!("short key of helper {h} in row {u}"), key.to_vec()));
            out.push((format!("pad of helper {h} in row {u}"), words(&both[3..19])));
            out.push((format!("mask of helper {h} in row {u}"), words(&both[m + 3..m + 19])));
            let (values, offset) = entries(world, table, u);
            field::add_assign(&mut both[..m], &values[offset(at)..]);
            out.push((format!("point of helper {h} in row {u}"), words(&both[3..19])));
        }
    }
    out
}

fn voter(world: &World, table: &Table) -> Voter {
    lab::voter(world.of(N as u16), N as u16, &table.head, &table.capsules).unwrap()
}

/// The late party forms two fields, where some keys do not fit, and sends none.
#[inline(never)]
fn vote(world: &World, table: &Table) {
    let voter = down(ROOMS[1], ROOMS[1], || voter(world, table));
    for (u, spoiled) in VOTES {
        let (mut values, offset) = entries(world, table, u);
        (1..=spoiled).for_each(|next| values[offset(next) - 1] = field::add(values[offset(next) - 1], 1));
        let row = lab::row(&world.setup, &table.head, u, values).unwrap();
        let form = || voter.field(&world.setup, &table.head, &row, u as u64);
        let field = down(ROOMS[u + 1], ROOMS[u + 1], form).map(Zeroizing::new);
        assert_eq!(field.is_some(), spoiled <= world.setup.f);
    }
}

/// The secrets of the process of party 1, by name.
fn secrets(world: &World, got: &[Vec<u8>]) -> Vec<(String, Vec<u8>)> {
    let setup = &world.setup;
    let seed = process_seed(world.of(1), 1, &world.fresh[0], &setup.sid);
    let dk = ext::kem_expanded(&count::kem_seed(&seed));
    let set = mldsa::Set::MlDsa87;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &seed.key(6, 0), &mut pk, &mut sk));
    let mut parts = mldsa::encode::sk_decode(set, &sk);
    mldsa::ring::vector_ntt(&mut parts.s1, 7);
    mldsa::ring::vector_ntt(&mut parts.s2, 8);
    mldsa::ring::vector_ntt(&mut parts.t0, 8);
    let mut out = vec![
        ("process seed".to_string(), seed.seed().to_vec()),
        ("seed of the session KEM key".to_string(), count::kem_seed(&seed)[..32].to_vec()),
        ("session KEM key".to_string(), dk[64..96].to_vec()),
        ("seed of the session signing key".to_string(), seed.key(6, 0).to_vec()),
        ("session signing key: K".to_string(), parts.key.to_vec()),
    ];
    for (name, polys) in [("s1", &parts.s1[..]), ("s2", &parts.s2[..]), ("t0", &parts.t0[..])] {
        for (r, poly) in polys.iter().enumerate() {
            let bytes = poly.iter().flat_map(|v| v.to_le_bytes()).collect();
            out.push((format!("session signing key: all of {name}[{r}]"), bytes));
        }
    }
    let joins = log::read(N, &setup.keys, &setup.sid, Step::Join as u8, 1, &got[1]).unwrap();
    let mut frame = count::frame(N, &setup.sid, 2 * VERIFYING, &joins, &got[1]);
    frame.sharings.push(Sharing { degree: setup.f, len: setup.plan.pairs_len() + COIN, zero: false });
    let mut keys = Keyring::new();
    for join in &joins {
        let at = join.body.from + CAPSULE;
        keys.add(join.sender, ext::phase_key(&got[1][at..at + VERIFYING]).unwrap());
    }
    let deals = log::read(N, &keys, &frame.run, Step::Deal as u8, 1, &got[2]).unwrap();
    let bound = seed.under(&frame.run);
    let mut values = varve::table::pairs(setup, &frame.run, 1, 0, &varve::hash::own(&secret(world)));
    out.push(("own pads".to_string(), words(&values[3..19])));
    values.extend_from_slice(&bound.values(4, 0, COIN));
    let own = frame.deal(1, &[values], &bound).unwrap().own;
    let (held, _) = count::receive(&frame, 1, &dk, own, &deals, &got[2]);
    let shares: Vec<Vec<u16>> = held.iter().map(|h| h.shares.as_ref().unwrap()[0].to_vec()).collect();
    for j in 2..N {
        let part = deals[j - 1].part.unwrap();
        let key = ext::decapsulate(&dk, &got[2][part.from..part.from + CAPSULE]).unwrap();
        out.push((format!("shared key from dealer {j}"), key.to_vec()));
        out.push((format!("coins of the capsule to {j}"), coins(&bound, j as u16).to_vec()));
        let key = ext::encapsulate(&frame.keys[j - 1], &coins(&bound, j as u16)).unwrap().1;
        out.push((format!("shared key to member {j}"), key.to_vec()));
    }
    let miss = N as u16;
    let c5 = bound.key(5, miss);
    let fk = ext::encapsulate(&world.listings[N - 1].encapsulation, &c5).unwrap().1;
    out.push(("coins of the file capsule".to_string(), c5.to_vec()));
    out.push(("shared key of the file".to_string(), fk.to_vec()));
    out.push((
        "short key of the file, row 1".to_string(),
        varve::table::short_key(&frame.run, 1, miss, 1, &fk).to_vec(),
    ));
    let fp = varve::table::pairs(setup, &frame.run, miss, 1, &fk);
    out.push(("pads of the file".to_string(), words(&fp[3..19])));
    let colm =
        field::through(&(1..=setup.t as u16).collect::<Vec<_>>(), &shares, setup.plan.pairs_len(), miss);
    out.push(("column of the missing party".to_string(), words(&colm[3..19])));
    out.push(("blinds".to_string(), words(&bound.values(2, 0, 36)[3..19])));
    out.push(("own part of the coin".to_string(), words(&bound.values(4, 0, COIN)[3..19])));
    for j in 2..N {
        let key = ext::encapsulate(&frame.keys[j - 1], &coins(&bound, j as u16)).unwrap().1;
        let st = varve::hash::stream(&frame.run, 0, 1, j as u8, &key, 64);
        out.push((format!("stream to member {j}"), words(&st[3..19])));
    }
    let column =
        field::through(&(1..=setup.t as u16).collect::<Vec<_>>(), &shares, setup.plan.pairs_len(), 0);
    let mut offset =
        field::through(&(1..=setup.t as u16).collect::<Vec<_>>(), &shares, setup.plan.pairs_len(), 6);
    field::sub_assign(&mut offset, &shares[5]);
    let (phase, tail) = (phase_seed(&seed, 1, &setup.sid), setup.plan.pad_at(SMALL.first) + WIDTH);
    out.push(("seed of the next phase".to_string(), phase.seed().to_vec()));
    out.push(("seed of its signing key".to_string(), phase.key(6, 0).to_vec()));
    out.push(("point of the tail".to_string(), words(&column[tail + 20..tail + 36])));
    let table = table(world, got);
    for u in 1..=setup.plan.rows() {
        let at = setup.plan.pad_at(u) + 5;
        out.push((format!("point of P(0) in row {u}"), words(&column[at..at + 16])));
        let (pad, next, mask) = (setup.plan.pad_at(u), setup.plan.pad_at(u + 1), setup.plan.mask_at(u));
        for j in 0..N - 1 {
            out.push((format!("point of dealer {} in row {u}", j + 1), words(&shares[j][at..at + 16])));
            let tag = tag(&table.head.coin, &shares[j][pad..next], &shares[j][mask..]);
            out.push((format!("point of the tag of dealer {} in row {u}", j + 1), words(&tag[3..19])));
        }
        out.push((format!("point of the offset in row {u}"), words(&offset[at..at + 16])));
    }
    out.extend(voter_secrets(world, &table));
    out.extend(ROOMS.map(|rooms| (format!("mark {rooms}"), hash::part(&[rooms]).to_vec())));
    out
}

fn world(moved: bool) -> World {
    World::new(N, SMALL, harness::seed::Seeds::Fixed(if moved { "moved" } else { "in place" }))
}

fn secret(world: &World) -> [u8; 64] {
    world.seeds.get("secret", 0, 0)
}

#[test]
#[ignore = "the child of the test below"]
fn child() {
    let world = world(case());
    let got = deliveries(&world);
    hand_over(&got, secrets(&world, &got));
}

/// Runs a member to its end or to the step stop, with a search on the way.
#[inline(never)]
fn play(world: &World, got: &[Vec<u8>], look: &dyn Fn(&str), member: &mut Member, stop: Step) {
    for (round, incoming) in got.iter().enumerate() {
        deep(|| member.round(&world.setup, world.of(1), incoming)).unwrap();
        if round == 0 {
            look("control, in the session");
        }
        if member.posted().0 == Some(stop) {
            return;
        }
    }
}

/// The member stays where it was made, or the caller moves it to the heap. One that stops early is dropped, and so
/// is the carry of one that is erased.
#[inline(never)]
fn party(world: &World, got: &[Vec<u8>], look: &dyn Fn(&str), moved: bool, stop: Step) {
    let new = || Member::at(&world.setup, world.of(1), 1, &world.fresh[0]).unwrap();
    drop(down(ROOMS[0], ROOMS[0], new));
    vote(world, &table(world, got));
    let mut member = new();
    if moved {
        let mut boxed = std::hint::black_box(Box::new(member));
        play(world, got, look, &mut boxed, stop);
        if boxed.erased() {
            drop(boxed.take_carry());
        } else {
            drop(boxed);
        }
        return look("erased or dropped");
    }
    play(world, got, look, &mut member, stop);
    assert!(member.erased());
    drop(member.take_carry());
    look("erased");
}

/// The search finds the marks alone. They are wiped before the next case.
#[track_caller]
fn assert_clean(moved: bool, play: impl FnOnce(&[Vec<u8>], &dyn Fn(&str))) {
    let found = ct::wiping::<{ 36 << 16 }, _>(|| left(moved, play));
    assert_eq!(found, [3, 2, 1, 0].map(|k| format!("mark {} (stack)", ROOMS[k])));
}

fn cases() {
    use Step::*;
    assert_clean(false, |got, look| party(&world(false), got, look, false, Gather));
    for stop in [Join, Deal, State, File, Echo, Coin, Spread, Gather] {
        assert_clean(true, |got, look| party(&world(true), got, look, true, stop));
    }
    // The last part of the dealings is lost, so the member lacks a point and erases the others at once.
    assert_clean(false, |got, look| {
        let mut got = got.to_vec();
        *got[2].last_mut().unwrap() ^= 1;
        party(&world(false), &got, look, false, Gather)
    });
    // While it holds its carry, an erased member keeps the tail and the seed of the next phase alone. One that
    // lacks a point keeps no tail.
    for lost in [false, true] {
        let found = left(false, |got, look| {
            let (world, mut got) = (world(false), got.to_vec());
            *got[2].last_mut().unwrap() ^= u8::from(lost);
            let mut member = Member::at(&world.setup, world.of(1), 1, &world.fresh[0]).unwrap();
            play(&world, &got, look, &mut member, Gather);
            assert!(member.erased());
            look("erased, with its carry");
        });
        let kept = ["point of the tail (heap)", "seed of the next phase (heap)"];
        assert_eq!(found, kept[usize::from(lost)..]);
    }
    // The control: the search sees what a member past the echo and the voter hold.
    let held = left(false, |got, look| {
        let world = world(false);
        let mut member = Member::at(&world.setup, world.of(1), 1, &world.fresh[0]).unwrap();
        play(&world, got, look, &mut member, Coin);
        let _voter = voter(&world, &table(&world, got));
        look("held");
    });
    let keys = (1..=5).map(|h| format!("shared key of helper {h}"));
    let points = (1..N).map(|j| format!("point of dealer {j} in row 1"));
    for name in keys.chain(points).chain(["seed of the next phase", "point of the tail"].map(String::from)) {
        assert!(held.contains(&format!("{name} (heap)")), "{name}");
    }
}

#[test]
fn memory_holds_no_secret_of_the_session_once_the_member_is_erased() {
    std::thread::Builder::new().stack_size(4 << 20).spawn(cases).unwrap().join().unwrap();
}
