//! What the memory of a process holds once its member says that it is erased, or was dropped at a deadline,
//! and once it has sealed a message.
#![cfg(target_os = "linux")]
mod common;
#[allow(dead_code)]
#[path = "../../varve/tests/common/memory.rs"]
mod memory;
use common::*;
use harness::seed::Seeds;
use memory::*;
use varve::deal::{Frame, Sharing, coins};
use varve::ext::{self, CAPSULE};
use varve::session::{phase_seed, process_seed};
use varve::setup::TAIL;
use varve::source::Source;
use varve::wire::Digest;
use varve::{Plan, count, field, hash, log, open};
use varve_keys::ring::{self, VECTOR};
use varve_keys::secret::{self, DIGITS, SQUARES};
use varve_keys::{End, Keys, Member, Step};

const KEYS: usize = 2;

fn world() -> World {
    World::new(
        7,
        Plan { views: KEYS, spare: 0, first: 1, every: 1, count: KEYS, timely: true },
        Seeds::Fixed("memory"),
    )
}

/// What party 1 deals, gets and forms in the batch, from the batch seeds of all. Most of it lives inside one call,
/// where no search sees it, so this function checks that it gives the keys and the parts that party 1 posted.
fn points(
    bid: Digest,
    seeds: &[Source],
    tails: &[u16],
    keys: &Keys,
    posted: &[Vec<Vec<u8>>],
) -> Vec<(String, Vec<u8>)> {
    let lens = [(KEYS * (SQUARES + DIGITS)).div_ceil(5), (KEYS * SQUARES).div_ceil(5)];
    let sharings = (0..2).map(|k| Sharing { degree: 2 + 2 * k, len: lens[k], zero: k == 1 }).collect();
    let joined = seeds.iter().map(|seed| ext::kem_key(&count::kem_seed(seed))).collect();
    let frame = Frame { run: bid, n: 7, members: (1..8).collect(), keys: joined, sharings };
    let bound = |i: u16| seeds[i as usize - 1].under(&bid);
    let dk = |j: u16| ext::kem_expanded(&count::kem_seed(&seeds[j as usize - 1]));
    let deal = |i| frame.deal(i, &[bound(i).values(4, 0, lens[0]), Default::default()], &bound(i)).unwrap();
    let made: Vec<_> = (1..8).map(deal).collect();
    let point = |i: u16, j: u16, kind: usize| {
        let made = &made[i as usize - 1];
        let digests: Vec<_> = made.parts.iter().map(|part| log::part_digest(part)).collect();
        let sums = frame.sums(&made.body).unwrap();
        let got = frame.receive(i, j, &digests, &sums, &dk(j), &made.parts[j as usize - 1]);
        if i == j { made.own[kind].to_vec() } else { got.unwrap()[kind].to_vec() }
    };
    let extracted = |j: u16, kind: usize| {
        let rows: Vec<_> = (1..8).map(|i| point(i, j, kind)).collect();
        let powers = |l| (1..8u32).map(|i| i.pow(l) as u16).collect::<Vec<_>>();
        let row = |l| field::combine(&powers(l), &rows, &field::first(7), 0, lens[kind]);
        (0..5).flat_map(row).collect::<Vec<_>>()
    };
    let mut out = Vec::new();
    let mut add = |name: String, values: &[u16]| out.push((name, words(&values[20..36])));
    add("dealt values".into(), &bound(1).values(4, 0, lens[0]));
    add("blinds".into(), &bound(1).values(2, 0, 36));
    for (j, kind) in (1..8).flat_map(|j| [(j, 0), (j, 1)]) {
        add(format!("points from dealer {j}, kind {kind}"), &point(j, 1, kind));
        if j > 1 {
            add(format!("points for member {j}, kind {kind}"), &point(1, j, kind));
            let key = ext::encapsulate(&frame.keys[j as usize - 1], &coins(&bound(1), j)).unwrap().1;
            add(format!("stream to {j}, kind {kind}"), &hash::stream(&bid, kind as u8, 1, j as u8, &key, 64));
        }
    }
    let (a, mut masked) = (extracted(1, 0), extracted(1, 1));
    let values = field::through(&[1, 2, 3], &[a.clone(), extracted(2, 0), extracted(3, 0)], a.len(), 0);
    let squares: Vec<_> = values.iter().map(|&x| field::mul(x, x)).collect();
    let mut list = Vec::new();
    for rank in 0..KEYS {
        let (from, digits) = (rank * SQUARES, KEYS * SQUARES + rank * DIGITS);
        add(format!("points of a, key {rank}"), &a[from..]);
        add(format!("points of zeta, key {rank}"), &masked[from..]);
        (from..from + SQUARES).for_each(|i| masked[i] = field::add(masked[i], field::mul(a[i], a[i])));
        add(format!("points of the squares, key {rank}"), &masked[from..]);
        let roots = secret::inverse_roots();
        let whole = secret::secret(&values[from..], &squares[from..], &roots).unwrap();
        assert!(keys.keys[rank].as_ref().unwrap().open(&secret::pack(&whole)).is_some());
        let mut both = secret::secret(&a[from..], &squares[from..], &roots).unwrap();
        let mut offset = secret::pack(&both);
        add(format!("points of s, key {rank}"), &both);
        add(format!("points of e, key {rank}"), &both[VECTOR..]);
        add(format!("points of pack(s), key {rank}"), &offset);
        add(format!("points of the tail, key {rank}"), &tails[rank * TAIL..]);
        field::sub_assign(&mut offset, &tails[rank * TAIL..]);
        add(format!("points of the offset, key {rank}"), &offset);
        ring::ntt(&mut both);
        add(format!("points of NTT(s), key {rank}"), &both);
        let rho = secret::matrix_seed(&values[digits..digits + DIGITS]);
        let mut vector = ring::matrix_times(&rho, &both[..VECTOR]);
        field::add_assign(&mut vector, &both[VECTOR..]);
        add(format!("points of t, key {rank}"), &vector);
        list.extend([vector, offset].concat());
    }
    let lists = [&masked[..KEYS * SQUARES], &list];
    assert!(made[0].parts == posted[0]);
    assert!(lists.map(|list| open::spread(7, 2, &frame.members, list)) == posted[1..]);
    for j in 2..8 {
        let made = &made[j as usize - 1];
        let from = ext::decapsulate(&dk(1), &made.parts[0][..CAPSULE]).unwrap();
        let to = ext::encapsulate(&frame.keys[j as usize - 1], &coins(&bound(1), j)).unwrap().1;
        out.push((format!("shared key from dealer {j}"), from.to_vec()));
        out.push((format!("shared key to member {j}"), to.to_vec()));
        out.push((format!("coins of the capsule to {j}"), coins(&bound(1), j).to_vec()));
    }
    out
}

#[inline(never)]
fn seal(setup: &varve::Setup, keys: &Keys) -> Vec<u8> {
    keys.keys[0].as_ref().unwrap().seal(setup, b"", &[3; 32], 0, &[4; 32]).unwrap()
}

#[test]
#[ignore = "the child of the test below"]
fn child() {
    let world = world();
    let setup = &world.setup;
    let new = |j: u16| varve::Member::at(setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut first: Vec<_> = (1..8).map(new).collect();
    let (mut replies, mut got) = (vec![Vec::new(); 7], Vec::new());
    while first[0].posted().0 != Some(varve::Step::Show) {
        got.push(log::deliver(&replies, 1));
        let next =
            |(j, m): (u16, &mut varve::Member)| m.round(setup, world.of(j), &log::deliver(&replies, j));
        replies = (1..).zip(&mut first).map(next).collect::<Result<_, _>>().unwrap();
    }
    let carries: Vec<_> = first.iter_mut().map(|m| m.take_carry().unwrap()).collect();
    let table = first[0].table().as_ref().unwrap();
    let root = table.root();
    let tails = carries[0].tails().to_vec();
    let mut second: Vec<_> =
        (1..).zip(carries).map(|(j, c)| Member::new(setup, j, table, c).ok().unwrap()).collect();
    let (mut replies, mut bid, mut posted) = (vec![Vec::new(); 7], [0; 48], Vec::new());
    while second[0].posted().0 != Some(Step::Show) {
        got.push(log::deliver(&replies, 1));
        let next = |(j, m): (u16, &mut Member)| m.round(setup, world.of(j), &log::deliver(&replies, j));
        replies = (1..).zip(&mut second).map(next).collect::<Result<_, _>>().unwrap();
        if second[0].posted().0 == Some(Step::Deal) {
            bid = second[0].posted().1;
        }
        if let (Some(Step::Deal | Step::Spread | Step::SpreadKeys), context) = second[0].posted() {
            posted.push(Draft::of(1, context, &replies[0]).parts);
        }
    }
    got.push(log::deliver(&replies, 1));
    let Ok(End::Keys(keys, _)) = second[0].finish(setup, &got[got.len() - 1]) else { panic!() };
    let (sealed, key) = (seal(setup, &keys), keys.keys[0].as_ref().unwrap());
    let shared = ext::encapsulate(&key.ek, &[4; 32]).unwrap().1;

    let fresh = |j: u16| &world.fresh[j as usize - 1];
    let phase = |j| phase_seed(&process_seed(world.of(j), j, fresh(j), &setup.sid), j, &setup.sid);
    let base = varve_keys::hash::batch(&root, 1, &[0; 16]);
    let seeds: Vec<_> = (1..8).map(|j| Source::new(&phase(j).under(&base).key(8, 0), j, &base)).collect();
    let (phase, batch) = (phase(1), &seeds[0]);
    let set = mldsa::Set::MlDsa87;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &phase.key(6, 0), &mut pk, &mut sk));
    let mut parts = mldsa::encode::sk_decode(set, &sk);
    mldsa::ring::vector_ntt(&mut parts.s1, 7);
    mldsa::ring::vector_ntt(&mut parts.s2, 8);
    mldsa::ring::vector_ntt(&mut parts.t0, 8);
    let mut secrets = vec![
        ("phase seed".to_string(), phase.seed().to_vec()),
        ("batch seed".to_string(), batch.seed().to_vec()),
        ("seed of the batch key".to_string(), count::kem_seed(batch)[..32].to_vec()),
        ("batch key".to_string(), ext::kem_expanded(&count::kem_seed(batch))[64..96].to_vec()),
        ("seed of the signing key".to_string(), phase.key(6, 0).to_vec()),
        ("K of the signing key".to_string(), parts.key.to_vec()),
        ("shared key of a sender".to_string(), shared.to_vec()),
        (
            "mask of a sender".to_string(),
            varve_keys::hash::mask(&shared, &sealed[CAPSULE..CAPSULE + 32]).to_vec(),
        ),
    ];
    secrets.extend(points(bid, &seeds, &tails, &keys, &posted));
    for (name, polys) in [("s1", &parts.s1[..]), ("s2", &parts.s2[..]), ("t0", &parts.t0[..])] {
        for (r, poly) in polys.iter().enumerate() {
            secrets.push((format!("{name}[{r}]"), poly[..64].iter().flat_map(|v| v.to_le_bytes()).collect()));
        }
    }
    hand_over(&got, secrets);
}

/// Runs the member to its end, or through this many rounds. Then it is dropped, unless held is set.
#[inline(never)]
fn play(got: &[Vec<u8>], look: &dyn Fn(&str), rounds: usize, held: bool) {
    let world = world();
    let mut first = varve::Member::at(&world.setup, world.of(1), 1, &world.fresh[0]).unwrap();
    for incoming in &got[..8] {
        first.round(&world.setup, world.of(1), incoming).unwrap();
    }
    let carry = first.take_carry().unwrap();
    let mut member =
        deep(|| Member::new(&world.setup, 1, first.table().as_ref().unwrap(), carry).ok()).unwrap();
    look("control, in the batch");
    for incoming in got[8..got.len() - 1].iter().take(rounds) {
        deep(|| member.round(&world.setup, world.of(1), incoming)).unwrap();
    }
    assert_eq!(member.erased(), rounds >= 9);
    if member.posted().0 == Some(Step::Show) {
        let Ok(End::Keys(keys, _)) = member.finish(&world.setup, &got[got.len() - 1]) else { panic!() };
        deep(|| seal(&world.setup, &keys));
    }
    if !held {
        drop(member);
        return look("dropped");
    }
    look("held");
}

#[test]
fn memory_holds_no_secret_of_the_phase_once_the_member_is_erased() {
    // The ninth post leaves the member erased, and after the tenth a message is sealed.
    for rounds in 0..=10 {
        assert_eq!(left(false, |got, look| play(got, look, rounds, rounds >= 9)), [""; 0], "{rounds}");
    }
    // The controls: the search sees what the member holds after its third and its fourth post.
    let dealt = (1..8).flat_map(|j| [0, 1].map(|kind| format!("points from dealer {j}, kind {kind}")));
    let points =
        ["a, key 0", "a, key 1", "the tail, key 0", "the tail, key 1"].map(|x| format!("points of {x}"));
    let seeds = ["phase seed", "batch seed", "K of the signing key"].map(String::from);
    for (rounds, names) in [(3, dealt.collect()), (4, [&points[..], &seeds].concat())] {
        let held = left(false, |got, look| play(got, look, rounds, true));
        names.iter().for_each(|name| assert!(held.contains(&format!("{name} (heap)")), "{name}"));
    }
}
