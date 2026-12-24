//! What a restart takes from a disk: only whole bytes of this version, purpose and party, whose values pass their
//! tests again.
mod by_hand;
mod common;

use by_hand::*;
use nunatak_stateless::keygen::disk::{HEAD, NAMED};

/// Parties 0, 1 and 2 finish on the list of dealers 0 and 1.
fn finished(s: &Setup) -> (Vec<Party>, Ended, Listed) {
    let mut parties = s.parties();
    let list = s.list(0, 1);
    let e = run(s, &mut parties, &list, [0, 1, 2]).unwrap();
    for j in 0..3 {
        deliver(&mut parties[j], j, &e.finals, &e.given).unwrap();
    }
    (parties, e, list)
}

#[test]
fn a_whole_disk_comes_back_with_the_same_keys_and_bytes() {
    let s = Setup::new();
    let (parties, _, _) = finished(&s);
    for j in 0..4 {
        let bytes = parties[j].disk().encode();
        let back = s.restore(j, &bytes).unwrap();
        assert_eq!(back.disk().encode(), bytes);
        assert_eq!(back.stored(), parties[j].stored());
        assert_eq!(back.published(), parties[j].published());
    }
}

#[test]
fn one_flipped_bit_anywhere_is_refused_and_so_is_a_cut() {
    let s = Setup::new();
    let (parties, _, _) = finished(&s);
    let good = parties[0].disk().encode();
    let places = (0..HEAD + 400).step_by(7).chain((HEAD + 400..good.len()).step_by(1999));
    for at in places.chain([good.len() - 65, good.len() - 1]) {
        let mut bad = good.clone();
        bad[at] ^= 1 << (at % 8);
        assert_eq!(s.restore(0, &bad).err(), Some(Abort::Key), "place {at}");
    }
    for n in [0, 1, HEAD - 1, HEAD, HEAD + 63, HEAD + 64, good.len() / 2, good.len() - 64, good.len() - 1] {
        assert_eq!(s.restore(0, &good[..n]).err(), Some(Abort::Key), "length {n}");
    }
    assert!(s.restore(0, &[&good[..], &[0]].concat()).is_err());
    assert!(s.restore(0, &good).is_ok());
}

/// Each change is made before the digests are taken, so that it meets the tests behind them.
#[test]
fn a_changed_value_under_true_digests_is_refused() {
    let s = Setup::new();
    let (parties, _, _) = finished(&s);
    type Change = (&'static str, fn(&mut Disk));
    let changes: Vec<Change> = vec![
        ("a byte of the commits", |d| d.committed.as_mut().unwrap().bytes.b[1][3][7] ^= 0x10),
        ("an own byte of the commits", |d| d.committed.as_mut().unwrap().bytes.b[0][1][0] ^= 1),
        ("a byte of the mark", |d| d.marked.as_mut().unwrap().bytes.b[1][2][31] ^= 1),
        ("a header of the mark", |d| d.marked.as_mut().unwrap().list[0].sig[9] ^= 1),
        ("a header of the commits", |d| d.committed.as_mut().unwrap().list[1].sig[9] ^= 1),
        ("an accept", |d| d.marked.as_mut().unwrap().certificate.accepts[1].1[9] ^= 1),
        ("the coordinator's signature", |d| d.marked.as_mut().unwrap().certificate.sig[9] ^= 1),
        ("the coordinator's name", |d| d.named[0][0] ^= 1),
        ("a commit", |d| d.committed.as_mut().unwrap().commits[2].1[9] ^= 1),
        ("no commits", |d| d.committed = None),
        ("a square", |d| d.last.as_mut().unwrap().replies[0][5] ^= 1),
        ("a masked cube", |d| d.last.as_mut().unwrap().replies[1][5] ^= 1),
        ("a value of rho", |d| d.last.as_mut().unwrap().replies[2][VALUES] ^= 1),
        ("a value of t", |d| d.last.as_mut().unwrap().replies[3][5] ^= 1),
        ("a short reply", |d| d.last.as_mut().unwrap().replies[2].truncate(9)),
        ("the own final signature", |d| {
            let last = d.last.as_mut().unwrap();
            last.finals.retain(|f| f.0 != 0);
            last.finished = false;
        }),
        ("an end on two final signatures", |d| d.last.as_mut().unwrap().finals.truncate(2)),
        ("another final signature", |d| d.last.as_mut().unwrap().finals[1].1[9] ^= 1),
        ("a signer twice", |d| {
            let finals = &mut d.last.as_mut().unwrap().finals;
            finals[2] = finals[1].clone();
        }),
        ("a key tag", |d| d.last.as_mut().unwrap().tags[1][2][77][3] ^= 1),
        ("a digest of key tags", |d| d.last.as_mut().unwrap().sums[1][2].as_mut().unwrap()[0] ^= 1),
        ("a part's draw number", |d| d.parts[1].as_mut().unwrap().draw = seeds::DRAWS),
        ("the draw number", |d| d.draw = seeds::DRAWS),
        ("too many names", |d| d.named.resize(NAMED + 1, [1; 64])),
    ];
    for (name, change) in changes {
        let mut disk = common::copied(&parties[0]);
        change(&mut disk);
        assert_eq!(s.restore(0, &disk.encode()).err(), Some(Abort::Key), "{name}");
    }
    let mut disk = common::copied(&parties[0]);
    disk.named.resize(NAMED, [1; 64]);
    disk.parts[1].as_mut().unwrap().draw = seeds::DRAWS - 1;
    assert!(s.restore(0, &disk.encode()).is_ok());
    let last = disk.last.as_mut().unwrap();
    last.finals.truncate(2);
    last.finished = false;
    assert!(s.restore(0, &disk.encode()).unwrap().stored().is_none());
}

/// On a false forward of party 0, party 2 would show the seed of its key, and party 3 would read the seed that it
/// lacks. A restart refuses a flipped byte, and a forward tests each byte again.
#[test]
fn a_flipped_byte_is_never_forwarded() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let (mut parties, _, list) = finished(&s);
    let keys = Keys::decode(&parties[0].stored().unwrap()).unwrap();
    let mut disk = common::copied(&parties[0]);
    disk.committed.as_mut().unwrap().bytes.b[1][3][7] ^= 0x10;
    assert!(s.restore(0, &disk.encode()).is_err());
    // From the head of that disk the party holds its own bytes alone, and forwards nothing.
    let forward = Request::Forward { list: list.clone(), hello: s.hellos[2].clone() };
    let mut lost = Party::after_loss(0, &s.purpose, &s.secrets[0], &disk.encode()).unwrap();
    assert_eq!(ask(&mut lost, &forward).err(), Some(Abort::Order));
    // From its true disk it forwards true bytes, which draw no complaint. They do hold the key's last seed.
    let mut back = s.restart(0, &parties[0]);
    let Ok(Reply::Forward(f)) = ask(&mut back, &forward) else { panic!("a forward") };
    let shown =
        Request::List { list: list.clone(), deals: vec![], forwards: vec![f.clone()], windows: vec![] };
    assert!(matches!(ask(&mut parties[2], &shown), Ok(Reply::Accept { .. })));
    let body = open_forward(&pi, &seeds::kem_seed(&s.sigmas[2], 0, 0), &f);
    assert!(forges(&key_with_forward(&s, &list, &body).unwrap(), &keys));
}

#[test]
fn a_disk_of_another_purpose_party_or_version_is_refused() {
    let s = Setup::new();
    let (parties, _, _) = finished(&s);
    let disk = parties[0].disk().encode();
    let mut other = s.purpose.clone();
    other.task = b"another task".to_vec();
    other.identities.swap(2, 3);
    assert_eq!(Party::restore(0, &other, &s.secrets[0], &disk).err(), Some(Abort::Key));
    assert_eq!(Party::after_loss(0, &other, &s.secrets[0], &disk).err(), Some(Abort::Key));
    assert_eq!(s.restore(1, &disk).err(), Some(Abort::Key));
    assert_eq!(Party::after_loss(1, &s.purpose, &s.secrets[1], &disk).err(), Some(Abort::Key));
    // A disk of another version, under the digests of that version, beside this purpose and beside its own.
    let mut later = common::copied(&parties[3]);
    later.rules = RULES + 1;
    assert_eq!(s.restore(3, &later.encode()).err(), Some(Abort::Key));
    let purpose = Purpose { rules: RULES + 1, ..s.purpose.clone() };
    later.purpose = purpose.digest();
    assert!(Disk::decode(&later.encode()).is_ok());
    assert_eq!(Party::restore(3, &purpose, &s.secrets[3], &later.encode()).err(), Some(Abort::Key));
    assert_eq!(Party::new(3, &purpose, &s.secrets[3], &[1; 32]).err(), Some(Abort::Key));
    assert!(Party::new(3, &s.purpose, &s.secrets[3], &[1; 32]).is_ok());
    assert!(s.restore(0, &disk).is_ok() && Party::after_loss(0, &s.purpose, &s.secrets[0], &disk).is_ok());
    // The caller tells wrong inputs from a lost head: the head of a sound disk reads, and a damaged one does not.
    let mut damaged = disk.clone();
    damaged[80] ^= 1;
    assert!(Disk::head(&disk).is_ok() && Disk::head(&damaged).is_err());
}

#[test]
fn the_same_fresh_bytes_give_other_seeds_under_another_purpose_or_draw() {
    let s = Setup::new();
    let other = Purpose { task: b"another task".to_vec(), ..s.purpose.clone() };
    let seed = |p: Result<Party, Abort>| p.unwrap().disk().sigma;
    let first = seed(Party::new(0, &s.purpose, &s.secrets[0], &[9; 32]));
    assert_eq!(first, seed(Party::new(0, &s.purpose, &s.secrets[0], &[9; 32])));
    assert_ne!(first, seed(Party::new(0, &other, &s.secrets[0], &[9; 32])));
    assert_ne!(first, seed(Party::redraw(0, &s.purpose, &s.secrets[0], 1, &[9; 32])));
    assert_ne!(first, seed(Party::new(1, &s.purpose, &s.secrets[1], &[9; 32])));
}

#[test]
fn a_new_draw_lies_above_the_first_and_below_the_bound() {
    let s = Setup::new();
    for (draw, taken) in [(0, false), (1, true), (seeds::DRAWS - 1, true), (seeds::DRAWS, false)] {
        assert_eq!(Party::redraw(2, &s.purpose, &s.secrets[2], draw, &[9; 32]).is_ok(), taken, "draw {draw}");
    }
}

#[test]
fn after_a_loss_the_head_alone_comes_back_and_the_ban_outlasts_a_restart() {
    let s = Setup::new();
    let (parties, e, list) = finished(&s);
    let mut bytes = parties[1].disk().encode();
    bytes[HEAD + 5000] ^= 1;
    assert!(s.restore(1, &bytes).is_err());
    for stored in [&bytes[..], &bytes[..HEAD]] {
        let lost = Party::after_loss(1, &s.purpose, &s.secrets[1], stored).unwrap();
        let d = lost.disk();
        assert!(d.lost && d.sigma == s.sigmas[1] && d.marked.is_none() && d.last.is_none());
        let mut again = s.restart(1, &lost);
        assert_eq!(accept(&mut again, 1, &list, s.items(1), [0, 1, 2]).err(), Some(("list", 1)));
        assert!(matches!(ask(&mut again, &repair(&list, s.items(1), &e)), Ok(Reply::Final { .. })));
        assert!(accept(&mut again, 1, &list, s.items(1), [0, 1, 2]).is_ok());
    }
    bytes[70] ^= 1;
    assert_eq!(Party::after_loss(1, &s.purpose, &s.secrets[1], &bytes).err(), Some(Abort::Key));
    // A higher draw bans a party whatever the note says.
    let mut disk = common::copied(&Party::redraw(3, &s.purpose, &s.secrets[3], 1, &[101; 32]).unwrap());
    disk.lost = false;
    let hello =
        Hello::make(3, 1, &disk.sigma, &s.secrets[3], &s.purpose.identities, &s.purpose.digest()).unwrap();
    let dealt: Vec<Dealing> = (0..2)
        .map(|i| {
            Dealing::make(
                i,
                0,
                &s.sigmas[i],
                &s.secrets[i],
                &s.purpose.identities,
                &s.purpose.digest(),
                std::slice::from_ref(&hello),
            )
            .unwrap()
        })
        .collect();
    let mut drawn = s.restore(3, &disk.encode()).unwrap();
    let shown = Request::List { list, deals: items_for(&dealt, 3), forwards: vec![], windows: vec![] };
    assert_eq!(ask(&mut drawn, &shown).err(), Some(Abort::Order));
}

#[test]
fn parts_are_on_disk_from_the_accept_on() {
    let s = Setup::new();
    let mut p = s.fresh(1);
    assert!(p.disk().parts.iter().all(|x| x.is_none()));
    accept(&mut p, 1, &s.list(0, 1), s.items(1), [0, 1, 2]).unwrap();
    let back = s.restart(1, &p);
    for j in [0, 2, 3] {
        assert!(back.disk().parts[j].unwrap().p == seeds::part(&s.sigmas[j], 1), "peer {j}");
    }
}

#[test]
fn a_refused_request_writes_nothing() {
    let s = Setup::new();
    let (_, e, list) = finished(&s);
    let head = s.fresh(3).disk().encode();
    let mut lost = Party::after_loss(3, &s.purpose, &s.secrets[3], &head).unwrap();
    let before = lost.disk().encode();
    assert!(accept(&mut lost, 3, &list, s.items(3), [0, 1, 3]).is_err());
    assert_eq!(lost.disk().encode(), before);
    let Request::Repair { deals, replies, mut finals, commits, .. } = repair(&list, s.items(3), &e) else {
        unreachable!()
    };
    finals.truncate(1);
    let short = Request::Repair { list: list.clone(), deals, forwards: vec![], replies, finals, commits };
    assert_eq!(ask(&mut lost, &short).err(), Some(Abort::Order));
    assert_eq!(lost.disk().encode(), before);
    assert!(ask(&mut lost, &repair(&list, s.items(3), &e)).is_ok());
    assert_ne!(lost.disk().encode(), before);
}

#[test]
fn a_name_has_the_length_of_a_key_and_names_are_bounded() {
    let s = Setup::new();
    let mut p = Party::new(0, &s.purpose, &s.secrets[0], &[1; 32]).unwrap();
    assert_eq!(p.name_coordinator(&[0; ext::ID_PK_LEN - 1]), Err(Abort::Key));
    for k in 0..NAMED {
        assert_eq!(p.name_coordinator(&[k as u8; ext::ID_PK_LEN]), Ok(()));
    }
    assert_eq!(p.name_coordinator(&[0; ext::ID_PK_LEN]), Ok(()));
    assert_eq!(p.name_coordinator(&[255; ext::ID_PK_LEN]), Err(Abort::Key));
    assert_eq!(s.restart(0, &p).disk().named.len(), NAMED);
}
