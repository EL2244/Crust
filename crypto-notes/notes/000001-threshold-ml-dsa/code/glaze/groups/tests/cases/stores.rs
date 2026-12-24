//! Changed records and stores at a row, each beside a call that passes.
use crate::common;
use glaze_groups::copies::Seeds;
use glaze_groups::deal::Deal;
use glaze_groups::store::{Body, Record, Refused, Store};

/// The stores of a deal on all sets, and the set that leaves each third party idle.
pub fn dealt(row: u8) -> (Vec<Store>, Vec<usize>) {
    let class = common::class(&[row], &[]);
    let stores = common::unchecked(Deal::under(&class, &[5; 64], &[6; 64], [1; 32]).unwrap());
    (stores, (0..class.n()).filter(|i| i % 3 != 1).collect())
}

pub fn changed_bytes(row: u8) {
    let stores = dealt(row).0;
    let (record, bytes) = (stores[2].record().clone(), stores[2].write());
    let last = 256 * (record.public().t1.len() as u32 - 1);
    assert!(
        Record::read(record.bytes(), &[5; 64], &record.kid()).unwrap().kid() == record.kid()
            && bytes.len() == Store::size(record.class())
    );
    let read = |b: &[u8]| {
        let mut kid = [0; 64];
        glaze::draw::Draw::new("glaze-groups/id", &[b]).fill(&mut kid);
        Record::read(b, &[5; 64], &kid)
    };
    assert!(Record::read(record.bytes(), &[5; 64], &[0; 64]).is_none());
    assert!(Record::read(record.bytes(), &[4; 64], &record.kid()).is_none());
    // One value of t, and the count of different values of t1 in the last polynomial.
    let tail = |first: u32, values: u32| {
        let mut t: Vec<u32> =
            (0..last + 256).map(|x| (1 + x % if x < last { 256 } else { values }) << 13).collect();
        t[5] = first;
        let mut b = record.bytes()[..294].to_vec();
        glaze_joined::wire::pack_bits(&t, 23, &mut b);
        read(&b).is_some()
    };
    assert!(tail(4096, 128) && tail(1023 << 13 | 4096, 128) && !tail(4096, 127) && !tail(4096, 1));
    assert!(!tail(4097, 128) && !tail(1023 << 13 | 4095, 128));
    assert!(read(&[&record.bytes()[..294], &[0], &record.bytes()[294..]].concat()).is_none());
    for at in [0, 1, 2, 5, 6, 69, 70, 133] {
        let mut bad = record.bytes().to_vec();
        bad[at] ^= 1;
        assert!(read(&bad).is_none(), "{at}");
    }
    assert!(read(&record.bytes()[1..]).is_none() && read(&[record.bytes(), &[0]].concat()).is_none());
    assert!(read(&[]).is_none() && read(&[1, row, 255, 255, 255, 255]).is_none());
    assert!(*Store::read(&record, 2, &bytes).unwrap().write() == *bytes);
    assert!(Store::read(&record, stores.len(), &bytes).err() == Some(Refused::Form));
    assert!(Store::read(&record, 2, &bytes[1..]).err() == Some(Refused::Form));
    assert!(Store::read(&record, 3, &bytes).err() == Some(Refused::Form));
    for at in (0..bytes.len() - 16).step_by(97).chain([bytes.len() - 17]) {
        let mut bad = bytes.to_vec();
        bad[at] ^= 4;
        assert!(Store::read(&record, 2, &bad).err() == Some(Refused::Faulty), "{at}");
    }
    let mut moved = record.bytes().to_vec();
    moved[140] ^= 1;
    assert!(Store::read(&read(&moved).unwrap(), 2, &bytes).err() == Some(Refused::Form));
    // The tag names record and party too.
    let (end, other) = (bytes.len() - 16, read(&moved).unwrap());
    let renamed = |kid: [u8; 64], i: u8| [&bytes[..end], &kid[..14], &[i, 0]].concat();
    assert!(Store::read(&other, 2, &renamed(other.kid(), 2)).err() == Some(Refused::Faulty));
    assert!(Store::read(&record, 3, &renamed(record.kid(), 3)).err() == Some(Refused::Faulty));
}

/// Faults under a true tag: a share past the prime, another seed (each step-th one and the last), and equal or zero
/// keys.
pub fn true_tag(row: u8, step: usize) {
    let (stores, set) = dealt(row);
    let (record, bytes) = (stores[2].record(), stores[2].write());
    let (top, seeds) = (record.class().l() - 1, record.class().seeds());
    let changed = |change: &dyn Fn(&mut Body)| {
        let mut s = Store::read(record, 2, &bytes).unwrap();
        change(s.body());
        s.retag();
        let s = Store::read(s.record(), 2, &s.write())?;
        s.drawn()?.key(row, &set).map(|_| ())
    };
    assert_eq!(changed(&|_| {}), Ok(()));
    assert_eq!(changed(&|b| b.share[top][255] = 1_048_572), Ok(()));
    assert_eq!(changed(&|b| b.share[top][255] = 1_048_573), Err(Refused::Faulty));
    assert_eq!(changed(&|b| b.share[4] = [0; 256]), Err(Refused::Faulty));
    assert_eq!(changed(&|b| b.seeds.own[0] ^= 1), Err(Refused::Faulty));
    let mut places = (0..seeds).step_by(step).chain([seeds - 1]);
    assert!(places.all(|x| changed(&|b| b.seeds.shared[x][31] ^= 1) == Err(Refused::Faulty)));
    assert_eq!(changed(&|b| b.pairs[3] = b.pairs[5]), Err(Refused::Faulty));
    assert_eq!(changed(&|b| b.pairs[3] = [0; 32]), Err(Refused::Faulty));
}

type Change<'a> = &'a dyn Fn(&mut Body);

/// Values that were left at zero: a polynomial of the share, the own seed and a shared seed. Neither a new store nor a
/// load under a true tag takes them, but for a shared seed in a run, which its dealer may choose.
pub fn zeros(row: u8) {
    let mut store = dealt(row).0.swap_remove(2);
    let (dealt, bytes) = (store.record().clone(), store.write());
    let run = Record::of_run(dealt.class(), &[5; 64], &[1; 64], &[2; 64], &dealt.public()).unwrap();
    let (top, last) = (dealt.class().l() - 1, dealt.class().seeds() - 1);
    let mut made = |record: &Record, change: Change| {
        let b = store.body();
        let seeds = Seeds { own: b.seeds.own.clone(), shared: b.seeds.shared.clone() };
        let mut body = Body { pairs: b.pairs.clone(), seeds, share: b.share.clone(), drawn: b.drawn.clone() };
        change(&mut body);
        Store::new(2, record.clone(), body)
    };
    let first = [bytes, made(&run, &|_| {}).unwrap().write()];
    let loads = |record: &Record, from: &[u8], change: Change| {
        let mut s = Store::read(record, 2, from).unwrap();
        change(s.body());
        s.retag();
        Store::read(record, 2, &s.write()).map(drop)
    };
    let lone = |at: usize| -> [u8; 32] { core::array::from_fn(|x| (x == at) as u8 * 128) };
    let changes: [(Change, [bool; 2]); 16] = [
        (&|_| {}, [true; 2]),
        (&|b| b.share[0] = [0; 256], [false; 2]),
        (&|b| b.share[top] = [0; 256], [false; 2]),
        (&|b| b.share[top] = core::array::from_fn(|c| (c == 0) as u32), [true; 2]),
        (&|b| b.share[0] = core::array::from_fn(|c| ((c == 255) as u32) << 19), [true; 2]),
        (&|b| b.share[3] = core::array::from_fn(|c| (c % 128 == 9) as u32), [true; 2]),
        (&|b| *b.seeds.own = [0; 32], [false; 2]),
        (&|b| *b.seeds.own = lone(31), [true; 2]),
        (&|b| b.seeds.shared[0] = [0; 32], [false, true]),
        (&|b| b.seeds.shared[last / 2] = [0; 32], [false, true]),
        (&|b| b.seeds.shared[last] = [0; 32], [false, true]),
        (&|b| (b.share[0], b.share[top]) = ([0; 256], [0; 256]), [false; 2]),
        (&|b| (b.share[0], *b.seeds.own) = ([0; 256], [0; 32]), [false; 2]),
        (&|b| b.seeds.shared.fill([0; 32]), [false, true]),
        (&|b| b.seeds.shared[last] = lone(0), [true; 2]),
        (&|b| b.seeds.shared[0] = lone(31), [true; 2]),
    ];
    for (x, (change, taken)) in changes.into_iter().enumerate() {
        for (kind, record) in [&dealt, &run].into_iter().enumerate() {
            assert_eq!(made(record, change).is_some(), taken[kind], "new, {x}, {kind}");
            let due = if taken[kind] { Ok(()) } else { Err(Refused::Faulty) };
            assert_eq!(loads(record, &first[kind], change), due, "read, {x}, {kind}");
        }
    }
}

/// A record of a run needs the k rows of its class, in t1 and in t0, with values in the ranges of Power2Round.
pub fn record_of_a_run(row: u8) {
    let store = dealt(row).0.swap_remove(0);
    let (class, public) = (store.record().class(), store.record().public());
    let taken = |t1: usize, t0: usize| {
        let mut p = store.record().public();
        p.t1.resize(t1, public.t1[0]);
        p.t0.resize(t0, public.t0[0]);
        Record::of_run(class, &[5; 64], &[1; 64], &[2; 64], &p).is_some()
    };
    let k = public.t1.len();
    assert!(taken(k, k));
    assert!(!taken(k - 1, k) && !taken(k + 1, k + 1) && !taken(k, k - 1) && !taken(k, k + 1));
    // One value at the first or the last place. What is taken reads back as it was given.
    for (r, c) in [(0, 0), (k - 1, 255)] {
        let with = |high: u32, low: i64| {
            let mut p = store.record().public();
            (p.t1[r][c], p.t0[r][c]) = (high, low);
            let made = Record::of_run(class, &[5; 64], &[1; 64], &[2; 64], &p).map(|x| x.public());
            made.is_some_and(|x| (x.t1, x.t0) == (p.t1, p.t0))
        };
        let refused = |high: u32, low: i64| {
            let mut p = store.record().public();
            (p.t1[r][c], p.t0[r][c]) = (high, low);
            Record::of_run(class, &[5; 64], &[1; 64], &[2; 64], &p).is_none()
        };
        assert!(with(5, 4096) && with(5, -4095) && with(0, 0) && with(1023, 0) && with(1023, -4095));
        assert!(refused(5, 4097) && refused(5, -4096) && refused(5, i64::MIN) && refused(5, i64::MAX));
        assert!(refused(1024, 0) && refused(1 << 19 | 5, 0) && refused(u32::MAX, 0));
    }
}

/// A change in memory after the load gets no new tag and no key.
pub fn change_in_memory(row: u8) {
    let (mut stores, set) = dealt(row);
    let mut s = stores.swap_remove(2);
    s.body().share[0][0] ^= 1;
    assert!(s.drawn().unwrap().key(row, &set).err() == Some(Refused::Faulty));
    assert!(Store::read(s.record(), 2, &s.write()).err() == Some(Refused::Faulty));
    s.body().share[0][0] ^= 1;
    assert!(s.drawn().unwrap().key(row, &set).is_ok());
    s.body().share[0][255] ^= 1 << 20;
    assert!(s.drawn().unwrap().key(row, &set).err() == Some(Refused::Faulty));
}
