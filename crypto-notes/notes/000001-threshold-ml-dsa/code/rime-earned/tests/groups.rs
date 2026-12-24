//! Keys on small groups: draws against Glaze's vectors, signing, and each row of the table of inputs refused beside a
//! twin that passes.
mod common;

use common::groups::{Committee, Keys, enrolled, hand_out};
use common::world::World;
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::groups::probe::{self, Bend, Fixed};
use rime_earned::groups::{self, Deal, NotTaken, Receiver, Taken, Use};
use rime_earned::{Abort, Row, plays};
use std::sync::OnceLock;

const SEEDS: Seeds = Seeds::Fixed("groups");
const PRIME: i64 = (1 << 20) - 3;
/// The places of the record in a parcel, and its length.
const KEM: usize = 1568;
const RECORD: usize = 294 + 736 * 8;

fn row(number: u8) -> Row {
    Row::find(number).expect("a row")
}
fn keys() -> &'static Keys {
    static KEYS: OnceLock<Keys> = OnceLock::new();
    KEYS.get_or_init(|| Keys::make(&mut Meter::new(10), &row(205), SEEDS, 4).expect("a key"))
}
fn flipped(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1;
    out
}
/// The reason of a refusal, and whether the receiver stays.
fn why(result: Result<Taken, NotTaken>) -> Option<(Abort, bool)> {
    result.err().map(|e| (e.why(), matches!(e, NotTaken::Stays(..))))
}
const STAYS: Option<(Abort, bool)> = Some((Abort::Nobody, true));
fn wide(x: &[[i64; 256]]) -> Vec<u8> {
    x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()
}

#[test]
fn draws_meet_the_vectors_of_glaze() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../glaze/groups/vectors/glaze-groups.txt");
    let lines = harness::vectors::read(path);
    let line = |name: String| lines.iter().find(|x| x.0 == name).expect("a line").1.clone();
    let digest = |b: &[u8]| harness::hex(&harness::vectors::digest(b));
    let narrow = (700, 450);
    for (number, t, n, h, widths) in [
        (140, 7, 10, 2, narrow),
        (148, 7, 10, 3, narrow),
        (146, 13, 19, 2, narrow),
        (147, 13, 19, 3, narrow),
        (141, 17, 25, 3, narrow),
        (143, 17, 25, 5, narrow),
        (149, 17, 25, 4, (1000, 663)),
    ] {
        let r = probe::reshaped(&row(14), t, n, h, widths);
        let ((steps, weights), x) = (probe::numbers(&r), Fixed::new(&r));
        assert_eq!(format!("{steps:?}"), line(format!("steps {number}")));
        assert_eq!(format!("{weights:?}"), line(format!("weights {number}")));
        assert_eq!(harness::hex(&x.root(1, 0b110)), line(format!("root of 1 and 2 at {number}")));
        let part: Vec<[i64; 256]> = x.part(1).iter().map(|p| p.map(i64::from)).collect();
        assert_eq!(digest(&wide(&part)), line(format!("part at {number}")));
        let all = |k: usize| (1u32 << k) - 1;
        let ([sum, whole, fine], bar) = x.rests(1, all(n) ^ all(n + 2 - t) | 0b11);
        assert_eq!(digest(&wide(&whole)), line(format!("rest at {number}")));
        let rounded = |v: &i64| (v + (bar << 18)).div_euclid(bar << 19);
        assert!(sum.iter().flatten().map(rounded).eq(fine.iter().flatten().copied()));
        let middle = all(n - (n - t) / 2) ^ all(n - t - (n - t) / 2);
        assert_eq!(digest(&wide(&x.rests(n / 2, middle).0[1])), line(format!("middle rest at {number}")));
        // The digest of the class reads the record of a row of this crate.
        assert_ne!(harness::hex(&probe::class_digest(&r)), line(format!("class {number}")));
    }
}
#[test]
fn drawn_reads_the_sums_and_rests_that_glaze_reads() {
    // With Glaze's cd in place of the own one, the same values give Glaze's digest.
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../glaze/groups/vectors/glaze-groups.txt");
    let lines = harness::vectors::read(path);
    let line = |name: &str| harness::unhex(&lines.iter().find(|x| x.0 == name).expect("a line").1);
    let r = probe::reshaped(&row(14), 7, 10, 3, (700, 450));
    let x = Fixed::new(&r);
    let mut all = x.sums(1);
    for idle in [0, 0b1101, 0b111_0000, 0b11_1000_0000] {
        let rest = &x.rests(1, 0x3ff ^ idle).0[1];
        all.extend(rest.iter().flatten().flat_map(|v| (*v as i32).to_le_bytes()));
    }
    let under = |cd: &[u8]| {
        let mut out = [0; 64];
        glaze::draw::Draw::new("glaze-groups/drawn", &[cd, &x.salt(), &[1, 0], &all]).fill(&mut out);
        out
    };
    assert_eq!(under(&line("class 148"))[..], line("drawn at 148"));
    assert_eq!(under(&probe::class_digest(&r)), x.drawn(1));
}
#[test]
fn rounding_is_exact_at_the_edges() {
    for number in [205, 206, 14] {
        let x = Fixed::new(&row(number));
        let bar = x.rests(0, if number == 14 { (1 << 25) - 1 } else { 0x3ff }).1;
        let mut v = [0i64; 256];
        for (a, base) in [0, 1 << 52, -(1 << 52), bar << 18, -(bar << 18), 12345 * (bar << 19) + (bar << 18)]
            .into_iter()
            .enumerate()
        {
            (0..5).for_each(|b| v[5 * a + b] = base + b as i64 - 2);
        }
        assert_eq!(x.rounded(&[v])[0], v.map(|y| (y + (bar << 18)).div_euclid(bar << 19)));
    }
}
#[test]
fn the_rows_bound_the_variance_of_a_rest() {
    for number in [13, 14, 17, 205, 206] {
        let (least, given) = probe::variances(&row(number));
        assert!((0..2).all(|p| least[p] <= given[p] && given[p] - least[p] < given[p] / 500), "{number}");
    }
}

#[test]
fn changing_sets_sign_for_stock_verifiers() {
    for number in [205, 206] {
        let mut w = World::on(number, SEEDS, 1);
        let mut meter = Meter::new(10);
        for set in [0b00_0111_1111, 0b11_1111_1000, 0b10_1101_1011] {
            w.sign(&mut meter, set, b"ctx", b"a message").expect("a signature");
        }
        w.crash(0b1111);
        w.sign(&mut meter, 0b01_1100_1111, b"", b"after a restart").expect("a signature");
    }
}
#[test]
fn shares_add_up_to_one_short_vector_under_the_weights_of_the_set() {
    let signers: Vec<_> = (0..10).map(|i| keys().signer(i)).collect();
    let sum = |set: u64, weights: u64| {
        let mut out = vec![0i64; 1792];
        for i in (0..10).filter(|i| set >> i & 1 == 1) {
            let answer = probe::formed(&signers[i], weights).expect("a rest").1;
            assert!(answer.iter().flatten().all(|x| 2 * i64::from(x.abs()) < PRIME));
            out.iter_mut().zip(answer.iter().flatten()).for_each(|(y, x)| *y += i64::from(*x));
        }
        out.iter().map(|y| (y + PRIME / 2).rem_euclid(PRIME) - PRIME / 2).collect::<Vec<_>>()
    };
    let key = sum(0x7f, 0x7f);
    assert!(key.iter().all(|x| x.abs() < 200) && key == sum(0x3f8, 0x3f8));
    assert!(sum(0x3f, 0x7f).iter().any(|x| x.abs() > 10_000));
}
#[test]
fn keys_of_f_read_gid_and_pair() {
    let (a, b, gid) = (keys().signer(2), keys().signer(5), keys().kid);
    let h = |tag: &str, parts: &[&[u8]]| {
        let mut x = mldsa::Xof::labelled(format!("rime-earned/{tag}").as_bytes());
        parts.iter().for_each(|p| x.absorb(&[&(p.len() as u64).to_le_bytes()[..], p].concat()));
        x.digest32()
    };
    let stored = probe::stored_keys(&a);
    let others: Vec<u8> = (0..10).filter(|&j| j != 2).flat_map(|j| stored[j]).collect();
    assert_eq!(probe::keys(&a, 5).1, probe::keys(&b, 2).1);
    assert_eq!(probe::keys(&a, 5).1, h("pair", &[&gid, &[2, 0], &[5, 0], &stored[5]]));
    assert_eq!(probe::keys(&a, 5).0, h("own", &[&gid, &[2, 0], &others]));
}

#[test]
fn a_description_is_tested() {
    let (c, k) = (Committee::new(&row(205), SEEDS, 1), keys());
    assert_eq!(c.description, k.description);
    let read = |d: &[u8]| groups::group(d, &k.kid, &k.record).err();
    assert_eq!(read(&c.description), None);
    let with = |at: usize, x: u8| {
        let mut out = c.description.clone();
        out[at] = x;
        out
    };
    // Glaze's versions, another use, a row of another kind or none, and other sizes.
    for (at, x) in
        [(0, 1), (0, 3), (0, 4), (0, 6), (1, 0), (1, 3), (2, 201), (2, 204), (2, 60), (3, 6), (4, 11)]
    {
        assert_eq!(read(&with(at, x)), Some(Abort::Malformed), "{at} {x}");
    }
    // Another row of these sizes has another cd, and so has a changed copy.
    assert_eq!(read(&with(2, 206)), Some(Abort::Refused));
    assert_eq!(read(&flipped(&c.description, 76)), Some(Abort::Refused));
    // Another serial passes (G0) and has another did.
    assert_eq!(read(&flipped(&c.description, 5)), Some(Abort::Refused));
    let len = c.description.len();
    for cut in [0, 76, len - 1] {
        assert_eq!(read(&c.description[..cut]), Some(Abort::Malformed));
    }
    assert_eq!(read(&[&c.description[..], &[0]].concat()), Some(Abort::Malformed));
    let (purpose, keys) = (Use::Deal(groups::dealer_key(&c.dealer).unwrap()), enrolled(&c.seeds));
    let changed = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut list = keys.clone();
        f(&mut list);
        groups::describe(&row(205), &purpose, 1, &list)
    };
    assert_eq!(read(&changed(&|_| ())), None);
    let same_identity = changed(&|x| x[9] = [&x[0][..2592], &x[9][2592..]].concat());
    let same_kem = changed(&|x| x[9] = [&x[9][..2592], &x[8][2592..]].concat());
    assert_eq!((read(&same_identity), read(&same_kem)), (Some(Abort::Nobody), Some(Abort::Nobody)));
    assert_eq!(read(&changed(&|x| x[0][2592..2594].fill(255))), Some(Abort::Party(0)));
    assert_eq!(read(&changed(&|x| x[9][2592..2594].fill(255))), Some(Abort::Party(9)));
    // The dealer is none of the parties.
    let inside = groups::describe(&row(205), &Use::Deal(keys[9][..2592].to_vec()), 1, &keys);
    assert_eq!(read(&inside), Some(Abort::Nobody));
    // Keys of other lengths and rows of other kinds give no description.
    assert!(changed(&|x| x[3].truncate(4159)).is_empty());
    assert!(groups::describe(&row(205), &Use::Deal(vec![0; 2591]), 1, &keys).is_empty());
    assert!(groups::describe(&row(201), &purpose, 1, &keys).is_empty());
    assert_eq!(groups::enrol(&[0; 64]).err(), Some(Abort::Refused));
}
#[test]
fn a_description_for_runs_serves_no_deal() {
    let (c, k) = (Committee::new(&row(205), SEEDS, 1), keys());
    let runs = groups::describe(&row(205), &Use::Runs, 1, &enrolled(&c.seeds));
    assert!(!runs.is_empty());
    assert_eq!(Deal::new(&c.dealer, &runs, &c.asks(7), &[1; 64]).err(), Some(Abort::Refused));
    assert_eq!(Receiver::start(&c.seeds[0], &runs, &[1; 64]).err(), Some(Abort::Refused));
    assert_eq!(groups::load(&runs, &k.kid, 0, &k.strings[0], &k.host_keys[0]).err(), Some(Abort::Refused));
    // A record under the did of this description, with its name as a deal.
    let mut record = k.record.clone();
    record[70..134].copy_from_slice(&groups::description_id(&runs));
    assert_eq!(groups::group(&runs, &probe::name_of(&record), &record).err(), Some(Abort::Refused));
    assert!(groups::group(&k.description, &probe::name_of(&k.record), &k.record).is_ok());
}
#[test]
fn the_dealer_tests_its_inputs() {
    let c = Committee::new(&row(205), SEEDS, 1);
    let (second, asks) = (Committee::new(&row(205), SEEDS, 2), c.asks(7));
    let start = |seed: &[u8; 64], fresh: &[u8; 64]| Deal::new(seed, &c.description, &asks, fresh);
    let asked = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut list = asks.clone();
        f(&mut list);
        Deal::new(&c.dealer, &c.description, &list, &[1; 64]).err()
    };
    assert_eq!(asked(&|x| x.truncate(9)), Some(Abort::Refused));
    assert_eq!(asked(&|x| x.push(Vec::new())), Some(Abort::Refused));
    assert_eq!(asked(&|x| x.swap(8, 9)), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[0][0] ^= 1), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9][KEM] ^= 1), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9].truncate(KEM - 1)), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9] = second.receiver(9, 7).1), Some(Abort::Malformed));
    // Under true signatures: a valid key, two invalid ones, the place of another party and the key of another party.
    let ask = |by: usize, i, ek: &[u8]| probe::signed_ask(&c.seeds[by], &c.description, i, ek);
    assert_eq!(asked(&|x| x[9] = ask(9, 9, &[1; KEM])), None);
    assert_eq!(asked(&|x| x[9] = ask(9, 9, &[0; KEM])), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9] = ask(9, 9, &[255; KEM])), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9] = ask(9, 8, &[1; KEM])), Some(Abort::Malformed));
    assert_eq!(asked(&|x| x[9] = ask(8, 9, &[1; KEM])), Some(Abort::Malformed));
    assert_eq!(start(&c.seeds[0], &[1; 64]).err(), Some(Abort::Fault));
    assert_eq!(start(&[0; 64], &[1; 64]).err(), Some(Abort::Fault));
    assert_eq!(start(&c.dealer, &[0; 64]).err(), Some(Abort::Refused));
    assert_eq!(start(&c.dealer, &c.dealer).err(), Some(Abort::Refused));
    let (deal, other) = (start(&c.dealer, &[1; 64]).unwrap(), start(&c.dealer, &[2; 64]).unwrap());
    assert_eq!(deal.drawn(10).err(), Some(Abort::Refused));
    let list = |f: &dyn Fn(usize) -> (bool, usize), n: usize| -> Vec<_> {
        (0..n).map(f).map(|(own, i)| if own { &deal } else { &other }.drawn(i).unwrap()).collect()
    };
    let lists = [list(&|i| (i != 9, i), 10), list(&|i| (true, 9 - i), 10), list(&|i| (true, i), 9)];
    let whole = list(&|i| (true, i), 10);
    for bad in lists {
        assert_eq!(start(&c.dealer, &[1; 64]).unwrap().finish(bad).err(), Some(Abort::Refused));
    }
    let dealt = deal.finish(whole).unwrap();
    // The key of a deal reads did, so equal bytes on a second description give another key.
    let again = Deal::new(&c.dealer, &second.description, &second.asks(7), &[1; 64]).unwrap();
    let again = hand_out(again, 10, 4).unwrap();
    assert_ne!(dealt.record[134..262], again.record[134..262]);
    assert_ne!(dealt.record[294..], again.record[294..]);
}
#[test]
fn step_five_finds_gross_faults() {
    let r = row(205);
    assert!(probe::step_five(&r, 6, |_, _| ()));
    assert!(!probe::step_five(&r, 5, |_, _| ()) && !probe::step_five(&r, 7, |_, _| ()));
    for i in [0, 6, 7, 9] {
        assert!(!probe::step_five(&r, 6, |x, _| x[i][6][255] = (x[i][6][255] + 1) % PRIME as u32));
    }
    assert!(!probe::step_five(&r, 6, |_, key| key[6][255] += 1));
    // One polynomial of too low a degree, and one whose value at the last point is zero.
    let constant =
        |x: &mut [Vec<[u32; 256]>], _: &mut [[u32; 256]]| x.iter_mut().for_each(|s| s[6] = [3; 256]);
    assert!(!probe::step_five(&r, 6, constant));
    let shifted = |by_all: bool| {
        move |x: &mut [Vec<[u32; 256]>], key: &mut [[u32; 256]]| {
            let mut by = x[9][6];
            by[0] = if by_all { by[0] } else { 0 };
            let less = |s: &mut [u32; 256]| {
                s.iter_mut().zip(by).for_each(|(a, b)| *a = (*a + PRIME as u32 - b) % PRIME as u32)
            };
            x.iter_mut().for_each(|s| less(&mut s[6]));
            less(&mut key[6]);
        }
    };
    assert!(!probe::step_five(&r, 6, shifted(true)) && probe::step_five(&r, 6, shifted(false)));
    // Two faults of one kind do not cancel: in one polynomial or two of the key, two polynomials of too low a degree,
    // and two polynomials of zeros at one party or at two.
    for (l, c) in [(6, 254), (5, 255)] {
        assert!(!probe::step_five(&r, 6, |_, key| (key[6][255], key[l][c]) = (2, 2)));
    }
    assert!(!probe::step_five(&r, 6, |x, _| x.iter_mut().for_each(|s| s[5..].fill([3; 256]))));
    for i in [9, 8] {
        let zeros = |x: &mut [Vec<[u32; 256]>], key: &mut [[u32; 256]]| {
            for (l, by) in [(6, x[9][6]), (5, x[i][5])] {
                let all = x.iter_mut().map(|s| &mut s[l]).chain([&mut key[l]]);
                all.for_each(|s| {
                    s.iter_mut().zip(by).for_each(|(a, b)| *a = (*a + PRIME as u32 - b) % PRIME as u32)
                });
            }
        };
        assert!(!probe::step_five(&r, 6, zeros));
    }
}
#[test]
fn a_parcel_is_tested() {
    let c = Committee::new(&row(205), SEEDS, 1);
    let asks = c.asks(7);
    let deal = |how| {
        let mut deal = Deal::new(&c.dealer, &c.description, &asks, &[1; 64]).unwrap();
        probe::bend_deal(&mut deal, 3, how);
        hand_out(deal, 10, 4).unwrap()
    };
    let dealt = deal(Bend::Nothing);
    let take = |i: usize, parcel: &[u8]| why(c.receiver(i, 7).0.take(parcel, &[1; 32]));
    let (parcel, len) = (&dealt.parcels[3], dealt.parcels[3].len());
    // Bytes that the dealer did not sign change nothing.
    let Err(NotTaken::Stays(waiting, _)) = c.receiver(3, 7).0.take(&flipped(parcel, 0), &[1; 32]) else {
        panic!("the receiver stays")
    };
    let taken = waiting.take(parcel, &[1; 32]).ok().unwrap();
    assert_eq!((taken.party(), *taken.kid()), (3, dealt.kid));
    for bad in [&parcel[..len - 1], &parcel[..100], &[parcel, &[0][..]].concat()] {
        assert_eq!(take(3, bad), STAYS);
    }
    for at in [0, KEM + 200, KEM + RECORD, len - 4628, len - 4627] {
        assert_eq!(take(3, &flipped(parcel, at)), STAYS);
    }
    // The parcel of another place or link, a stranger, bytes that are not fresh, and a host with no key.
    assert_eq!(take(4, parcel), STAYS);
    assert_eq!(why(c.receiver(3, 8).0.take(parcel, &[1; 32])), STAYS);
    for seed in [&c.dealer, &[0; 64]] {
        assert_eq!(Receiver::start(seed, &c.description, &[7; 64]).err(), Some(Abort::Fault));
    }
    for fresh in [&[0; 64], &c.seeds[3]] {
        assert_eq!(Receiver::start(&c.seeds[3], &c.description, fresh).err(), Some(Abort::Refused));
    }
    assert_eq!(why(c.receiver(3, 7).0.take(parcel, &[0; 32])), Some((Abort::Refused, true)));
    // A signature of another than the named dealer, beside the same bytes under a new true one.
    let body = &parcel[..len - 4627];
    let under = |seed, i: usize, body: &[u8]| probe::signed_parcel(seed, &c.description, i, &asks[i], body);
    assert_eq!(take(3, &under(&c.dealer, 3, body)), None);
    assert_eq!(take(3, &under(&c.seeds[0], 3, body)), STAYS);
    assert_eq!(take(3, &probe::signed_parcel(&c.dealer, &c.description, 4, &asks[3], body)), STAYS);
    // Under true signatures the link ends: a box for another place or link, another record, another box.
    let (refused, faulty) = (Some((Abort::Refused, false)), Some((Abort::Nobody, false)));
    assert_eq!(take(4, &under(&c.dealer, 4, body)), refused);
    let (late, ask) = c.receiver(3, 8);
    let moved = probe::signed_parcel(&c.dealer, &c.description, 3, &ask, body);
    assert_eq!(why(late.take(&moved, &[1; 32])), refused);
    assert_eq!(take(3, &under(&c.dealer, 3, &flipped(body, KEM + 80))), refused);
    assert_eq!(take(3, &under(&c.dealer, 3, &flipped(body, KEM + 200))), refused);
    assert_eq!(take(3, &under(&c.dealer, 3, &flipped(body, KEM + RECORD))), faulty);
    // A second description with the same keys has other links, and its did stands in no record of the first.
    let second = Committee::new(&row(205), SEEDS, 2);
    let (other, ask) = second.receiver(3, 7);
    assert!(ask[..KEM] != asks[3][..KEM]);
    assert_eq!(why(second.receiver(3, 7).0.take(parcel, &[1; 32])), STAYS);
    let false_deal = probe::signed_parcel(&c.dealer, &second.description, 3, &ask, body);
    assert_eq!(why(other.take(&false_deal, &[1; 32])), refused);
    for how in [Bend::ZeroKey, Bend::EqualKeys, Bend::Wide, Bend::ZeroPolynomial] {
        assert_eq!(take(3, &deal(how).parcels[3]), faulty, "{how:?}");
    }
    // A false Drawn or seed under a true tag ends the link, and so does a failed draw, so no load meets them.
    let string = taken.string();
    for how in [Bend::Nothing, Bend::Drawn, Bend::OwnSeed, Bend::SharedSeed] {
        let (bent, mut other) = (probe::bent_string(&c.description, 3, string, &[1; 32], how), body.to_vec());
        (RECORD..string.len() - 32).for_each(|p| other[KEM + p] ^= string[p] ^ bent[p]);
        let want = if matches!(how, Bend::Nothing) { None } else { faulty };
        assert_eq!(take(3, &under(&c.dealer, 3, &other)), want, "{how:?}");
    }
    rime_earned::hooks::fail_draw(0);
    assert_eq!(take(3, parcel), faulty);
    rime_earned::hooks::fail_draw(u64::MAX);
}
#[test]
fn each_parcel_has_coins_and_a_pad_of_its_own() {
    // All parties name one link key. Equal coins would give equal ciphertexts, and one party could open all parcels.
    let c = Committee::new(&row(205), SEEDS, 1);
    let own = c.receiver(3, 7).1;
    let asks: Vec<_> =
        (0..10).map(|i| probe::signed_ask(&c.seeds[i], &c.description, i, &own[..KEM])).collect();
    let deal = || hand_out(Deal::new(&c.dealer, &c.description, &asks, &[1; 64]).unwrap(), 10, 4).unwrap();
    let (dealt, again) = (deal(), deal());
    for (i, j) in (0..10).flat_map(|i| (0..10).map(move |j| (i, j))) {
        assert_eq!(dealt.parcels[i][..KEM] == again.parcels[j][..KEM], i == j);
    }
    assert_eq!(why(c.receiver(3, 7).0.take(&dealt.parcels[3], &[1; 32])), None);
    // The parcel of another place, signed for this one, does not open.
    let body = &dealt.parcels[4][..dealt.parcels[4].len() - 4627];
    let moved = probe::signed_parcel(&c.dealer, &c.description, 3, &own, body);
    assert_eq!(why(c.receiver(3, 7).0.take(&moved, &[1; 32])), Some((Abort::Refused, false)));
}
#[test]
fn the_key_of_a_deal_reads_did_seed_and_bytes() {
    let (c, k) = (Committee::new(&row(205), SEEDS, 1), keys());
    let did = groups::description_id(&c.description);
    let names = |seed: &[u8]| {
        let mut x = mldsa::Xof::labelled(b"rime-earned/deal-bytes");
        for part in [&did[..], seed, &SEEDS.get::<64>("deal", 0, 0)] {
            x.absorb(&[&(part.len() as u64).to_le_bytes()[..], part].concat());
        }
        let (mut key, mut out) = ([0; 64], [0; 128]);
        let parts: [&[u8]; 3] = [&did, &k.record[6..70], &x.digest64()];
        glaze::draw::Draw::new("glaze-groups/deal", &parts).fill(&mut key);
        glaze::draw::Draw::new("glaze-groups/deal-draw", &[&key, &[0], &[0; 4]]).fill(&mut out);
        out
    };
    assert!(names(&c.dealer) == k.record[134..262] && names(&c.seeds[0]) != k.record[134..262]);
}
#[test]
fn a_record_is_tested() {
    let k = keys();
    let read = |record: &[u8]| groups::group(&k.description, &probe::name_of(record), record).err();
    assert_eq!(read(&k.record), None);
    assert_eq!(groups::group(&k.description, &[0; 64], &k.record).err(), Some(Abort::Refused));
    let other = flipped(&k.record, 200);
    assert_eq!(
        (read(&other), groups::group(&k.description, &k.kid, &other).err()),
        (None, Some(Abort::Refused))
    );
    for at in [0, 1, 2, 5, 6, 69, 70, 133] {
        assert_eq!(read(&flipped(&k.record, at)), Some(Abort::Refused), "{at}");
    }
    assert_eq!(read(&k.record[..RECORD - 1]), Some(Abort::Malformed));
    assert_eq!(read(&[&k.record[..], &[0]].concat()), Some(Abort::Malformed));
    // The last polynomial of t under chosen values 2^13 t1 + 4096 - t0.
    let with = |f: &dyn Fn(usize) -> u32| {
        let mut out = k.record.clone();
        mldsa::encode::pack(&core::array::from_fn(f), 23, &mut out, RECORD - 736);
        read(&out)
    };
    let spread = |first: u32| move |c: usize| if c == 255 { first } else { ((c as u32 + 1) << 13) + 7 };
    let top = 1023 << 13;
    assert_eq!((with(&spread(4096)), with(&spread(4097))), (None, Some(Abort::Malformed)));
    assert_eq!((with(&spread(top + 4096)), with(&spread(top + 4095))), (None, Some(Abort::Malformed)));
    let few = |count: u32| move |c: usize| ((c as u32 % count + 1) << 13) + c as u32;
    assert_eq!((with(&few(128)), with(&few(127))), (None, Some(Abort::Malformed)));
}
#[test]
fn a_load_is_tested() {
    let k = keys();
    let (string, host_key, len) = (&k.strings[3], &k.host_keys[3], k.strings[3].len());
    let load = |i: u16, b: &[u8]| groups::load(&k.description, &k.kid, i, b, host_key).err();
    assert_eq!(load(3, string), None);
    assert_eq!((load(4, string), load(10, string)), (Some(Abort::Refused), Some(Abort::Malformed)));
    assert_eq!(groups::load(&k.description, &[0; 64], 3, string, host_key).err(), Some(Abort::Refused));
    assert_eq!(load(3, &string[..len - 1]), Some(Abort::Malformed));
    assert_eq!(load(3, &[string, &[0][..]].concat()), Some(Abort::Malformed));
    // The keyed tag: a changed byte, another key, the kind of a run, and a key of zeros.
    for at in [0, RECORD, len - 33, len - 1] {
        assert_eq!(load(3, &flipped(string, at)), Some(Abort::Fault));
    }
    let bare = &string[..len - 32];
    assert_eq!(load(3, &probe::sealed(host_key, 2, bare)), None);
    assert_eq!(load(3, &probe::sealed(&[5; 32], 2, bare)), Some(Abort::Fault));
    assert_eq!(load(3, &probe::sealed(host_key, 1, bare)), Some(Abort::Fault));
    let blank = probe::sealed(&[0; 32], 2, bare);
    assert_eq!(groups::load(&k.description, &k.kid, 3, &blank, &[0; 32]).err(), Some(Abort::Fault));
    // Under a true keyed tag: the record, the body, the tag and the name.
    let resealed = |at| load(3, &probe::sealed(host_key, 2, &flipped(bare, at)));
    assert_eq!((resealed(200), resealed(len - 33)), (Some(Abort::Refused), Some(Abort::Refused)));
    assert_eq!(resealed(len - 48), Some(Abort::Refused));
    for at in [RECORD, len - 81, len - 80, len - 49] {
        assert_eq!(resealed(at), Some(Abort::Fault), "{at}");
    }
    // Under both true tags.
    let bent = |how| load(3, &probe::bent_string(&k.description, 3, string, host_key, how));
    for how in [Bend::Nothing, Bend::Edge, Bend::OtherKey] {
        assert_eq!(bent(how), None, "{how:?}");
    }
    for how in [Bend::ZeroKey, Bend::EqualKeys, Bend::Wide, Bend::ZeroPolynomial, Bend::Drawn, Bend::OwnSeed]
    {
        assert_eq!(bent(how), Some(Abort::Fault), "{how:?}");
    }
    assert_eq!(bent(Bend::SharedSeed), Some(Abort::Fault));
    // A fault in memory, after the load has formed names, keys, class and body and before it takes its seal, or in
    // the row or the name of the group.
    for n in 0..15 {
        rime_earned::hooks::strike(n);
        assert_eq!(load(3, string), (n > 0).then_some(Abort::Fault), "{n}");
    }
    rime_earned::hooks::strike(0);
}
#[test]
fn a_new_set_tests_the_tag_again_and_the_range() {
    let form = |f: &dyn Fn(&mut rime_earned::Signer)| {
        let mut s = keys().signer(3);
        f(&mut s);
        probe::formed(&s, 0x7f)
    };
    for how in [Bend::Edge, Bend::OtherKey, Bend::SharedSeed, Bend::OwnSeed, Bend::Drawn, Bend::HighBit] {
        assert_eq!(form(&|s| probe::bend_signer(s, how)).err(), Some(Abort::Nobody), "{how:?}");
    }
    for which in 0..72 {
        assert_eq!(form(&|s| probe::bend_names(s, which)).err(), Some(Abort::Nobody), "{which}");
    }
    for which in 0..2 {
        assert_eq!(form(&|s| probe::bend_seat(s, which)).err(), Some(Abort::Nobody), "{which}");
    }
    assert_eq!(form(&|s| plays::set_lm(plays::group_of(s), 7)).err(), Some(Abort::Nobody));
    // The least variance whose bound holds the largest coefficient of a part, and the bound below it.
    let rest = form(&|_| ()).expect("a rest").0;
    let most = |x: &[[i64; 256]]| x.iter().flatten().map(|v| v.unsigned_abs()).max().unwrap().div_ceil(12);
    let least = |reach: u64| (reach - 1) * (reach - 1) / 400 + 1;
    let (one, two) = (least(most(&rest[..7])), least(most(&rest[7..])));
    assert!(form(&|s| probe::set_range(s, one, two)).is_ok());
    assert_eq!(form(&|s| probe::set_range(s, one - 1, two)).err(), Some(Abort::Nobody));
    assert_eq!(form(&|s| probe::set_range(s, one, two - 1)).err(), Some(Abort::Nobody));
}
#[test]
fn a_failed_copy_refuses_the_values_that_read_it() {
    // On groups of two at 7 of 10, the rest of party 3 among the first seven reads each pair with 3, and the sets of
    // 3 and idle parties.
    let form = |z: u32| {
        let mut s = keys().signer(3);
        probe::fail_signer(&mut s, z);
        probe::formed(&s, 0x7f).err()
    };
    for z in [0b1000, 0b1001, 0b10_0000_1000, 0b11_0000_1000, 0b11_1000_1000] {
        assert_eq!(form(z), Some(Abort::Nobody), "{z:b}");
    }
    assert_eq!((form(0b11), form(0b10_0000_1001), form(0b11_0000_1001)), (None, None, None));
    let mut x = Fixed::new(&row(205));
    assert_eq!(x.failing(0b1100, 1, 0), [true, true, true]);
    assert_eq!(x.failing(0b10, 1, 1), [false, false, false]);
    assert_eq!(x.failing(0b11, 1, 0), [true, false, false]);
    // A copy that only a sum reads, and one that only a rest reads.
    assert_eq!(x.failing(0b10_0000_0011, 1, 9), [true, false, false]);
    assert_eq!(x.failing(0b110_0010, 1, 5), [true, true, false]);
    let c = Committee::new(&row(205), SEEDS, 1);
    let mut deal = Deal::new(&c.dealer, &c.description, &c.asks(7), &[1; 64]).unwrap();
    probe::fail_deal(&mut deal, 0b11);
    assert_eq!((deal.drawn(0).err(), deal.drawn(2).err()), (Some(Abort::Nobody), None));
}
#[test]
fn use_and_cd_are_tested_where_no_record_is_read() {
    let c = Committee::new(&row(205), SEEDS, 1);
    let start = |d: &[u8]| Receiver::start(&c.seeds[3], d, &[7; 64]).err();
    assert_eq!(start(&flipped(&c.description, 5)), None);
    let mut other = c.description.clone();
    other[2] = 206;
    assert_eq!(
        (start(&flipped(&c.description, 76)), start(&other)),
        (Some(Abort::Refused), Some(Abort::Refused))
    );
    let mut runs = groups::describe(&row(205), &Use::Runs, 1, &enrolled(&c.seeds));
    assert_eq!(start(&runs), Some(Abort::Refused));
    runs[1] = 3;
    assert_eq!(start(&runs), Some(Abort::Malformed));
    // Two rows of one class differ in their records alone.
    assert_eq!(probe::numbers(&row(14)), probe::numbers(&row(110)));
    assert_ne!(probe::class_digest(&row(14)), probe::class_digest(&row(110)));
}
#[test]
fn both_ends_of_a_deal_hold_the_same_seeds() {
    let (a, b, c) = (keys().signer(2), keys().signer(5), keys().signer(9));
    assert!(
        probe::sum_with(&a, 5) == probe::sum_with(&b, 2) && probe::sum_with(&a, 9) == probe::sum_with(&c, 2)
    );
    assert!(probe::sum_with(&a, 5) != probe::sum_with(&a, 9));
}

/// The first, a middle and the last of n places.
fn places(n: usize) -> [usize; 3] {
    [0, n / 2, n - 1]
}
#[test]
fn a_description_is_tested_at_each_place() {
    let (c, k) = (Committee::new(&row(205), SEEDS, 1), keys());
    let (purpose, keys) = (Use::Deal(groups::dealer_key(&c.dealer).unwrap()), enrolled(&c.seeds));
    let changed = |purpose: &Use, f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut list = keys.clone();
        f(&mut list);
        groups::describe(&row(205), purpose, 1, &list)
    };
    let read = |d: Vec<u8>| groups::group(&d, &k.kid, &k.record).err();
    for (j, l) in [(1, 0), (5, 0), (5, 2), (5, 4), (9, 4)] {
        let identity = changed(&purpose, &|x| x[j] = [&x[l][..2592], &x[j][2592..]].concat());
        let kem = changed(&purpose, &|x| x[j] = [&x[j][..2592], &x[l][2592..]].concat());
        assert_eq!((read(identity), read(kem)), (Some(Abort::Nobody), Some(Abort::Nobody)), "{j} {l}");
    }
    for j in places(10) {
        assert_eq!(read(changed(&Use::Deal(keys[j][..2592].to_vec()), &|_| ())), Some(Abort::Nobody));
        assert!(changed(&purpose, &|x| x[j].push(0)).is_empty());
    }
    let two = changed(&purpose, &|x| [2, 7].iter().for_each(|&j| x[j][2592..2594].fill(255)));
    assert_eq!(read(two), Some(Abort::Party(2)));
}
#[test]
fn a_deal_stops_at_a_failed_draw_or_a_false_share_at_each_place() {
    let c = Committee::new(&row(205), SEEDS, 1);
    let asks = c.asks(7);
    let deal = |fails: u32, spoiled: usize| {
        probe::hook(fails, spoiled);
        let made = Deal::new(&c.dealer, &c.description, &asks, &[1; 64]);
        probe::hook(0, usize::MAX);
        made
    };
    for i in places(10) {
        assert_eq!(deal(1 << i, usize::MAX).err(), Some(Abort::Nobody), "{i}");
        assert_eq!(deal(0, i).err(), Some(Abort::Nobody), "{i}");
    }
    // The noise of the first part, the copy under it, and the noise of the last part.
    for (n, fails) in [(0, true), (1, true), (18, true), (20, false)] {
        rime_earned::hooks::fail_draw(n);
        assert_eq!(deal(0, 10).is_err(), fails, "{n}");
    }
    rime_earned::hooks::fail_draw(u64::MAX);
    let (own, other) = (deal(0, 10).unwrap(), Deal::new(&c.dealer, &c.description, &asks, &[2; 64]).unwrap());
    // Each draw that Drawn reads.
    rime_earned::hooks::fail_draw(u64::MAX);
    assert!(own.drawn(3).is_ok());
    for n in 0..rime_earned::hooks::fail_draw(u64::MAX) {
        rime_earned::hooks::fail_draw(n);
        assert_eq!(own.drawn(3).err(), Some(Abort::Nobody), "{n}");
    }
    rime_earned::hooks::fail_draw(u64::MAX);
    for j in [0, 4] {
        let foreign: Vec<_> = (0..10).map(|i| if i == j { &other } else { &own }.drawn(i).unwrap()).collect();
        let swapped = (0..10).map(|i| {
            own.drawn(if i == j {
                j + 1
            } else if i == j + 1 {
                j
            } else {
                i
            })
            .unwrap()
        });
        for bad in [foreign, swapped.collect()] {
            assert_eq!(deal(0, 10).unwrap().finish(bad).err(), Some(Abort::Refused), "{j}");
        }
    }
    // A load draws again, and stops at a failed copy of its own set or of one with another party.
    let k = keys();
    for (fails, due) in [(0b1000, true), (0b1001, true), (0b10_0000_1000, true), (0b11, false)] {
        probe::hook(fails, usize::MAX);
        let load = groups::load(&k.description, &k.kid, 3, &k.strings[3], &k.host_keys[3]);
        probe::hook(0, usize::MAX);
        assert_eq!(load.err(), due.then_some(Abort::Fault), "{fails:b}");
    }
}
#[test]
fn step_five_reads_each_polynomial_place_and_party() {
    let r = row(205);
    let less = |s: &mut [u32; 256], by: [u32; 256]| {
        s.iter_mut().zip(by).for_each(|(a, b)| *a = (*a + PRIME as u32 - b) % PRIME as u32)
    };
    for (l, c) in places(7).into_iter().flat_map(|l| places(256).map(|c| (l, c))) {
        assert!(!probe::step_five(&r, 6, |_, key| key[l][c] += 1), "{l} {c}");
        for i in [7, 8, 9] {
            assert!(!probe::step_five(&r, 6, |x, _| x[i][l][c] = (x[i][l][c] + 1) % PRIME as u32));
        }
    }
    for l in places(7) {
        assert!(!probe::step_five(&r, 6, |x, _| x.iter_mut().for_each(|s| s[l] = [3; 256])), "{l}");
        for i in places(10) {
            let zero = |x: &mut [Vec<[u32; 256]>], key: &mut [[u32; 256]]| {
                let by = x[i][l];
                x.iter_mut().for_each(|s| less(&mut s[l], by));
                less(&mut key[l], by);
            };
            assert!(!probe::step_five(&r, 6, zero), "{l} {i}");
        }
    }
}
#[test]
fn records_and_stores_are_tested_at_each_place() {
    let k = keys();
    for (r, at) in places(8).into_iter().flat_map(|r| places(256).map(|c| (r, c))) {
        let with = |value: u32| {
            let mut out = k.record.clone();
            let row = core::array::from_fn(|c| if c == at { value } else { ((c as u32 + 1) << 13) + 7 });
            mldsa::encode::pack(&row, 23, &mut out, 294 + 736 * r);
            groups::group(&k.description, &probe::name_of(&out), &out).err()
        };
        assert_eq!((with(4096), with(4097)), (None, Some(Abort::Malformed)), "{r} {at}");
    }
    let (string, key) = (&k.strings[3], &k.host_keys[3]);
    let load = |how| {
        groups::load(&k.description, &k.kid, 3, &probe::bent_string(&k.description, 3, string, key, how), key)
            .err()
    };
    for l in places(7) {
        assert_eq!(load(Bend::Lone(l, 256)), Some(Abort::Fault), "{l}");
        for c in places(256) {
            assert_eq!(load(Bend::Value(l, c, PRIME as u32)), Some(Abort::Fault), "{l} {c}");
        }
    }
    for c in places(256) {
        assert_eq!((load(Bend::Value(0, c, PRIME as u32 - 1)), load(Bend::Lone(3, c))), (None, None), "{c}");
    }
    for (j, l) in [(1, 0), (5, 0), (5, 2), (9, 0), (9, 8)] {
        assert_eq!(load(Bend::Copied(j, l, 0)), Some(Abort::Fault), "{j} {l}");
    }
    assert_eq!(load(Bend::Copied(5, 2, 1)), None);
    // Two faults of one kind do not cancel, and two equal values are no polynomial of zeros.
    for how in [Bend::WideTwice(0), Bend::WideTwice(1), Bend::ThreeKeys] {
        assert_eq!(load(how), Some(Abort::Fault));
    }
    assert_eq!(load(Bend::TwoOnes), None);
    // In memory a high bit shows at each place, also where the bytes of the store drop or absorb it.
    for (l, c) in [(0, 0), (3, 100), (0, 255)] {
        for bit in [20, 25, 31] {
            let mut s = k.signer(3);
            let value = probe::share_value(&s, l, c) | 1 << bit;
            probe::bend_signer(&mut s, Bend::Value(l, c, value));
            assert_eq!(probe::formed(&s, 0x7f).err(), Some(Abort::Nobody), "{l} {c} {bit}");
        }
    }
}
#[test]
fn a_failed_copy_shows_at_each_place_of_a_rest_and_a_sum() {
    for (number, i) in [(205, 3), (206, 3), (206, 0)] {
        let mut x = Fixed::new(&row(number));
        let all = (1u32..1 << 10).filter(|z| z >> i & 1 == 1 && z.count_ones() <= 4);
        for z in all.step_by(3) {
            let read = z.count_ones() <= if number == 205 { 2 } else { 3 } || z & 0x7f == 1 << i;
            assert_eq!(x.rest_fails(z, i, 0x7f), read, "{number} {z:b}");
        }
    }
}
#[test]
fn a_fault_in_what_waits_for_the_parcels_ends_the_deal() {
    let c = Committee::new(&row(205), SEEDS, 1);
    for which in 0..22 {
        let mut d = Deal::new(&c.dealer, &c.description, &c.asks(7), &[1; 64]).unwrap();
        let all: Vec<_> = (0..10).map(|i| d.drawn(i).unwrap()).collect();
        probe::flip(&mut d, which);
        assert_eq!(d.drawn(3).err(), (which > 0).then_some(Abort::Fault), "case {which}");
        assert_eq!(d.finish(all).err(), (which > 0).then_some(Abort::Fault), "case {which}");
    }
}
