//! The deal on small groups at 7 of 10, on groups of three (specs/rime-earned.md, section 10, "A deal"). Parties 0 to 5
//! cheat. The slips of a dealer are changes to the crate in variants/earned-keys-slip-*.toml, and the runs on the crate
//! as it is built are their controls.
#[path = "common/earned_keys_coin.rs"]
mod coin;
#[path = "common/earned.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_keys.rs"]
mod kit;

use attacks_earned::{compare, source};
use common::groups::{Committee, hand_out};
use common::steps::long as h;
use harness::seed::Seeds;
use kit::{KEM, SIG, host_key, joined, le2, sets, unpacked, xor};
use rime_earned::Row;
use rime_earned::groups::{self, Deal, Dealt, NotTaken, Receiver, probe};
use std::collections::HashSet;

const RECORD: usize = 6182;
const STORED: &str = include_str!("../results/earned-keys-deal.txt");

fn committee() -> Committee {
    Committee::new(&Row::find(216).unwrap(), Seeds::Fixed("deal"), 1)
}
fn deal(c: &Committee, asks: &[Vec<u8>], draw: u64) -> Dealt {
    hand_out(Deal::new(&c.dealer, &c.description, asks, &source("deal", 0, draw)).unwrap(), 10, 4).unwrap()
}
/// The store in a parcel, if the party takes it.
fn take(r: Receiver, parcel: &[u8], i: usize) -> Result<Vec<u8>, NotTaken> {
    r.take(parcel, &host_key(i)).map(|x| x.string()[RECORD..x.string().len() - 32].to_vec())
}
fn loads(c: &Committee, d: &Dealt, i: usize, store: &[u8]) -> bool {
    let string = probe::sealed(&host_key(i), 2, &[&d.record[..], store].concat());
    groups::load(&c.description, &d.kid, i as u16, &string, &host_key(i)).is_ok()
}

/// Party 0 reads the coin of its own ciphertext, and tries it on the link keys in the asks of the holders.
#[test]
fn a_parcel_on_the_coin_of_another_opens_that_one() {
    let c = committee();
    let (waiting, asks): (Vec<_>, Vec<_>) = (0..10).map(|i| c.receiver(i, 9)).unzip();
    let (d, did) = (deal(&c, &asks, 0), groups::description_id(&c.description));
    let m = coin::coin(&probe::of_receiver(&waiting[0], &c.seeds[0], &[9; 64]).0, &d.parcels[0][..KEM]);
    let open = |i: usize| {
        let (mut ss, p) = ([0; 32], &d.parcels[i]);
        let fits = rime::parts::encaps(&asks[i][..KEM], &m, &mut ss) == p[..KEM];
        let boxed = &p[KEM + RECORD..p.len() - SIG];
        fits.then(|| xor(boxed, &h("parcel-pad", &[&did, &le2(i), &p[..KEM], &ss], boxed.len())))
    };
    let stores: Vec<_> =
        waiting.into_iter().enumerate().map(|(i, r)| take(r, &d.parcels[i], i).ok().unwrap()).collect();
    assert!(open(0).as_ref() == Some(&stores[0]), "the coin opens the own parcel");
    let read: Vec<_> =
        (0..10).filter_map(|i| Some((i, if i < 6 { stores[i].clone() } else { open(i)? }))).collect();
    let share = |i| unpacked(&read.iter().find(|x| x.0 == i).unwrap().1[32 * 46..], 20, 7);
    let s1 = joined(&read.iter().map(|x| x.0).collect::<Vec<_>>(), share);
    let pk = groups::group(&c.description, &d.kid, &d.record).unwrap().public_key().to_vec();
    let line = format!(
        "row 216: {} of 10 load, the cheaters read {} stores of holders, {}",
        (0..10).filter(|&i| loads(&c, &d, i, &stores[i])).count(),
        read[6..].iter().filter(|x| x.1 == stores[x.0]).count(),
        if judge::forges(&pk, &s1) { "a forgery" } else { "no forgery" }
    );
    compare("coin of a parcel", &[line], STORED);
}

/// All follow the steps, and the judge looks for the pair keys and seeds of holders alone in the stores of cheaters.
#[test]
fn a_pair_key_or_seed_in_a_wrong_store_passes_all_tests() {
    let c = committee();
    let (waiting, asks): (Vec<_>, Vec<_>) = (0..10).map(|i| c.receiver(i, 9)).unzip();
    let d = deal(&c, &asks, 0);
    let taken = |(i, r): (usize, _)| take(r, &d.parcels[i], i).unwrap_or(vec![0; 32 * 46]);
    let stores: Vec<_> = waiting.into_iter().enumerate().map(taken).collect();
    let known: HashSet<_> = stores[..6].iter().flat_map(|s| s[..32 * 46].chunks(32)).collect();
    let pairs = |i: usize| (0..10).filter(move |&j| j != i).map(move |j| kit::ids_of([i, j].into_iter()));
    let named =
        |i: usize| pairs(i).chain([vec![i]]).chain(sets(10, 3).into_iter().filter(move |s| s.contains(&i)));
    let fields: HashSet<_> = (6..10).flat_map(|i| named(i).zip(stores[i].chunks(32))).collect();
    let read =
        |size| fields.iter().filter(|x| x.0.len() == size && x.0[0] > 5 && known.contains(x.1)).count();
    let line = format!(
        "row 216: {} of 10 take and load, the cheaters hold {} pair keys and {} seeds of holders alone",
        (0..10).filter(|&i| loads(&c, &d, i, &stores[i])).count(),
        read(2),
        read(3)
    );
    compare("fields of stores", &[line], STORED);
}

/// The disk of a dealer's host. A host that keeps the rule writes a mark on did before it deals, and refuses where the
/// mark stands.
#[derive(Clone)]
struct Disk {
    seed: [u8; 64],
    marks: Option<HashSet<[u8; 64]>>,
}
impl Disk {
    fn deal(&mut self, description: &[u8], asks: &[Vec<u8>], draw: u64) -> Option<Dealt> {
        let new = self.marks.as_mut().is_none_or(|m| m.insert(groups::description_id(description)));
        new.then(|| {
            hand_out(Deal::new(&self.seed, description, asks, &source("deal", 0, draw)).unwrap(), 10, 4)
                .unwrap()
        })
    }
}
/// A crash comes after five parcels have left and before the seed is erased. The host starts again on the same asks, and
/// the other five parties get the parcels of a second deal.
#[test]
fn old_asks_verify_in_a_second_deal() {
    let play = |(name, marks, backup): (_, Option<_>, _)| {
        let c = committee();
        let (waiting, asks): (Vec<_>, Vec<_>) = (0..10).map(|i| c.receiver(i, 9)).unzip();
        let mut disk = Disk { seed: c.dealer, marks };
        let (mut saved, first) = (disk.clone(), disk.deal(&c.description, &asks, 0).unwrap());
        let Some(second) = if backup { &mut saved } else { &mut disk }.deal(&c.description, &asks, 1) else {
            return format!("row 216, {name}: the second deal does not start");
        };
        let (mut count, deals) = ([0; 2], [&first, &second]);
        for (i, r) in waiting.into_iter().enumerate() {
            let d = deals[i / 5];
            count[i / 5] += usize::from(loads(&c, d, i, &take(r, &d.parcels[i], i).ok().unwrap()));
        }
        let keys = if first.record[262..294] != second.record[262..294] { "two keys" } else { "one key" };
        format!(
            "row 216, {name}: {keys} under one description, with {} and {} stores of the 7 that sign",
            count[0], count[1]
        )
    };
    let hosts = [
        ("no mark", None, false),
        ("a mark", Some(HashSet::new()), false),
        ("a mark, and a backup from before it", Some(HashSet::new()), true),
    ];
    compare("old asks", &hosts.map(play), STORED);
}

/// Party 9 asks, restarts and asks again. The dealer has taken the first ask, since it came before the restart or since
/// the network plays it again, or it takes the second.
#[test]
fn a_restart_or_an_old_ask_leaves_a_party_with_no_store() {
    let play = |(name, taken)| {
        let c = committee();
        let mut asks = c.asks(9);
        asks[9] = c.receiver(9, taken).1;
        let d = deal(&c, &asks, 0);
        match take(c.receiver(9, 9).0, &d.parcels[9], 9) {
            Ok(store) => {
                format!("row 216, deal on the {name} ask: a store, which loads {}", loads(&c, &d, 9, &store))
            }
            Err(NotTaken::Stays(_, e)) => {
                format!("row 216, deal on the {name} ask: no store, it waits on ({e:?})")
            }
            Err(NotTaken::Ended(e)) => format!("row 216, deal on the {name} ask: no store, it ends ({e:?})"),
        }
    };
    compare("restart", &[("first", 8), ("second", 9)].map(play), STORED);
}
