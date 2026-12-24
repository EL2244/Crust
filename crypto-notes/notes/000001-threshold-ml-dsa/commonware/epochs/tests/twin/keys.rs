//! A second form of the key store's rules, written on the stored record.

use super::Dice;
use crate::slots::{self, RECORD, Record, SLOT, Slot, public};
use chain_core::{DIGEST, Digest, KEY, SIGNATURE, header::Header};
use chain_scheme::{Backend, VoteKey};

const DRAWN: usize = 3 * SLOT;
const USED: usize = DRAWN + DIGEST;
const SINCE: usize = USED + 1;
const COUNT: usize = SINCE + 8;
const VOTED: usize = COUNT + 8;
const MARKED: usize = VOTED + 8;

/// A backend whose key shows the first byte of its seed.
#[derive(Clone, Debug)]
struct Toy;

impl Backend for Toy {
    type Secret = ();
    type Public = ();

    fn generate(seed: &[u8; 32]) -> ((), [u8; KEY]) {
        ((), [seed[0]; KEY])
    }

    fn expand(_: &[u8; KEY]) {}

    fn sign(_: &(), _: &[u8]) -> [u8; SIGNATURE] {
        [0; SIGNATURE]
    }

    fn verify(_: &(), _: &[u8], _: &[u8]) -> bool {
        false
    }
}

type Coins = ([u8; 32], [u8; 32]);

fn get(record: &Record, slot: Slot) -> Option<Coins> {
    let at = SLOT * slot as usize;
    let part = |from: usize| record[from..from + 32].try_into().unwrap();
    (record[at] == 1).then(|| (part(at + 1), part(at + 33)))
}

fn put(record: &mut Record, slot: Slot, coins: Option<&Coins>) {
    let at = SLOT * slot as usize;
    record[at..at + SLOT].fill(0);
    if let Some(coins) = coins {
        record[at] = 1;
        record[at + 1..at + 33].copy_from_slice(&coins.0);
        record[at + 33..at + SLOT].copy_from_slice(&coins.1);
    }
}

fn next(record: &Record, domain: &Digest) -> Option<Coins> {
    get(record, Slot::Next).filter(|_| record[DRAWN..USED] == *domain)
}

fn settle(
    stored: &mut Record,
    listed: Option<&VoteKey>,
    origin: &Header,
    enters: bool,
    spoiled: bool,
) -> bool {
    if origin.height.to_be_bytes()[..] < stored[SINCE..COUNT] {
        return false;
    }
    let is_listed = |coins: &Coins| listed.is_some_and(|key| public::<Toy>(&coins.0) == *key);
    let mut record = *stored;
    let above = origin.height.to_be_bytes()[..] > record[SINCE..COUNT];
    if enters || above {
        record[USED] = u8::from(enters);
    }
    if above {
        record[MARKED] = 0;
    }
    record[SINCE..COUNT].copy_from_slice(&origin.height.to_be_bytes());
    let held = [Slot::Running, Slot::Next, Slot::Offered].map(|slot| (slot, get(stored, slot)));
    let running = held.iter().find(|(_, coins)| coins.as_ref().is_some_and(is_listed));
    put(&mut record, Slot::Running, running.and_then(|(_, coins)| coins.as_ref()));
    if let Some((Slot::Offered, _)) = running {
        put(&mut record, Slot::Offered, None);
    }
    if next(stored, &origin.digest()).is_none() && !spoiled {
        put(&mut record, Slot::Next, None);
    }
    *stored = record;
    true
}

fn skip(record: &mut Record, listed: Option<&VoteKey>, origin: &Header) -> bool {
    let offered = get(record, Slot::Offered).map(|coins| public::<Toy>(&coins.0));
    let erases = record[MARKED] == 1
        && origin.height.to_be_bytes()[..] > record[SINCE..COUNT]
        && offered.as_ref() != listed;
    if erases {
        put(record, Slot::Offered, None);
    }
    erases
}

fn keeps_offer(record: &Record, listed: Option<&VoteKey>, seated: Option<&VoteKey>) -> bool {
    let held = get(record, Slot::Offered).map(|coins| public::<Toy>(&coins.0));
    held.is_some() && ([listed, seated].contains(&held.as_ref()) || record[MARKED] == 1)
}

fn set_count(record: &mut Record, value: u64, voted: Option<u64>) {
    record[COUNT..VOTED].copy_from_slice(&value.to_be_bytes());
    if let Some(epoch) = voted {
        record[VOTED..MARKED].copy_from_slice(&(epoch + 1).to_be_bytes());
    }
}

fn forget_votes(record: &mut Record) {
    if record[USED] == 1 {
        put(record, Slot::Running, None);
        record[USED] = 0;
    }
    record[VOTED..MARKED].fill(0);
}

/// Counts the calls on which the two forms differ, from records that are at times filled with noise.
fn play(spoiled: bool) -> usize {
    let (mut dice, mut differ) = (Dice(7), 0);
    let (mut lib, mut alt) = ([0; RECORD], [0; RECORD]);
    let turn = |height| Header { height, parent: [0; 48], domain: [0; 48], next: [1; 48], body: [0; 48] };
    for _ in 0..20_000 {
        if dice.once(200) {
            lib =
                core::array::from_fn(
                    |at| if (SINCE..SINCE + 7).contains(&at) { 0 } else { dice.below(3) as u8 },
                );
            alt = lib;
        }
        let coins = ([dice.below(4) as u8; 32], [dice.next() as u8; 32]);
        let mut key = || (!dice.once(4)).then(|| VoteKey::new([dice.below(4) as u8; KEY]));
        let (listed, seated) = (key(), key());
        let reached = u64::from_be_bytes(alt[SINCE..COUNT].try_into().unwrap());
        let origin = turn((reached + dice.below(3) as u64).saturating_sub(1));
        let (domain, enters) = (origin.digest(), dice.once(2));
        let (value, voted) = (dice.next(), dice.once(2).then(|| dice.next() >> 1));
        let mut agree = true;
        match dice.below(8) {
            0 => {
                slots::offer(&mut lib, &coins.0, &coins.1);
                put(&mut alt, Slot::Offered, Some(&coins));
            }
            1 => {
                slots::draw(&mut lib, &coins.0, &coins.1, &domain);
                put(&mut alt, Slot::Next, Some(&coins));
                alt[DRAWN..USED].copy_from_slice(&domain);
            }
            2 => {
                slots::mark(&mut lib);
                alt[MARKED] = 1;
            }
            3 => {
                slots::set_count(&mut lib, value, voted);
                set_count(&mut alt, value, voted);
            }
            4 => {
                slots::forget_votes(&mut lib);
                forget_votes(&mut alt);
            }
            5 => {
                agree = slots::skip::<Toy>(&mut lib, listed.as_ref(), origin.height)
                    == skip(&mut alt, listed.as_ref(), &origin)
            }
            _ => {
                agree = slots::settle::<Toy>(&mut lib, listed.as_ref(), &origin, enters)
                    == settle(&mut alt, listed.as_ref(), &origin, enters, spoiled)
            }
        }
        let number = |at: usize| u64::from_be_bytes(alt[at..at + 8].try_into().unwrap());
        let all = [Slot::Running, Slot::Next, Slot::Offered];
        let mut held = all.into_iter().filter_map(|slot| get(&alt, slot));
        let found = held.find(|coins| Some(public::<Toy>(&coins.0)) == listed);
        agree &= lib == alt
            && slots::find::<Toy>(&alt, listed.as_ref()).and_then(|slot| get(&alt, slot)) == found
            && all.into_iter().all(|slot| slots::holds(&alt, slot) == get(&alt, slot).is_some())
            && all.into_iter().all(|slot| slots::place(slot) == SLOT * slot as usize)
            && slots::drawn(&alt, &domain) == next(&alt, &domain).is_some()
            && slots::keeps_offer::<Toy>(&alt, listed.as_ref(), seated.as_ref())
                == keeps_offer(&alt, listed.as_ref(), seated.as_ref())
            && (slots::count(&alt), slots::voted(&alt)) == (number(COUNT), number(VOTED).checked_sub(1));
        let (chain, keys, has) = (dice.below(4) as u64, dice.below(4) as u64, dice.once(2));
        let apart = !matches!(chain.checked_sub(keys), Some(0 | 1));
        let noted = chain.checked_sub(1);
        agree &= slots::level(chain, keys) == apart.then_some(chain.max(keys) + 1)
            && slots::lost(noted, keys, has) == (noted > Some(keys) || (noted == Some(keys) && !has));
        differ += usize::from(!agree);
        alt = lib;
    }
    differ
}

#[test]
fn the_key_store_agrees_with_its_twin() {
    assert_eq!(play(false), 0);
    assert!(play(true) > 0, "the control differs");
}
