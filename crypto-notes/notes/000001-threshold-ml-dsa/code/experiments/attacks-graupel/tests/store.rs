//! A writer of a store who cannot read it, but sees whether a load passes. The duty that is dropped: nobody else
//! writes the store (specs/graupel.md, section 12.1). The controls are the two guards of specs/definitions.md.
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use attacks_graupel::{forges, report, s1_under};
use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::key::{GroupKey, KeyShare};
use graupel::sharing::{SHARE_BYTES, lagrange};
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, PRIMES};
use harness::seed::fixed;
use mldsa::Xof;

#[derive(Clone, Copy, PartialEq)]
enum Guard {
    Checksum,
    Tag,
    TagAndStop,
    TagAndCipher,
}

/// A host's store of one record. The writer calls write and load, and holds no key of the host.
struct Store {
    bytes: Vec<u8>,
    guard: Guard,
    stopped: bool,
    loads: usize,
}

fn keyed(label: &[u8], input: &[u8], count: usize) -> Vec<u8> {
    let mut out = vec![0; count];
    Xof::kmac256(&fixed::<32>("key of the host", 0), label).with(input).finish_kmac_xof().squeeze(&mut out);
    out
}

fn cipher(bytes: &mut [u8]) {
    let stream = keyed(b"cipher", b"", bytes.len());
    bytes.iter_mut().zip(stream).for_each(|(x, y)| *x ^= y);
}

impl Store {
    fn new(share: &KeyShare, guard: Guard) -> Self {
        let mut bytes = share.sealed().to_vec();
        if guard == Guard::TagAndCipher {
            cipher(&mut bytes);
        }
        if guard != Guard::Checksum {
            bytes.extend(keyed(b"tag", &bytes, 32));
        }
        Self { bytes, guard, stopped: false, loads: 0 }
    }

    fn write(&mut self, at: usize, bytes: &[u8]) {
        self.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    }

    /// The host starts and loads its record. The writer sees whether it comes up.
    fn load(&mut self) -> bool {
        self.loads += 1;
        let mut sealed = &self.bytes[..];
        if self.guard != Guard::Checksum {
            let (body, tag) = sealed.split_at(sealed.len() - 32);
            let holds = keyed(b"tag", body, 32) == tag;
            self.stopped |= !holds && self.guard == Guard::TagAndStop;
            if self.stopped || !holds {
                return false;
            }
            sealed = body;
        }
        let mut sealed = sealed.to_vec();
        if self.guard == Guard::TagAndCipher {
            cipher(&mut sealed);
        }
        KeyShare::unseal(&sealed).is_ok()
    }

    /// The move: writes each candidate in turn at one place, until a load passes.
    fn find(&mut self, at: usize, candidates: &[Vec<u8>]) -> Option<usize> {
        candidates.iter().position(|c| {
            self.write(at, c);
            self.load()
        })
    }
}

fn key() -> (Dealt, Table<Clear>) {
    let dealt = deal_with(2, 3, &fixed("store", 0), &mut |s, table| table.extend_from_slice(&clear::part(s)));
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

const GUARDS: [(Guard, &str, bool); 4] = [
    (Guard::Checksum, "a checksum", true),
    (Guard::Tag, "a tag", true),
    (Guard::TagAndStop, "a tag, and a refused load stops the host", false),
    (Guard::TagAndCipher, "a tag on an encrypted store", false),
];

#[test]
fn the_writer_alone_reads_a_key_byte_by_byte() {
    let (dealt, bytes): (_, Vec<Vec<u8>>) = (key().0, (0..=255).map(|x| vec![x]).collect());
    let at = GroupKey::BYTES + 1 + SHARE_BYTES + 3 * 32;
    for (guard, name, reads) in GUARDS {
        let mut store = Store::new(&dealt.shares[0], guard);
        let read: Option<Vec<u8>> = (at..at + 8).map(|p| Some(store.find(p, &bytes)? as u8)).collect();
        let right = read.is_some_and(|r| r == dealt.shares[0].coin_key()[..8]);
        report(&format!("eight bytes of the coin key under {name}"), right, &reads.to_string());
        println!("{} loads", store.loads);
    }
}

/// Beside T - 1 corrupt shares a value of the stored share is one of three, since the opening key is ternary.
#[test]
fn beside_one_corrupt_party_of_two_the_writer_takes_the_key() {
    let (dealt, table) = key();
    let (p, corrupt) = (PRIMES[0], dealt.shares[2].share());
    let (of_key, of_corrupt) = (lagrange(&[0, 3], 1, 0)[0], lagrange(&[0, 3], 1, 3)[0]);
    for (guard, name, reads) in GUARDS {
        let mut store = Store::new(&dealt.shares[0], guard);
        let value = |k: usize| {
            // Two values of 28 bits fill seven bytes, and each has three bytes of its own.
            let (at, shift) = (GroupKey::BYTES + 1 + 7 * (k / 2) + 4 * (k % 2), 4 * (k % 2));
            let form = |x: u64| {
                let residue = (of_corrupt * corrupt[k] as u64 + of_key * x) % p;
                (residue >> shift).to_le_bytes()[..3].to_vec()
            };
            let found = store.find(at, &[form(0), form(1), form(p - 1)])?;
            Some([0, 1, -1][found])
        };
        let opening: Option<Vec<i64>> = (0..DEGREE).map(value).collect();
        let forged = opening.is_some_and(|ok| forges(&dealt.group.public_key, &s1_under(&table, &ok)));
        report(&format!("forgery from the store of party 1 under {name}"), forged, &reads.to_string());
        println!("{} loads", store.loads);
    }
}
