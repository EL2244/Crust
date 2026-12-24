//! The crate's rules beside a second form, not an independent one, on seeded random and hostile inputs. Each
//! comparison is also run on planted changes of the second form, which it must find.

#[path = "second/mod.rs"]
mod alt;
mod forms;
mod laws;
mod records;
mod rules;
mod votes;
mod wire;

use chain_core::{
    Digest, KEY,
    committee::{Committee, Member},
    list,
    vote::message,
};
use chain_scheme::{Backend, Plain};
use std::{cell::Cell, fmt::Debug, panic::AssertUnwindSafe};

thread_local!(static PLANT: Cell<u8> = const { Cell::new(0) });

/// One if the change with this number is switched on.
fn planted(number: u8) -> usize {
    usize::from(PLANT.get() == number)
}

/// The first difference between the two forms.
type Outcome = Result<(), String>;

fn same<T: PartialEq + Debug>(what: &str, alt: T, lib: T) -> Outcome {
    let short = |value: &T| format!("{value:?}").chars().take(300).collect::<String>();
    if alt == lib { Ok(()) } else { Err(format!("{what}: {} against {}", short(&alt), short(&lib))) }
}

/// The forms agree, and differ under each planted change. A panic of the changed form counts as a difference.
fn compare(plants: &[u8], run: impl Fn() -> Outcome) {
    run().unwrap();
    for plant in plants {
        PLANT.set(*plant);
        let outcome = std::panic::catch_unwind(AssertUnwindSafe(&run));
        PLANT.set(0);
        assert!(!matches!(outcome, Ok(Ok(()))), "change {plant} was not found");
    }
}

struct Draw(u64);

impl Draw {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.word() % n as u64) as usize
    }

    /// True once in n times.
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())].clone()
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.word() as u8).collect()
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        std::array::from_fn(|_| self.word() as u8)
    }

    /// Flips a bit, cuts, lengthens or zeroes the end.
    fn spoil(&mut self, bytes: &[u8]) -> Vec<u8> {
        let (mut out, at) = (bytes.to_vec(), self.below(bytes.len().max(1)));
        match self.below(5) {
            0 | 1 if !out.is_empty() => out[at] ^= 1 << self.below(8),
            2 => out.truncate(at),
            3 => out[at.min(bytes.len())..].fill(0),
            _ => out.push(self.below(2) as u8),
        }
        out
    }
}

/// Members whose keys sign under any domain.
struct Signers {
    secrets: Vec<<Plain as Backend>::Secret>,
    committee: Committee,
}

impl Signers {
    fn new(n: usize) -> Self {
        let (secrets, keys): (Vec<_>, Vec<[u8; KEY]>) =
            (0..n).map(|i| Plain::generate(&[i as u8; 32])).unzip();
        let members = keys.iter().enumerate().map(|(i, key)| Member { id: [i as u8; 48], key: *key });
        Signers { secrets, committee: Committee::new(members.collect()).unwrap() }
    }

    fn list(&self, domain: &Digest, who: &[usize], body: &[u8]) -> Vec<u8> {
        let mut out = list::encode_head(self.secrets.len(), who).unwrap();
        who.iter().for_each(|i| out.extend(Plain::sign(&self.secrets[*i], &message(domain, *i, body))));
        out
    }
}
