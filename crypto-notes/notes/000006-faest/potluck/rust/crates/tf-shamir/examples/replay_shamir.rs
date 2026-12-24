//! Prints transcripts for `lean/Test/Replay/Shamir.lean`. The line `committee` of the program gives the number of parties, 1
//! for seeded or 0 for dealt masks, and [`Tuning::direct_bytes`]. The line `shift` has an element of the small field for every
//! party, which it adds to its share of each certificate.

#[path = "../../tf-rep3/examples/calls/mod.rs"]
mod calls;

use tf_mpc::Security;
use tf_net::cheat;
use tf_shamir::{Randomness, Shamir, Tuning};

/// Adds an element to the first lane of each share of this many bytes.
struct Shift(usize, usize);

impl cheat::Script for Shift {
    fn point(&mut self, site: &'static str, share: &mut [u8]) {
        if (site, share.len()) == ("shamir: opening share", self.1) {
            share
                .chunks_mut(16)
                .enumerate()
                .for_each(|(plane, bytes)| bytes[0] ^= (self.0 >> plane & 1) as u8);
        }
    }

    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed
    }
}

fn main() {
    let program = std::fs::read_to_string(std::env::args().nth(1).expect("a program")).expect("a file");
    let numbers = |name| -> Vec<usize> {
        let line = program.lines().find_map(|line| line.strip_prefix(name));
        line.iter().flat_map(|line| line.split(' ')).map(|word| word.parse().expect("a number")).collect()
    };
    let [parties, seeded, direct_bytes] = numbers("committee ")[..] else { panic!("three numbers") };
    let shift = numbers("shift ");
    let randomness = if seeded == 1 { Randomness::Seeded } else { Randomness::Dealt };
    // One cheater and the largest coalitions at both ends.
    let most = (parties - 1) / 2;
    let cheaters = [vec![1], (0..most).collect(), (parties - most..parties).rev().collect()];
    calls::print(parties, &cheaters, |net, limit| {
        let record_bytes = limit.unwrap_or(Tuning::new(parties).record_bytes);
        let shift = shift.get(net.me()).copied().unwrap_or(0);
        let tuning = Tuning { randomness, direct_bytes, record_bytes };
        let abb = Shamir::with_tuning(net, Security::Malicious128, tuning)?;
        if shift != 0 {
            cheat::follow(Shift(shift, 16 * (parties.ilog2() as usize + 1)));
        }
        Ok(abb)
    });
}
