//! Two ends of a pair on dealt values of the engine.
#![allow(dead_code)]
use glaze_lasting::draws::Draws;
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::BASE;
use glaze_lasting::setup::transfers::{Handed, Pair};
use harness::seed::fixed;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

/// The transfers for 31 trees of depth 11.
pub const COUNT: usize = 341;
pub const SID: [u8; 64] = [8; 64];

/// The keys of n parties toward each other.
pub fn links(n: usize) -> Vec<Pairs> {
    let all = Vec::from_iter(0..n);
    let keys = |i: usize| Vec::from_iter((0..n).map(|j| fixed("pair", (64 * i.min(j) + i.max(j)) as u64)));
    all.iter().map(|&i| Pairs::new(&Member::made([1; 64], i, 2, &keys(i)).expect("a member"), &all)).collect()
}

/// The grower and the holder of a pair, in this order, and the last message that left.
pub struct Ends {
    pub pair: [Pair; 2],
    pub draws: [Draws; 2],
    pub last: Vec<u8>,
    /// What builds the holder anew, and what it has read.
    made: ([usize; 2], usize, u64),
    read: Vec<Vec<u8>>,
}

fn handed(seed: u64) -> [Handed; 2] {
    let dealer = Draws::new(&fixed("dealer", seed), &SID);
    let (a, d, k) = (
        dealer.uniform_p("a", 0, BASE),
        dealer.uniform_p("d", 0, 5 * BASE / 4),
        dealer.uniform_p("k", 0, 5 * BASE),
    );
    let z: Vec<Fp> = (0..5 * BASE).map(|i| k[i] + a[i / 5] * d[5 * (i / 20) + i % 5]).collect();
    [Handed { wide: k, other: d }, Handed { wide: Secret::new(z), other: a }]
}

impl Ends {
    pub fn new(numbers: [usize; 2], count: usize, seed: u64) -> Ends {
        Ends::changed(numbers, count, seed, &|_, _| ())
    }

    pub fn changed(
        numbers: [usize; 2],
        count: usize,
        seed: u64,
        change: &dyn Fn(usize, &mut Handed),
    ) -> Ends {
        Ends::named(numbers, count, seed, &SID, change)
    }

    pub fn named(
        numbers: [usize; 2],
        count: usize,
        seed: u64,
        sid: &[u8; 64],
        change: &dyn Fn(usize, &mut Handed),
    ) -> Ends {
        let [mut g, mut h] = handed(seed);
        change(0, &mut g);
        change(1, &mut h);
        let pair = [
            Pair::new(sid, numbers[0], numbers[1], g, count),
            Pair::new(sid, numbers[1], numbers[0], h, count),
        ];
        let draws = [0, 1].map(|i| Draws::new(&fixed("end", 2 * seed + i), &SID));
        Ends { pair, draws, last: Vec::new(), made: (numbers, count, seed), read: Vec::new() }
    }

    /// Turns 0 to stop. The change meets the message of each turn. It gives the turn that refused.
    pub fn until(
        &mut self,
        stop: usize,
        change: &mut dyn FnMut(usize, &mut Vec<u8>),
    ) -> Result<(), (usize, Abort)> {
        for turn in 0..=stop {
            let (acts, incoming) = (1 - turn % 2, core::mem::take(&mut self.last));
            self.read.push(if acts == 1 { incoming.clone() } else { Vec::new() });
            let none = self.pair[1 - acts].turn(turn, &self.draws[1 - acts], &[]).map_err(|e| (turn, e))?;
            assert!(none.is_empty());
            self.last = self.pair[acts].turn(turn, &self.draws[acts], &incoming).map_err(|e| (turn, e))?;
            change(turn, &mut self.last);
        }
        Ok(())
    }

    pub fn play(&mut self, change: &mut dyn FnMut(usize, &mut Vec<u8>)) -> Result<(), (usize, Abort)> {
        self.until(7, change)
    }

    /// A copy of the holder, which has read the same messages.
    pub fn holder_again(&self) -> Pair {
        let (numbers, count, seed) = self.made;
        let [_, h] = handed(seed);
        let mut pair = Pair::new(&SID, numbers[1], numbers[0], h, count);
        for (turn, m) in self.read.iter().enumerate() {
            pair.turn(turn, &self.draws[1], m).expect("as before");
        }
        pair
    }
}
