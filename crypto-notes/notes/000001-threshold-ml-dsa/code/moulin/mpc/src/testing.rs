//! A trusted dealer for tests of programs: it draws the slots, multiplies them and hands out additive shares.
use moulin_core::field::Fp;
use moulin_core::hash::{Stream, shake};
use moulin_core::secret::Secret;

use crate::channel::{Channel, Landed, Round};
use crate::coins::Coins;
use crate::field::F3;
use crate::gather::Gather;
use crate::hash::Uniform;
use crate::layout::{Layout, SLOTS};
use crate::mac::Rows;
use crate::parties::Side;
use crate::program::{Program, Wire, Wires};
use crate::rounds;
use crate::task::{Kind, Task};

/// SHAKE256 of a name.
pub fn tape(name: &str) -> Stream {
    shake(136, &[name.as_bytes()])
}

/// Additive shares of each value for this many parties.
pub fn share(values: &[Fp], parties: usize, stream: &mut Stream) -> Vec<Vec<Fp>> {
    let mut shares: Vec<Vec<Fp>> =
        (1..parties).map(|_| values.iter().map(|_| stream.value()).collect()).collect();
    let rest = values.iter().enumerate().map(|(i, &x)| shares.iter().fold(x, |x, s| x - s[i])).collect();
    shares.insert(0, rest);
    shares
}

/// The values that additive shares give.
pub fn sum(shares: &[impl AsRef<[Fp]>]) -> Vec<Fp> {
    (0..shares[0].as_ref().len()).map(|i| shares.iter().fold(Fp::ZERO, |x, s| x + s.as_ref()[i])).collect()
}

/// The programs of all parties and, last, of the coordinator.
pub struct World {
    /// The programs.
    pub programs: Vec<Program>,
    /// The slots of all ciphertexts and pairs.
    pub slots: Vec<Fp>,
}

impl World {
    /// Programs on slots from a tape.
    pub fn new(layout: &Layout, parties: usize, name: &str) -> Self {
        Self::with(layout, parties, name, |_| ())
    }

    /// The same, with a change to the slots of ciphertexts before they are multiplied.
    pub fn with(layout: &Layout, parties: usize, name: &str, change: impl FnOnce(&mut [Fp])) -> Self {
        let mut stream = tape(name);
        let mut slots: Vec<Fp> = layout.fresh().map(|_| stream.value()).collect();
        change(&mut slots);
        for p in 0..layout.pairs() {
            let [a, b] = layout.pair(p);
            (0..SLOTS).for_each(|c| slots.push(slots[SLOTS * a + c] * slots[SLOTS * b + c]));
        }
        let opened: Vec<Fp> =
            layout.products().filter(|&place| layout.shown(place)).map(|place| slots[place]).collect();
        let (shares, end) = (share(&slots, parties, &mut stream), layout.fresh().end);
        let party = |(i, own): (usize, &Vec<Fp>)| {
            let mut program = Program::new(layout, Secret::new(own[..end].to_vec()), i == 0);
            program.take_products(&own[end..], &opened);
            program
        };
        let mut programs: Vec<Program> = shares.iter().enumerate().map(party).collect();
        programs.push(Program::public(layout));
        programs[parties].take_products(&[], &opened);
        Self { programs, slots }
    }

    /// The same step at each program.
    pub fn each<T>(&mut self, step: impl FnMut(&mut Program) -> T) -> Vec<T> {
        self.programs.iter_mut().map(step).collect()
    }

    /// One round of openings, whose sums may be changed on the way back. It gives their count.
    pub fn open_with(&mut self, change: impl FnOnce(&mut [Fp])) -> usize {
        let mut sums = sum(&self.programs.iter().map(|p| p.pending().to_vec()).collect::<Vec<_>>());
        change(&mut sums);
        self.programs.iter_mut().for_each(|p| p.receive(&sums));
        sums.len()
    }

    /// One honest round of openings.
    pub fn open(&mut self) -> usize {
        self.open_with(|_| ())
    }

    /// The value of a wire.
    pub fn value(&self, wire: Wire) -> Fp {
        self.programs.iter().fold(Fp::ZERO, |x, p| x + p.share(wire))
    }

    /// The values of a vector.
    pub fn values(&self, wires: Wires) -> Vec<Fp> {
        (0..wires.len()).map(|i| self.value(self.programs[0].at(wires, i))).collect()
    }

    /// Whether one random combination of the opened values agrees with the slots, as the final check tests.
    pub fn openings_hold(&self) -> bool {
        let (weights, total) = self.programs[0].weigh(tape("weights"));
        weights.iter().zip(&self.slots).fold(Fp::ZERO, |x, (&w, &c)| x + w * c) == total
    }
}

/// The channels of parties 1 to n in a key generation after round 0. The tape "key i j" gives k_ij for i < j, the tape
/// "nonces" gives the nonces, and the committee's hash is 64 bytes 1.
pub fn channels(n: u8) -> Vec<Channel> {
    channels_on(&Vec::from_iter(1..=n))
}

/// Parties of a key generation on these rising numbers, one a place, after round 0. Pair keys come from the tapes
/// "key i j" on the parties' numbers, and the nonces from the tape "nonces".
pub fn channels_on(numbers: &[u8]) -> Vec<Channel> {
    let (kind, signers, n) = (Kind::KeyGen, numbers.to_vec(), numbers.len());
    let task = Task {
        design: *b"moulin-u",
        kind,
        attempts: 0,
        committee: [1; 64],
        signers,
        name: None,
        resharing: None,
    };
    let mut nonces = vec![0; 64 * n];
    tape("nonces").fill(&mut nonces);
    let party = |p: usize| {
        let i = numbers[p];
        let key = |&j: &u8| tape(&format!("key {} {}", i.min(j), i.max(j))).bytes::<32>();
        let keys = Secret::new(numbers.iter().flat_map(key).collect());
        let mut channel = Channel::party(task.clone(), 0, p, keys, None);
        channel.absorb(&Landed::whole(
            rounds::nonces(Side::Signers),
            channel.parties.clone(),
            nonces.clone(),
        ));
        channel
    };
    (0..n).map(party).collect()
}

/// One round through an honest coordinator. It gives each party's reply.
pub fn carry(parties: &mut [Channel], rounds: Vec<Round>) -> Vec<Vec<u8>> {
    let mut gather = Gather::new(rounds[0].fields.clone(), parties[0].parties.clone());
    for (place, round) in rounds.into_iter().enumerate() {
        gather.take(place, &parties[place].send(round).unwrap()).unwrap();
    }
    let (landed, private) = gather.close(Vec::new());
    private.iter().map(|own| [landed.all_common(), own].concat()).collect()
}

/// The same, with each reply as its party receives it.
pub fn landed(parties: &mut [Channel], rounds: Vec<Round>) -> Vec<Landed> {
    let replies = carry(parties, rounds);
    parties.iter_mut().zip(replies).map(|(party, reply)| party.receive(&reply).unwrap()).collect()
}

/// A party's coins, derived on its sid.
pub fn coins(party: &Channel) -> Coins {
    let mut coins = Coins::new(&[party.place as u8; 64], &[9; 64]);
    coins.derive(&party.sid);
    coins
}

/// Rows of one-time MACs on tapes.
pub mod rows {
    use super::*;

    fn elements(values: &[Fp]) -> Vec<F3> {
        (0..values.len() / 3).map(|i| crate::mac::element(values, i)).collect()
    }

    /// One party's rows on a tape: the shares of the keys, then of the masks, then of their products with the keys.
    pub fn on(tape: &mut Stream, rows: usize, width: usize, one: Fp, ties: Vec<Fp>) -> Rows {
        let (keys, masks) = (tape.uniform::<Fp>(3 * rows), tape.uniform::<Fp>(rows * width));
        let macs = tape.uniform::<Fp>(3 * rows * width);
        Rows::of(width, one, ties, elements(&keys), masks.to_vec(), elements(&macs))
    }

    /// True rows of bare masks, shared between two parties.
    pub fn dealt(rows: usize, width: usize) -> [Rows; 2] {
        let mut stream = tape("rows");
        let (keys, masks) = (stream.uniform::<Fp>(3 * rows), stream.uniform::<Fp>(rows * width));
        let macs =
            Vec::from_iter((0..rows * width).flat_map(|i| elements(&keys)[i / width].scale(masks[i]).0));
        let [keys, masks, macs] = [&keys[..], &masks[..], &macs[..]].map(|x| share(x, 2, &mut stream));
        let (one, ties) = ([Fp::ONE, Fp::ZERO], vec![Fp::ZERO; rows * width]);
        [0, 1].map(|i| {
            Rows::of(width, one[i], ties.clone(), elements(&keys[i]), masks[i].clone(), elements(&macs[i]))
        })
    }
}
