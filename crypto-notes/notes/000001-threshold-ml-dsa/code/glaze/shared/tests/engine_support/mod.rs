//! Random seeds for the engine alone, a plain evaluation of its coins, and a run through a coordinator that may lie.
use harness::meter::{Meter, Phase, To};
use pingo::Abort;
use pingo::coin::{ALIASES, THRESHOLDS};
use pingo::engine::{Coins, Engine, Layout, Next, Parts, Relay, Replies};
use pingo::hash::{self, Digest, Seed};
use pingo::params::{self, Derived, Row};
use pingo::seeds::{self, Seeds};
use pingo::stream;

/// What one signer holds.
pub struct Held {
    pub d: Derived,
    pub set: Vec<usize>,
    pub place: usize,
    pub seeds: Seeds,
    pub pairs: Vec<Seed>,
}

impl Held {
    pub fn parts(&self) -> Parts<'_> {
        Parts { d: &self.d, set: &self.set, place: self.place, seeds: &self.seeds, pairs: &self.pairs }
    }
}

fn seed_of(name: u8, group: u64) -> Seed {
    ct::secret(hash::bytes("pingo/test", &[&[name], &group.to_le_bytes()]))
}

/// The signers of the last T parties.
pub fn group(row: &Row, name: u8) -> Vec<Held> {
    let set: Vec<usize> = (row.n - row.t..row.n).collect();
    let held = |place| {
        let own =
            seeds::sets(row.t, row.f, place).iter().map(|&u| seed_of(name, seeds::group(&set, u))).collect();
        let pairs = set.iter().map(|&p| seed_of(name, 1 << p | 1 << set[place])).collect();
        let seeds = Seeds::new(&set, row.f, place, own).unwrap();
        Held { d: params::derive(row), set: set.clone(), place, seeds, pairs }
    };
    (0..row.t).map(held).collect()
}

/// The sum over the sets that lack a place (or over all sets) of the first bytes of their streams.
fn summed(row: &Row, name: u8, label: &str, input: &[u8], len: usize, lacking: usize) -> Vec<u8> {
    let set: Vec<usize> = (row.n - row.t..row.n).collect();
    let (mut sum, mut piece) = (vec![0u8; len], vec![0u8; len]);
    for u in seeds::sets(row.t, row.f, lacking) {
        let group = seeds::group(&set, u);
        stream::one(label, &seed_of(name, group), group, input).squeeze(&mut piece);
        sum.iter_mut().zip(&piece).for_each(|(s, p)| *s ^= p);
    }
    sum
}

/// The coins and the sums of the masks, by their definitions.
pub fn plain(row: &Row, name: u8, pid: &Digest, layout: Layout) -> Vec<(u16, u16)> {
    let width = 8 * layout.count().div_ceil(64);
    let fair = summed(row, name, "pingo/coin-draw", pid, width * (94 + row.chain), 31);
    let mut out = Vec::new();
    for b in 0..layout.blocks {
        let (input, actives) = ([&pid[..], &(b as u16).to_le_bytes()].concat(), row.actives(b % row.turns()));
        let len = 2 * layout.attempts * row.active;
        let masks: Vec<_> = actives.iter().map(|&i| summed(row, name, seeds::BIT, &input, len, i)).collect();
        for j in 0..layout.attempts {
            let k = b * layout.attempts + j;
            let bit = |i: usize| (fair[i * width + k / 8] >> (k % 8)) as usize & 1;
            let digit = |t: usize| {
                let cell = (0..4).map(|c| bit(47 * t + c) << c).sum::<usize>();
                let zero = (0..43).find(|s| bit(47 * t + 4 + s) == 0);
                let keep = zero.is_some_and(|s| THRESHOLDS[t][cell] >> (42 - s) & 1 == 1);
                if keep { cell as u16 } else { ALIASES[t][cell] as u16 }
            };
            let top =
                (0..row.chain).find(|s| bit(94 + s) == 0).map_or(params::derive(row).far, |s| 256 * s as u16);
            let word =
                |a: usize| u16::from_le_bytes([0, 1].map(|x| masks[a][2 * (j * row.active + a) + x])) % 8192;
            out.push((
                top + 16 * digit(1) + digit(0),
                (0..row.active).map(|a| word(a) as u32).sum::<u32>() as u16 % 8192,
            ));
        }
    }
    out
}

/// What a lying coordinator sees in a round, and the replies that it may change.
pub struct Turn<'a> {
    pub round: usize,
    pub last: bool,
    pub sent: &'a [Vec<u8>],
    pub replies: &'a mut [Vec<u8>],
    pub engines: &'a [Engine],
}

/// A run. Each signer starts on its name, and the run ends for all when one stops before the last reply.
pub fn run(
    meter: &mut Meter,
    held: &[Held],
    pids: &[Digest],
    layout: Layout,
    without: u32,
    lie: &mut dyn FnMut(Turn),
) -> Vec<Result<Coins, Abort>> {
    let ids: Vec<usize> = (0..held.len()).collect();
    meter.begin(Phase::Offline);
    let start = |i: usize, (), _: &[u8]| {
        #[cfg(feature = "lab")]
        if without != 0 {
            return Engine::start_without(&held[i].parts(), &pids[i], layout, without);
        }
        assert_eq!(without, 0, "rules are left out under the feature lab");
        Engine::start_on(&held[i].parts(), &pids[i], layout)
    };
    let first = meter.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), start);
    let (mut relay, mut round, mut moves) = (Relay::new(&held[0].d, &pids[0], layout), 1, first);
    loop {
        let Ok(all) = harness::meter::all(moves) else {
            return ids.iter().map(|_| Err(Abort::Test)).collect();
        };
        let (engines, sent): (Vec<Engine>, Vec<Vec<u8>>) = all.into_iter().unzip();
        let (mut replies, last) = match meter.coordinator(|| relay.round(&sent)) {
            Ok(Replies::All(one)) => (vec![one; ids.len()], false),
            Ok(Replies::Last(each, _)) => (each, true),
            Err(e) => return ids.iter().map(|_| Err(e)).collect(),
        };
        lie(Turn { round, last, sent: &sent, replies: &mut replies, engines: &engines });
        if last {
            let end = |i: usize, e: Engine, m: &[u8]| match e.step_on(&held[i].parts(), m)? {
                Next::Pass(coins) => Ok(coins),
                Next::Send(..) => Err(Abort::Refused),
            };
            let ends = meter.deliver_by_value(&ids, engines, To::Each(&replies), end);
            return ends.into_iter().map(|e| e.map_err(|_| Abort::Test)).collect();
        }
        moves = meter.round_by_value(&ids, engines, To::Each(&replies), |i, e, m| {
            match e.step_on(&held[i].parts(), m)? {
                Next::Send(e, out) => Ok((e, out)),
                Next::Pass(_) => Err(Abort::Refused),
            }
        });
        round += 1;
    }
}
