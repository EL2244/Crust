//! A batch with sums of bits, given and carried wires, and the search after it has failed.
use super::firm::{Batch, coins, request};
use super::{KID, plane};
use mldsa::ring;
use seed_engine::firm::claims::{Roster, Signer};
use seed_engine::firm::crew::Crew;
use seed_engine::firm::dispute::{Basic, Held, Next, Outer, Read, Search};
use seed_engine::firm::tally::Birth;
use seed_engine::firm::{Data, Fault, spot};
use seed_engine::keys::{Keys, Terms};
use seed_engine::program::{Family, Form, Picks, Plan, Program, Public, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Set, fq};

/// Lanes of the vectors that the second program adds.
pub const LANES: usize = 300;

/// An adder on a value of a set, picks, an opened mask, and a given form in sources and carried residues.
pub struct More {
    pub plan: Plan,
    set: (Wire, Wire),
    picks: Picks,
    flags: Public,
    sources: [Wire; 2],
    given: Wire,
}

impl More {
    pub fn new(t: &Terms, preparers: Set) -> More {
        More::with_panels(t, preparers, None)
    }

    /// With a rank, the small panel starts there, and the last 2f + 1 preparers keep and open a product.
    pub fn with_panels(t: &Terms, preparers: Set, first: Option<usize>) -> More {
        More::build(t, preparers, first, false)
    }

    /// The program has one more given vector, which nobody gives.
    pub fn with_a_gap(t: &Terms, preparers: Set) -> More {
        More::build(t, preparers, None, true)
    }

    fn build(t: &Terms, preparers: Set, first: Option<usize>, gap: bool) -> More {
        let (mut p, list) = (Program::firm(t, preparers), members(preparers));
        let (slot, one) = (list.len() - 2 * t.f - 1, Family::One((1 << t.f) - 1));
        p.turn_to(slot);
        let seed = p.source(one, Ring::Bit, LANES);
        let value = p.of_set((1 << t.f) - 1, LANES, 0);
        let (a, mut carry) = (p.source(Family::All, Ring::Bit, LANES), p.zeros(LANES));
        let (picks, flags, mut sum) = (p.picks(LANES, 0), p.given_public(LANES, 0), value);
        for _ in 0..3 {
            let (x, y) = (p.xor(sum, carry), p.xor(a, carry));
            carry = p.keep(Form::product(x, y, Some(carry)), preparers, 0);
            let turned = p.concat(&[(x, 7, LANES - 7), (carry, 0, 7)]);
            let (picked, cut) = (p.pick(&[turned, a], picks), p.and(y, flags));
            let not = p.not(picked);
            sum = p.xor(not, cut);
        }
        let shown = p.open(Form::linear(sum), preparers, 0);
        let flipped = p.flip(carry, shown);
        p.open_parts(&[flipped], list[first.unwrap_or(0)..][..t.f + 1].iter().fold(0, |s, j| s | 1 << j), 0);
        let sources = [0; 2].map(|_| p.source(Family::All, Ring::Residue, LANES));
        let given = p.given(Ring::Residue, 40, 0, 0);
        let square = p.keep(Form::product(given, given, None), preparers, 0);
        p.open(Form::linear(square), preparers, 0);
        if gap {
            p.given_public(LANES, 0);
        }
        if first.is_some() {
            p.turn_to(0);
            let last = list[list.len() - 2 * t.f - 1..].iter().fold(0, |s, j| s | 1 << j);
            let [u, v] = [0; 2].map(|_| p.source(Family::All, Ring::Bit, 90));
            let kept = p.keep(Form::product(u, v, None), last, 0);
            p.open(Form::product(kept, u, None), last, 0);
        }
        More { plan: p.finish().expect("a plan"), set: (seed, value), picks, flags, sources, given }
    }

    fn lists() -> (Vec<u32>, Vec<u64>) {
        let flags: Vec<u32> = (0..LANES as u32).map(|l| (l % 3 > 0) as u32).collect();
        ((0..LANES as u32).map(|l| (l * l + 5) % 700).collect(), plane(&flags, 0))
    }
}

/// One of the two programs, at a party or at the coordinator.
#[allow(clippy::large_enum_variant)]
pub enum Play {
    First(Batch),
    Second(More),
}

/// A party's carried residues, which lie on x^f + n + 1.
pub struct At<'a>(pub &'a Play, pub usize, pub u32);

impl Outer for Play {
    fn reads(&self, _: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        let Play::Second(m) = self else { panic!("no given wire") };
        let mut out: Vec<_> =
            (0..2 * LANES).map(|i| (Read::Lane(m.sources[i % 2], i / 2), (i * lane + 1) as u32)).collect();
        out.extend([(Read::Carried(lane), 3), (Read::Carried(lane + 1), 5)]);
        (out, 9)
    }
}

impl Outer for At<'_> {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        self.0.reads(w, lane)
    }
}

impl Held for At<'_> {
    fn carried(&self, n: usize) -> Option<u32> {
        let f = self.0.plan().terms().f as u32;
        (n <= 40).then(|| ring::add(fq::power(self.1 as u32 + 1, f), n as u32 + 1 + self.2 * (n == 3) as u32))
    }
}

impl Play {
    pub fn plan(&self) -> &Plan {
        match self {
            Play::First(b) => &b.plan,
            Play::Second(m) => &m.plan,
        }
    }

    pub fn before(&self, at: &At, run: &mut Run) {
        let m = match self {
            Play::First(b) => return b.before(at.1, run),
            Play::Second(m) => m,
        };
        if run.done() == 0 {
            run.give_picks(m.picks, More::lists().0);
            run.give_public(m.flags, More::lists().1);
            if !run.known_bits(m.set.0).is_empty() {
                run.enter_bits(m.set.1, run.known_bits(m.set.0).iter().map(|x| x & x >> 1).collect());
            }
            let value = |read| match read {
                Read::Lane(w, l) => run.residues(w)[l],
                Read::Carried(n) => at.carried(n).unwrap(),
            };
            let lane = |l| {
                let (reads, constant) = self.reads(m.given, l);
                reads.iter().fold(constant, |s, &(r, a)| ring::add(s, ring::mul(a, value(r))))
            };
            let points = (0..40).map(lane).collect();
            run.give_residues(m.given, points);
        }
    }
}

/// What the cheaters do: on their state before they send, on their messages, and on their answers, where None is
/// silence. Steps 0 and 1 are Join, and step r + 1 is round r.
pub struct Cheat<'a> {
    pub who: Set,
    /// The rules that the search leaves out.
    pub rules: u64,
    pub carried: u32,
    /// The points that decide a key: 0 true, 1 false, 2 cut short, 3 missing.
    pub points: u8,
    pub alter: &'a mut dyn FnMut(usize, usize, &mut Run),
    pub sent: Sent<'a>,
    pub answer: Answer<'a>,
}

type Sent<'a> = &'a mut dyn FnMut(usize, usize, &mut Run, &mut Vec<u8>);
type Answer<'a> = &'a mut dyn FnMut(usize, &[u8], &mut Run, Vec<u8>) -> Option<Vec<u8>>;

/// How a play has ended.
#[derive(Debug, PartialEq)]
pub enum End {
    Ready,
    /// At once, or by the search.
    Out(Fault),
    /// An account on this row would fail for these parties.
    Accounts(Basic, Set),
}

/// The end, the kinds of the questions, and the bytes that the busiest party has sent in the search.
pub struct Record {
    pub end: End,
    pub path: Vec<u8>,
    pub bytes: usize,
}

pub struct Group {
    pub keys: Vec<Keys>,
    pub signers: Vec<Signer>,
    pub roster: Roster,
}

impl Group {
    pub fn new(keys: Vec<Keys>) -> Group {
        let (signers, public): (Vec<_>, Vec<_>) = (0..keys.len())
            .map(|j| Signer::new(&ct::secret([j as u8; 32]), j, &coins(j, 200)).unwrap())
            .unzip();
        Group { keys, signers, roster: Roster::new(&KID, &public).unwrap() }
    }
}

fn same(a: &Data, b: &Data) -> bool {
    a.words() == b.words()
        && a.residues() == b.residues()
        && a.k() == b.k()
        && a.f() == b.f()
        && a.p() == b.p()
}

/// Runs a batch up to its end or its first failure. The end is None if a tally has failed.
pub fn batch(g: &Group, crews: &[Crew], play: &Play, cheat: &mut Cheat) -> (Vec<Run>, Relay, Option<End>) {
    let (plan, ids, keys) = (play.plan(), play.plan().targets(), &g.keys);
    let (salts, request) = request(keys, plan.parties().preparers, 0);
    let mut relay = Relay::new(plan.clone(), &Birth::of(&request, b"").rid());
    let start = |(i, salt): (usize, _)| {
        Run::start_firm(&keys[ids[i]], &crews[i], salt, (&request, b""), plan.clone(), &coins(ids[i], 0))
            .unwrap()
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
    if let Play::Second(m) = play {
        relay.give_picks(m.picks, More::lists().0);
        relay.give_public(m.flags, More::lists().1);
    }
    for step in 0..plan.rounds() + 3 {
        for (i, &j) in ids.iter().enumerate().filter(|x| (cheat.who >> x.1) & 1 == 1) {
            (cheat.sent)(step, j, &mut runs[i], &mut sent[i]);
        }
        let replies = match relay.round_firm(&sent) {
            Ok(replies) => replies,
            Err(why) => return (runs, relay, Some(End::Out(why))),
        };
        for (i, (run, &j)) in runs.iter_mut().zip(&ids).enumerate() {
            let bad = (cheat.who >> j) & 1 == 1;
            if step == plan.rounds() + 2 {
                assert!(run.finish(&replies[i]).is_ok() || bad);
            } else if run.take(&keys[j], &replies[i]).is_ok() {
                if run.phase() == Phase::Working {
                    play.before(&At(play, j, cheat.carried * bad as u32), run);
                    run.prepare_only().unwrap();
                    if bad {
                        (cheat.alter)(step + 1, j, run);
                    }
                }
                sent[i] = run.send(&keys[j]).unwrap();
            } else {
                assert!(relay.passed() == Some(false) || bad);
                sent[i].clear();
            }
        }
        if relay.passed() == Some(false) {
            return (runs, relay, None);
        }
    }
    (runs, relay, Some(End::Ready))
}

/// A batch, and the search if it fails. An account fails if the claim is not what Run::true_point gives.
pub fn play(g: &mut Group, crews: &[Crew], play: &Play, mut cheat: Cheat) -> Record {
    let (mut runs, relay, end) = batch(g, crews, play, &mut cheat);
    let (ids, mut path, all) = (play.plan().targets(), Vec::new(), (1 << g.keys.len()) - 1);
    let mut bytes = vec![0; g.keys.len()];
    if let Some(end) = end {
        return Record { end, path, bytes: 0 };
    }
    let (mut search, mut next) = Search::without(relay, &g.keys[0].name, cheat.rules);
    runs.iter_mut().for_each(|run| assert!(run.open_batch().is_ok() || run.phase() == Phase::Apart));
    let end = loop {
        let mut answers = Vec::new();
        let from = match next {
            Next::End(fault) => break End::Out(fault),
            Next::Accounts(row, claims) => {
                let off = |(i, &j): (usize, &usize)| {
                    let truth = runs[i].true_point(&g.keys[j], &At(play, j, 0), row);
                    (!same(&truth, &claims[i]) as Set) << j
                };
                break End::Accounts(row, ids.iter().enumerate().map(off).sum());
            }
            Next::Ask(to, question) => {
                path.push(question[0]);
                for (i, &j) in ids.iter().enumerate().filter(|x| (to >> x.1) & 1 == 1) {
                    let bad = (cheat.who >> j) & 1 == 1;
                    let at = At(play, j, cheat.carried * bad as u32);
                    let out = runs[i].claim(&g.keys[j], (&mut g.signers[j], &KID), &at, &question).unwrap();
                    bytes[j] += out.len();
                    answers.push(if bad {
                        (cheat.answer)(j, &question, &mut runs[i], out)
                    } else {
                        Some(out)
                    });
                }
                to
            }
            Next::Key(request) => {
                path.push(9);
                for k in &g.keys {
                    let mut point = spot::point(k, &g.roster, &request).ok().map(|x| x.1);
                    bytes[k.me] += point.as_ref().map_or(0, Vec::len);
                    match (&mut point, cheat.points * ((cheat.who >> k.me) & 1) as u8) {
                        (Some(x), 1) => x[0] ^= 1,
                        (Some(x), 2) => drop(x.pop()),
                        (_, 3) => point = None,
                        _ => {}
                    }
                    answers.push(point);
                }
                all
            }
        };
        next = search.take(&g.roster, play, from, &answers);
        assert!(path.len() < 40);
    };
    Record { end, path, bytes: bytes.into_iter().max().unwrap() }
}
