//! A resharing of helped Moulin under a corrupt coordinator, with the sealed layer on or off. Honest parties run the
//! crate's code. The coordinator reads what opens, changes replies, and writes the entries of corrupt new parties.
use crate::run::World;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::shamir::lagrange;
use moulin_helped::reshare;
use moulin_helped::sealed::Reshare;
use moulin_helped::tags::HELD;
use moulin_majority::Step;
use moulin_majority::channel::{Channel, empty};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::Keying;
use moulin_majority::deal::{Both, Deal, none};
use moulin_majority::ext::kem_key;
use moulin_majority::extension::Ext;
use moulin_majority::pairs::Greeting;
use moulin_majority::sealed::{Chain, Layer, Opened, Source, sealed_task};
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Landed, Reply};

type Messages = Vec<Option<Vec<u8>>>;

/// 0 for values mod P, and 1 for values mod q.
pub fn side<F: Scalar>() -> usize {
    usize::from(F::MODULUS != Fp::MODULUS)
}

/// What the coordinator holds of a round: the fields, the messages as they came and as they opened, and the reply.
#[derive(Clone)]
pub struct Round {
    pub fields: Vec<Field>,
    pub wire: Messages,
    pub inner: Messages,
    pub reply: Reply,
}

/// What a corrupt new party knows: its keys, and its points of the deal.
pub struct Cheater {
    pub ch: Channel,
    greeting: Option<Greeting>,
    dealt: Both,
    /// Whether the adversary writes its entries.
    taken: bool,
}

impl Cheater {
    /// Its points of the masks, of the six elements of the test, of the blind and of the coin.
    pub fn dealt<F: Scalar>(&self) -> Vec<F> {
        read_values(&if side::<F>() == 0 { write_values(&self.dealt.0) } else { write_values(&self.dealt.1) })
    }
}

pub struct Move {
    pub task: Task,
    pub rounds: Vec<Round>,
    pub cheaters: Vec<Cheater>,
    /// The shares that new parties have stored, and the count of those that have confirmed.
    pub stored: Vec<Share>,
    pub confirmed: usize,
    parties: Vec<Option<Reshare>>,
    wire: Messages,
    /// In a run on copies, the first run. The messages of parties that do not run again can only be replayed.
    record: Vec<Round>,
    follower: reshare::Reshare,
    chain: Chain,
}

impl Move {
    /// Starts a move from the first T machines to the machines from first on. The last new parties are corrupt. A
    /// second start on the same draw gives copies.
    pub fn start(w: &World, on: &Shared, to: &Committee, first: usize, cheaters: usize, draw: u64) -> Self {
        let t = on.committee.t();
        let task = Task::reshare(on, &Vec::from_iter(1..=t as u8), to).unwrap();
        let task = if w.sealed { sealed_task(task) } else { task };
        let (bytes, mut parties, mut wire, mut known) = (task.write(), Vec::new(), Vec::new(), Vec::new());
        for place in 0..t + to.n() {
            let machine = if place < t { place } else { first + place - t };
            let (node, seeds) =
                (&w.nodes[machine], [0, 1].map(|k| w.seeds.get("move", machine, 2 * draw + k)));
            let kem = node.kem[..].try_into().unwrap();
            let source = Source::new(&seeds[0], node.hedge[..].try_into().unwrap(), 0);
            let off = |(party, message)| (Reshare::unsealed(party), message);
            let (party, message) = match (place < t, w.sealed) {
                (true, true) => Reshare::give(node.share.as_ref().unwrap(), to, kem, &bytes, &source),
                (true, false) => {
                    reshare::Reshare::give(node.share.as_ref().unwrap(), to, kem, &bytes, &seeds).map(off)
                }
                (false, true) => Reshare::take(on, to, kem, &bytes, &source),
                (false, false) => reshare::Reshare::take(on, to, kem, &bytes, &seeds).map(off),
            }
            .unwrap();
            parties.push(Some(party));
            wire.push(Some(message));
            if place >= t + to.n() - cheaters {
                let (old, drawn) = (&on.committee, source.draw(task.group.kind, true, &kem_key(kem)));
                let (mut ch, greeting, first) = match w.sealed {
                    true => Greeting::sealed(&task, old, to, true, kem, empty(), &drawn),
                    false => Greeting::start(&task, old, to, true, kem, empty(), [&seeds[0], &seeds[1]]),
                }
                .unwrap();
                ch.send(first);
                known.push(Cheater { ch, greeting: Some(greeting), dealt: none(), taken: false });
            }
        }
        let (follower, chain) = (reshare::Reshare::follow(&task, on, to), Chain::new(w.sealed));
        let (rounds, stored, record) = (Vec::new(), Vec::new(), Vec::new());
        Self { task, rounds, cheaters: known, stored, confirmed: 0, parties, wire, record, follower, chain }
    }

    /// Makes this a run on copies: only the new parties run again.
    pub fn beside(mut self, first: &Move) -> Self {
        self.task.group.olds().into_iter().for_each(|i| self.parties[i] = None);
        Self { record: first.rounds.clone(), ..self }
    }

    /// Whether a message of each place waits.
    pub fn all_sent(&self) -> bool {
        self.wire.iter().all(Option::is_some)
    }

    /// The number of the round whose messages wait.
    fn round(&self) -> usize {
        self.rounds.len() + 1
    }

    /// The parties' transcript hash.
    fn view(&self) -> [u8; 64] {
        if self.chain.is_on() { self.chain.view } else { self.follower.channel().view }
    }

    /// The messages that wait, if they open.
    pub fn open(&mut self) -> Option<Opened> {
        let (view, round, olds) = (self.view(), self.round(), self.task.group.olds());
        if let Some(old) = self.record.get(round - 1) {
            olds.into_iter().for_each(|i| self.wire[i] = old.wire[i].clone());
        }
        for c in &mut self.cheaters {
            (c.ch.view, c.ch.round) = (view, round);
            if c.taken {
                self.wire[c.ch.me] = Some(Layer::new(self.chain.is_on()).send(&c.ch, false, Vec::new()));
            }
        }
        if self.chain.encrypts() {
            return self.chain.open_keying(&self.task.group, &self.wire).ok();
        }
        let mut opened = Opened::default();
        opened.messages = self.wire.clone();
        Some(opened)
    }

    /// Writes the entry of cheater c in a list, under its own tags.
    pub fn put(&mut self, opened: &mut Opened, c: usize, mut entry: Vec<u8>) {
        let (field, cheater) = (&self.follower.channel().fields()[0], &mut self.cheaters[c]);
        let (me, bare) = (cheater.ch.me, entry.clone());
        field.to[me].iter().for_each(|&j| entry.extend(cheater.ch.tag(&field.name, me, j, &bare)));
        (opened.messages[me], self.parties[me], cheater.taken) = (Some(entry), None, true);
    }

    /// Keeps the messages, and sends no reply.
    pub fn withhold(&mut self, opened: Opened) {
        let (fields, wire) = (self.follower.channel().fields().to_vec(), self.wire.clone());
        self.rounds.push(Round { fields, wire, inner: opened.messages, reply: Reply::default() });
    }

    /// Sends the reply after a change.
    pub fn answer(&mut self, opened: Opened, lie: impl FnOnce(&mut Reply)) -> Option<()> {
        let (fields, round) = (self.follower.channel().fields().to_vec(), self.round());
        let mut reply = Keying::relay(self.follower.channel(), &opened.messages).ok()?;
        lie(&mut reply);
        for c in &mut self.cheaters {
            if round == 1 {
                let landed = c.ch.open(&self.task, &reply.to(c.ch.me)).unwrap();
                c.greeting.take().unwrap().finish(&mut c.ch, &self.task, &landed).unwrap();
            } else if round == 2 {
                let landed = Landed::cut(fields.clone(), &c.ch.group, c.ch.me, &reply.to(c.ch.me)).unwrap();
                let deal = Deal { kept: true, counts: [HELD[0] + 8 * D, HELD[1] + 8 * DQ] };
                c.dealt = deal.take(&c.ch, &none(), &landed, 0);
            }
        }
        // The follower only tells the fields of the next round. Its tests bind nobody.
        let _ = self.follower.round(&reply.shared());
        let outer = self.chain.wrap(&self.follower.channel().session, &opened, reply.clone());
        let wire = std::mem::replace(&mut self.wire, vec![None; self.parties.len()]);
        self.rounds.push(Round { fields, wire, inner: opened.messages, reply });
        for (i, place) in self.parties.iter_mut().enumerate() {
            let Some(mut party) = place.take() else { continue };
            if round == 9 {
                self.confirmed += usize::from(party.confirm(&outer.to(i)).is_ok());
                continue;
            }
            match party.round(&outer.to(i)) {
                Ok(Step::Send(message)) => (self.wire[i], *place) = (Some(message), Some(party)),
                Ok(Step::Done(None, message)) => self.wire[i] = Some(message),
                Ok(Step::Done(Some(share), message)) => {
                    (self.wire[i], *place) = (Some(message), Some(party));
                    self.stored.push(share);
                }
                Err(_) => {}
            }
        }
        Some(())
    }

    /// Rounds with true replies, but for a change in the reply of round 4, until the messages of this round wait.
    pub fn until(&mut self, round: usize, sums: impl Fn(&mut Reply)) -> Option<Opened> {
        while self.round() < round {
            let (opened, fourth) = (self.open()?, self.round() == 4);
            self.answer(opened, |reply| {
                if fourth {
                    sums(reply)
                }
            })?;
        }
        self.open()
    }

    /// The session identifier.
    pub fn session(&self) -> [u8; 64] {
        self.follower.channel().session
    }

    /// Element e of the entry of new party i in the list of a round.
    pub fn listed<F: Scalar, const N: usize>(&self, round: usize, i: u8, e: usize) -> Ext<F, N> {
        element(self.rounds[round - 1].inner[self.task.group.old.len() + i as usize - 1].as_ref().unwrap(), e)
    }

    /// The same element at 0, through the entries of these new parties.
    pub fn opened<F: Scalar, const N: usize>(&self, round: usize, by: &[u8], e: usize) -> Ext<F, N> {
        through(&Vec::from_iter(by.iter().map(|&i| (i, self.listed(round, i, e)))), 0)
    }

    /// The sums of round 4 as the reply told them: the stored values less their masks, and the two sums of the triples.
    pub fn sums<F: Scalar, const N: usize>(&self) -> (Vec<F>, [Ext<F, N>; 2]) {
        let [values, triples] = [0, 1].map(|n| read_values(&self.rounds[3].reply.common[place::<F>(n)]));
        (values, [Ext::at(&triples, 0), Ext::at(&triples, 1)])
    }
}

/// The bytes of one element in each field.
const WIDE: [usize; 2] = [44 * D / 8, 23 * DQ / 8];

/// Element e of an entry, whose elements alternate between the fields.
pub fn element<F: Scalar, const N: usize>(entry: &[u8], e: usize) -> Ext<F, N> {
    let at = (WIDE[0] + WIDE[1]) * e + WIDE[0] * side::<F>();
    Ext::at(&read_values(&entry[at..at + WIDE[side::<F>()]]), 0)
}

/// An entry of these elements.
pub fn entry(elements: &[(Ext<Fp, D>, Ext<Fq, DQ>)]) -> Vec<u8> {
    elements.iter().flat_map(|(p, q)| [write_values(&p.0), write_values(&q.0)].concat()).collect()
}

/// The value at x of the polynomial of least degree through these points.
pub fn through<F: Scalar, const N: usize>(points: &[(u8, Ext<F, N>)], x: i64) -> Ext<F, N> {
    let weights = lagrange(&Vec::from_iter(points.iter().map(|p| F::small(p.0.into()))), F::small(x));
    points.iter().zip(weights).fold(Ext::ZERO, |sum, (p, w)| sum + p.1.scale(w))
}

/// The bytes of field n of round 4 in one field of values, in the common part of the reply.
fn place<F: Scalar>(n: usize) -> std::ops::Range<usize> {
    let forms =
        [Vector::values(HELD[0]), Vector::values_q(HELD[1]), Vector::values(2 * D), Vector::values_q(2 * DQ)];
    let v = 2 * n + side::<F>();
    let start = forms[..v].iter().map(|form| form.len()).sum();
    start..start + forms[v].len()
}

/// Adds to the sums of field n in the reply of round 4.
pub fn add<F: Scalar>(reply: &mut Reply, n: usize, by: &[(usize, F)]) {
    let mut x = read_values::<F>(&reply.common[place::<F>(n)]);
    by.iter().for_each(|&(k, e)| x[k] = x[k] + e);
    reply.common[place::<F>(n)].copy_from_slice(&write_values(&x));
}
