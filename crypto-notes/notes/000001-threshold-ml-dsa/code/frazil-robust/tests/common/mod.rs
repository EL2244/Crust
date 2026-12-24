//! All holders and an honest coordinator on the meter, with cheaters and silent parties.
#![allow(dead_code)]
#[cfg(feature = "lab")]
pub mod play;

use frazil_robust::coordinator::{Answer, Choice, Letters, Schedule, Turn};
use frazil_robust::keygen::{Host, Keygen};
use frazil_robust::{Approval, Coordinator, Holders, Party, Profile, Share, key_for_claims, letter};
use harness::meter::{Meter, Phase, To, all, present};
use harness::seed::Seeds;
use seed_engine::Set;
use seed_engine::firm::claims::KEY_BYTES;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::setup;

/// What cheaters do to an answer. It sees the holder with its state, and the letter.
pub type Lie = Box<dyn FnMut(usize, &mut Party, &[u8], &mut Option<Vec<u8>>)>;

/// The kind of the last part of a letter, and its body.
pub fn last(letter: &[u8]) -> (u8, &[u8]) {
    let (kind, body) = letter::open(letter).unwrap().pop().unwrap();
    (kind, &letter[letter.len() - body.len()..])
}

/// Holder j flips one bit of its count-th answer to a part of this kind. A negative place counts from the end.
pub fn once(j: usize, kind: u8, count: usize, at: isize) -> Lie {
    let mut seen = 0;
    Box::new(move |who, _, body, answer| {
        let kinds: Vec<_> =
            letter::open(body).unwrap().iter().map(|x| x.0).filter(|&k| letter::answered(k)).collect();
        if let (true, Some(k), Some(bytes)) =
            (who == j, kinds.iter().rposition(|&k| k == kind), answer.as_mut())
        {
            let Ok(mut parts) = letter::split(bytes, kinds.len()) else { return };
            if !parts[k].is_empty() {
                seen += 1;
                let len = parts[k].len() as isize;
                parts[k][at.rem_euclid(len) as usize] ^= (seen == count) as u8;
            }
            *bytes = letter::join(&parts);
        }
    })
}

/// Each lie in turn.
pub fn both(mut a: Lie, mut b: Lie) -> Lie {
    Box::new(move |j, p, body, answer| {
        a(j, p, body, answer);
        b(j, p, body, answer);
    })
}

/// Holder j flips a bit of each Release, at an offset from the start of its first body (tags, terms, response). Masks
/// at the end of the Release move the place on by their length.
pub fn in_bodies(j: usize, at: isize) -> Lie {
    Box::new(move |who, party, body, answer| {
        let each = 32 + frazil::view::body_bytes(&party.group().profile);
        if let Some(x) =
            answer.as_mut().filter(|x| who == j && last(body).0 == letter::NEXT && x.len() > 1000)
        {
            let first = x.len() % each;
            x[(first as isize + at) as usize] ^= 1;
        }
    })
}

/// Holder j reads another key for its pair with holder 0, from its first answer on.
#[cfg(feature = "lab")]
pub fn other_key(j: usize) -> Lie {
    let mut done = false;
    Box::new(move |who, party, _, _| {
        let h = party.inside().0;
        h.layer[0][0] ^= (who == j && !done) as u8;
        h.without.0 |= frazil_robust::rule::FROM_SEEDS * (who == j) as u64;
        done |= who == j;
    })
}

#[cfg(feature = "lab")]
type Bend = fn(&mut frazil_robust::ahead::Nonce);

pub struct World {
    pub p: Profile,
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    pub seeds: Seeds,
    /// Holders that take no letter.
    pub silent: Set,
    pub lie: Option<Lie>,
    pub stored: usize,
    /// The most bytes that a holder has held in items after a batch.
    pub pooled: usize,
    /// The batches so far, the attempts of the next one, and whether it runs on short circuits.
    pub batches: u64,
    pub size: usize,
    pub short: bool,
    /// The fewest coins of a dealt batch.
    pub coins: usize,
    /// Signing stops when it wants a batch after this many.
    pub last: u64,
    /// The key in the clear, and copies of the keys if batches are dealt.
    pub secret: Vec<i32>,
    pub ideal: Option<Vec<Keys>>,
    #[cfg(feature = "lab")]
    pub clear: Vec<frazil_robust::ideal::Clear>,
    /// A cheater, and what it does to its dealt nonces.
    #[cfg(feature = "lab")]
    pub bend: Option<(usize, Bend)>,
    /// Whether the list beside (Z1) is approved.
    pub again: bool,
    /// A meter for the rounds of disputes.
    pub apart: Option<Meter>,
}

/// The holders, and the terms of a set-up among them.
pub fn terms(f: usize, long: Long, seeds: Seeds) -> (Holders, Terms) {
    let all = Holders::new(&setup::holders(&kems(f, seeds)).unwrap(), &claims(f, seeds)).unwrap();
    let terms = Terms { n: 3 * f + 1, f, holders: all.digest(), long, slots: f + 1 };
    (all, terms)
}

pub fn claims(f: usize, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..3 * f + 1).map(|j| key_for_claims(&seeds.get("claims", j, 0)).unwrap()).collect()
}

pub fn kems(f: usize, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..3 * f + 1).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect()
}

/// A set-up with no dealer. It begins the phase of key generation.
pub fn real_set_up(m: &mut Meter, f: usize, long: Long, seeds: Seeds) -> Vec<Keys> {
    let ((holders, t), kems, ids) =
        (terms(f, long, seeds), kems(f, seeds), (0..3 * f + 1).collect::<Vec<_>>());
    let first = |j: usize, (), _: &[u8]| {
        let own = (&seeds.get("kem", j, 0), &seeds.get("claims", j, 0));
        holders.set_up((&t, j), &kems, own, &seeds.get("set-up", j, 0))
    };
    m.begin(Phase::Keygen);
    let mut moves = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).unwrap().into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(&t, round, &sent)).unwrap();
        if round == setup::ROUNDS {
            return all(m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b))).unwrap();
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

/// Honest runs of key generation until a key passes its test, in the phase that the caller has begun.
pub fn generate(m: &mut Meter, keys: &[Keys], seeds: Seeds) -> Vec<Share> {
    let (t, ids) = (keys[0].terms, (0..keys.len()).collect::<Vec<_>>());
    let holders = terms(t.f, t.long, seeds).0;
    let one = |run: u64| {
        let p = Profile::robust(t.f)?;
        let mut host = m.coordinator(|| Host::new(&p, &t, &keys[0].name)).ok()?;
        let first = |j: usize, (), _: &[u8]| {
            holders.generate(&keys[j], &seeds.get("claims", j, 0), &seeds.get("keygen", j, run))
        };
        let mut moves = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
        loop {
            let (states, sent): (Vec<Keygen>, Vec<_>) = all(moves).ok()?.into_iter().unzip();
            let replies = m.coordinator(|| host.round(&sent)).ok()?;
            if states[0].waits_for_verdict() {
                let end = |j: usize, s: Keygen, b: &[u8]| s.finish(&keys[j], b, &seeds.get("own", j, run));
                return all(m.deliver_by_value(&ids, states, To::Each(&replies), end)).ok();
            }
            let step = |j: usize, mut s: Keygen, b: &[u8]| s.step(&keys[j], b).map(|out| (s, out));
            moves = m.round_by_value(&ids, states, To::Each(&replies), step);
        }
    };
    (0..8).find_map(one).unwrap()
}

/// A dealt set-up.
pub fn set_up(f: usize, long: Long, seeds: Seeds) -> Vec<Keys> {
    seed_engine::keys::deal(&terms(f, long, seeds).1, &[5; 64], &seeds.get("set-up", 0, 0)).unwrap()
}

impl World {
    /// A dealt key, and dealt batches if ideal is set.
    #[cfg(feature = "lab")]
    pub fn dealt(f: usize, seeds: Seeds, ideal: bool) -> World {
        let (p, keys) = (Profile::robust(f).unwrap(), set_up(f, Long::Aes, seeds));
        let (shares, secret) = frazil::lab::deal(&p, &keys, &seeds.get("key", 0, 0));
        let ideal = ideal.then(|| set_up(f, Long::Aes, seeds));
        World { secret, ideal, ..World::of(shares, keys, seeds) }
    }

    /// Set-up and key generation with no dealer.
    pub fn made(m: &mut Meter, f: usize, long: Long, seeds: Seeds) -> World {
        let keys = real_set_up(m, f, long, seeds);
        let shares = generate(m, &keys, seeds);
        World::on(m, shares, keys, seeds, seeds)
    }

    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        World::with(shares, keys, seeds, seeds)
    }

    /// The same, with the coins of all parties from other seeds than their keys for claims.
    pub fn with(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds, coins: Seeds) -> World {
        World::on(&mut Meter::new(keys.len()), shares, keys, seeds, coins)
    }

    /// The same, with the making of each role on a meter, in the phase that the caller has begun.
    pub fn on(m: &mut Meter, shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds, coins: Seeds) -> World {
        let (p, t) = (shares[0].group().profile, keys[0].terms);
        let (claims, schedule) =
            (terms(p.f, t.long, seeds).0, Schedule { width: 3, ahead: 3, length: 9, least: 9 });
        let fresh = coins.get("coordinator", 0, 0);
        let coordinator =
            m.coordinator(|| Coordinator::new((shares[0].group(), &t), &claims, schedule, &fresh)).unwrap();
        let stored = shares[0].stored_bytes() + keys[0].stored_bytes() + 32 + KEY_BYTES * p.n + 64;
        let one = |j, x: &mut Option<(Share, Keys)>| {
            let (s, k) = x.take().unwrap();
            Party::new(s, k, (&seeds.get("claims", j, 0), &claims), &coins.get("coins", j, 0)).unwrap()
        };
        let mut own: Vec<_> = shares.into_iter().zip(keys).map(Some).collect();
        let parties = m.local(&(0..p.n).collect::<Vec<_>>(), &mut own, one);
        World {
            p,
            parties,
            coordinator,
            seeds,
            silent: 0,
            lie: None,
            stored,
            pooled: 0,
            batches: 0,
            size: 36,
            short: false,
            coins: 0,
            last: u64::MAX,
            secret: Vec::new(),
            ideal: None,
            #[cfg(feature = "lab")]
            clear: Vec::new(),
            #[cfg(feature = "lab")]
            bend: None,
            again: true,
            apart: None,
        }
    }

    /// Smaller batches and lists of three.
    pub fn small(mut self, size: usize) -> World {
        self.size = size;
        self.coordinator.reschedule(Schedule { width: 3, ahead: 0, length: 3, least: 1 }).unwrap();
        self
    }

    /// Changes the choice of the coordinator.
    pub fn choose(&mut self, change: impl FnOnce(&mut Choice)) {
        let mut choice = self.coordinator.choice();
        change(&mut choice);
        self.coordinator.choose(choice).unwrap();
    }

    fn deliver(&mut self, m: &mut Meter, Letters { number, to }: Letters) {
        let (ids, bodies): (Vec<_>, Vec<_>) = to.into_iter().filter(|l| self.silent >> l.0 & 1 == 0).unzip();
        m.deliver(&ids, &mut self.parties, To::Each(&bodies), |_, p, b| p.answer(number, &mut None, b));
    }

    /// Goes on until the coordinator sends nothing more that needs an answer. A delivery ends in Empty.
    pub fn drive(&mut self, m: &mut Meter, mut turn: Turn, task: (&[u8], &[u8])) -> Turn {
        loop {
            let Letters { number, to: letters } = match turn {
                Turn::Send(letters) => letters,
                Turn::Deliver(letters) => {
                    self.deliver(m, letters);
                    return Turn::Empty;
                }
                end => return end,
            };
            let (ids, bodies): (Vec<_>, Vec<_>) =
                letters.iter().filter(|l| self.silent >> l.0 & 1 == 0).cloned().unzip();
            let again = self.again;
            let step = |j: usize, p: &mut Party, b: &[u8]| {
                let yes = Approval::new(p.group(), task.0, task.1);
                p.answer(number, &mut yes.filter(|_| again || b[0] & 127 != letter::LANES), b).inspect_err(
                    |e| {
                        if std::env::var("TRACE").is_ok() {
                            eprintln!("holder {j} refuses kind {}: {e:?}", last(b).0);
                        }
                    },
                )
            };
            let m = match &mut self.apart {
                Some(apart) if last(&letters[0].1).0 >= letter::PLACES => {
                    if apart.of(Phase::Online).begun == 0 {
                        apart.begin(Phase::Online);
                    }
                    apart
                }
                _ => &mut *m,
            };
            let mut got = present(m.round(&ids, &mut self.parties, To::Each(&bodies), step));
            if let Some(lie) = &mut self.lie {
                (0..ids.len()).for_each(|i| lie(ids[i], &mut self.parties[ids[i]], &bodies[i], &mut got[i]));
            }
            let one = |(from, x): (usize, Option<_>)| Some(Answer { from, number, bytes: x? });
            let answers: Vec<_> = ids.into_iter().zip(got).filter_map(one).collect();
            turn = m.coordinator(|| self.coordinator.round(&answers)).unwrap();
        }
    }

    #[cfg(feature = "lab")]
    fn deal(&mut self) -> Option<Turn> {
        use frazil_robust::{ideal, items::Source};
        let (keys, group) = (self.ideal.as_ref()?, self.parties[0].group().clone());
        let (mut order, preparers) = self.coordinator.order(self.size, self.short).unwrap();
        order.coins = order.coins.max(self.coins);
        let (kid, setup, body, salts) =
            (group.kid, group.setup, order.encode(), self.seeds.get("deal", 0, self.batches));
        let birth = seed_engine::firm::tally::Birth { kid, setup, preparers, body, held: [0; 64], salts };
        let audited: Vec<_> = (0..self.coordinator.choice().audited).collect();
        let (dealt, clear) =
            ideal::deal(keys, &self.p, &self.secret, &Source::new(&group, birth).unwrap(), &audited);
        let (told, bend) = (dealt[0].told.clone(), self.bend);
        let these =
            dealt.into_iter().zip(&mut self.parties).enumerate().filter(|x| preparers >> x.0 & 1 == 1);
        let answers: Vec<_> = these
            .map(|(j, (d, p))| p.dealt(d, &mut |n| bend.iter().filter(|b| b.0 == j).for_each(|b| b.1(n))))
            .collect();
        self.clear.push(clear);
        Some(self.coordinator.dealt(&told, &answers))
    }

    #[cfg(not(feature = "lab"))]
    fn deal(&mut self) -> Option<Turn> {
        None
    }

    /// One batch, which may be lost.
    pub fn batch(&mut self, m: &mut Meter) {
        m.begin(Phase::Offline);
        self.batches += 1;
        let turn = self
            .deal()
            .unwrap_or_else(|| m.coordinator(|| self.coordinator.prepare(self.size, self.short)).unwrap());
        self.drive(m, turn, (b"", b""));
        self.pooled = (0..self.p.n).map(|j| self.packed(j)).fold(self.pooled, usize::max);
    }

    /// Bytes that the points and terms of the items of holder j take when packed. They are never written out.
    pub fn packed(&self, j: usize) -> usize {
        let [attempts, kits, coins, ..] = self.parties[j].held();
        let attempt = 23 * 1280 + (49 + 17) * 256 + 14 * 1536 + 512;
        let kit = 49 + 22 + (self.p.small().m + 1) * self.p.cells();
        (attempts * attempt + kits * kit + coins).div_ceil(8)
    }

    /// Signs under the stock verifiers, with batches when the stock has run out. None after the last batch.
    pub fn sign(&mut self, m: &mut Meter, ctx: &[u8], message: &[u8]) -> Option<Vec<u8>> {
        let before = self.coordinator.counts().tested;
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(ctx, message)).unwrap();
        let end = loop {
            match self.drive(m, turn, (ctx, message)) {
                Turn::Signed(sig, letters) => {
                    self.deliver(m, letters);
                    break Some(sig);
                }
                _ if self.batches >= self.last => break None,
                _ => self.batch(m),
            }
            m.begin(Phase::Online);
            turn = m.coordinator(|| self.coordinator.resume()).unwrap();
        };
        m.attempts(self.coordinator.counts().tested - before, end.is_some() as u64);
        end.inspect(|sig| m.signed_stock(self.parties[0].group().pk(), ctx, message, sig))
    }

    /// Spends all items, at all parties and at the coordinator.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
    }

    /// Delivers all that is owed.
    pub fn rest(&mut self, m: &mut Meter) {
        let letters = self.coordinator.rest();
        self.deliver(m, letters);
    }
}
