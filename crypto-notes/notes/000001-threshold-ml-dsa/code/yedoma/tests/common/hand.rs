//! A coordinator that picks its requests and may lie.
use super::standard::{End, Pass, pass};
use super::{Fail, World};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::Set;
use seed_engine::keys::Long;
use seed_engine::program::{Place, Plan, Public, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::wire;
use yedoma::ideal::{Twist, sort_low, sort_nonce};
use yedoma::items::{Name, Named, New, Order};
use yedoma::party::{REPLY, digests};
use yedoma::profile::{Kind, Profile};
use yedoma::rule::Limits;
use yedoma::sign::{Flow, Request, Script, Shown, Stage};
use yedoma::{Abort, Approval};

/// A request, and who takes part.
#[derive(Clone)]
pub struct Ask {
    pub online: Set,
    pub approvers: Set,
    pub message: Vec<u8>,
    pub attempts: Vec<Name>,
    pub gates: Vec<Name>,
    /// The name of a run whose approval serves.
    pub approved: Option<[u8; 64]>,
    /// The parties whose callers approve.
    pub approve: Set,
    /// The online parties that get no message. Zeros stand for theirs.
    pub absent: Set,
    /// Those that get none after this many rounds.
    pub late: (usize, Set),
    /// The coordinator stops after this many rounds.
    pub rounds: usize,
}

/// The replies of a round, by the rank of the target.
pub struct Replies<'a> {
    plan: &'a Plan,
    ids: &'a [usize],
    pub bytes: &'a mut [Vec<u8>],
    told: &'a mut Vec<(Public, Vec<u32>, Vec<u64>)>,
}

impl Replies<'_> {
    fn put(&mut self, place: Place, values: &[u32], bits: usize) {
        let mut b = Vec::new();
        wire::put_values(&mut b, values, bits);
        for (rank, &v) in self.ids.iter().enumerate() {
            self.bytes[rank][self.plan.reply_at(place, v)].copy_from_slice(&b);
        }
    }

    fn take(&self, place: Place, count: usize, bits: usize) -> Vec<u32> {
        wire::take_values(&self.bytes[0][self.plan.reply_at(place, self.ids[0])], count, bits).unwrap()
    }

    /// Tells other values of this many bits at an open place.
    pub fn tell(&mut self, p: Public, values: Vec<u32>, bits: usize) {
        self.put(self.plan.place_of_public(p), &values, bits);
        let mut words = vec![0; values.len().div_ceil(64)];
        values.iter().enumerate().for_each(|(i, &x)| words[i / 64] |= (x as u64 & 1) << (i % 64));
        self.told.push((p, values, words));
    }

    /// The reply to a place of Fetch, if it lies in this round.
    pub fn fetched(&self, w: Wire, round: usize) -> Option<Vec<u32>> {
        let place = self.plan.place_of(w);
        (self.plan.round(place) == round).then(|| self.take(place, self.plan.count(w), 10))
    }

    /// Tells other values there.
    pub fn tell_fetched(&mut self, w: Wire, values: &[u32]) {
        self.put(self.plan.place_of(w), values, 10);
    }
}

struct Told<'a>(&'a Relay, &'a [(Public, Vec<u32>, Vec<u64>)]);

impl Shown for Told<'_> {
    fn bits(&self, p: Public) -> &[u64] {
        self.1.iter().find(|x| x.0 == p).map_or(self.0.public_bits(p), |x| &x.2)
    }

    fn residues(&self, p: Public) -> &[u32] {
        self.1.iter().find(|x| x.0 == p).map_or(self.0.public_residues(p), |x| &x.1)
    }
}

/// A move on the replies to the round after script.done(). The relay holds the true sums.
pub type Lie<'a> = &'a mut dyn FnMut(&Script, &Relay, &mut Replies);

/// The end of a run.
pub struct Seen {
    pub name: [u8; 64],
    /// The first refusal.
    pub refused: Option<(usize, Abort)>,
    /// The true sums of each Low, Band and Release.
    pub opened: Vec<(Stage, Vec<u32>)>,
    /// The messages of the last round.
    pub sent: Vec<Vec<u8>>,
    pub script: Option<Script>,
    pub relay: Option<Relay>,
}

impl Seen {
    pub fn first(&self, stage: Stage) -> Option<&[u32]> {
        self.opened.iter().find(|x| x.0 == stage).map(|x| &x.1[..])
    }

    /// The true sums of Shift on a part in slot 0, if it was sent.
    pub fn shift(&self, a: usize, part: usize) -> Option<Vec<u32>> {
        let values =
            self.relay.as_ref()?.public_residues(*self.script.as_ref()?.tries[a].parts[part].shift.first()?);
        (!values.is_empty()).then(|| values.to_vec())
    }

    /// The sums of piece i of the first Top.
    pub fn top(&self, i: usize) -> Vec<u64> {
        let both = self.script.as_ref().zip(self.relay.as_ref());
        both.map_or(Vec::new(), |(s, r)| r.public_bits(s.tries[0].top[i]).to_vec())
    }
}

impl Ask {
    /// The bytes of the start.
    pub fn encode(&self, w: &World) -> Vec<u8> {
        let (mu, message) = digests(w.parties[0].group(), b"", &self.message).unwrap();
        let (online, approvers, approved) = (self.online, self.approvers, self.approved);
        let (attempts, gates) = (self.attempts.clone(), self.gates.clone());
        Request { online, approvers, mu, message, approved, attempts, gates }.start()
    }
}

impl World {
    /// A dealt world with one batch of the trusted party, under these limits.
    pub fn ready(p: &Profile, run: u64, limits: Limits) -> World {
        let mut w = World::dealt(p, Long::Aes, Seeds::Run(run));
        w.ideal = Some(Twist::default());
        w.parties.iter_mut().for_each(|x| x.set_limits(limits));
        w.coordinator.set_limits(limits);
        w.batch(&mut Meter::new(p.n), 40).unwrap();
        w
    }

    /// Attempt number a and gate number g of the coordinator's lists, for the coordinator's sets.
    pub fn ask(&self, a: usize, g: usize) -> Ask {
        let (c, (ready, gates)) = (&self.coordinator, self.coordinator.ready());
        let (online, approvers, attempts, gates) = (c.sets().0, c.sets().1, vec![ready[a]], vec![gates[g]]);
        let (message, approved, approve) = (Vec::new(), None, Set::MAX);
        Ask {
            online,
            approvers,
            message,
            attempts,
            gates,
            approved,
            approve,
            absent: 0,
            late: (0, 0),
            rounds: usize::MAX,
        }
    }

    /// The standard's pass on an attempt.
    pub fn pass(&self, attempt: &Name, message: &[u8], omega: u32) -> Pass {
        let mu = digests(self.parties[0].group(), b"", message).unwrap().0;
        pass(&self.secret(), &mu, self.clear.nonce(attempt), omega)
    }

    /// Whether no part of an attempt overflows.
    pub fn whole(&self, attempt: &Name) -> bool {
        let (y, mut w) = (self.clear.nonce(attempt), [[0; 256]; 6]);
        self.parties[0].group().a.times(y.as_chunks().0, &mut w);
        let parts = [
            sort_low(w.as_flattened()).1,
            sort_nonce(Kind::Kept, &y[..768]),
            sort_nonce(Kind::Fresh, &y[768..]),
        ];
        parts.iter().all(|x| !x.overflows)
    }

    /// A message from number from on for which the passes on all these attempts end as asked.
    pub fn message(
        &self,
        attempts: &[Name],
        from: u32,
        omega: u32,
        good: impl Fn(&End) -> bool,
    ) -> Option<Vec<u8>> {
        let fits = |m: &Vec<u8>| attempts.iter().all(|a| good(&self.pass(a, m, omega).end));
        let whole = attempts.iter().all(|a| self.whole(a));
        (from..from + 60).map(|i| i.to_le_bytes().to_vec()).find(|m| whole && fits(m))
    }

    /// The first attempt from number a on with such a message, with gate number g.
    pub fn pick(&self, a: usize, g: usize, omega: u32, good: impl Fn(&End) -> bool + Copy) -> (usize, Ask) {
        let one = |a| {
            let ask = self.ask(a, g);
            Some((a, Ask { message: self.message(&ask.attempts, 0, omega, good)?, ..ask }))
        };
        (a..40).find_map(one).expect("an attempt that ends so")
    }

    /// A batch on an order of the caller's, by the trusted party. It gives its last digest.
    pub fn order(&mut self, order: &Order) -> Result<[u8; 64], Fail> {
        let salts =
            self.salts(&mut Meter::new(self.terms.n))?.into_iter().map(|s| s.try_into().unwrap()).collect();
        let (kid, preparers) = (self.parties[0].group().kid, self.preparers.iter().map(|j| 1 << j).sum());
        let (setup, body) = (self.setup, order.encode());
        let request = seed_engine::name::Request { kid, setup, preparers, outsiders: 0, body, salts };
        Ok(self.run_ideal(&request.encode(), order, &Twist::default())?.digest)
    }

    /// An order of one attempt on this K and a new F.
    pub fn again(kept: Name, new: New) -> Order {
        let attempts = vec![[Named::Carried(kept), Named::New(0)]];
        Order { online: 0, kept: vec![], fresh: vec![new], attempts, gates: 0 }
    }

    /// A run under these limits.
    pub fn run(&mut self, ask: &Ask, limits: Limits, lie: Lie) -> Seen {
        let (group, ids) = (self.parties[0].group().clone(), members(ask.online));
        let (mu, message) = digests(&group, b"", &ask.message).unwrap();
        let (online, approvers, approved) = (ask.online, ask.approvers, ask.approved);
        let (attempts, gates) = (ask.attempts.clone(), ask.gates.clone());
        let request = Request { online, approvers, mu, message, approved, attempts, gates };
        let name = request.name(&group.kid, &self.setup);
        let mut seen =
            Seen { name, refused: None, opened: Vec::new(), sent: Vec::new(), script: None, relay: None };
        let facts = ask.attempts.iter().map(|a| ids.iter().find_map(|&j| self.parties[j].facts_of(a)));
        let Some(facts) = facts.collect::<Option<Vec<_>>>() else {
            return Seen { refused: Some((ids[0], Abort::Used)), ..seen };
        };
        let (mut script, mut plan) = Script::new(&group, &self.terms, &request, &facts, limits).unwrap();
        let (mut relay, mut told) = (Relay::open(plan.clone(), &name), Vec::new());
        let approval = Approval::new(&group, b"", &ask.message).unwrap();
        let (mut to, mut asks) =
            (vec![ask.encode(self); ids.len()], group.profile.approval && approved.is_none());
        while script.done() < ask.rounds && seen.refused.is_none() {
            let mut sent = Vec::new();
            for (rank, &j) in ids.iter().enumerate() {
                let macs = (approvers >> j & 1) as usize * 32 * (ids.len() - 1);
                let mut out = vec![0; if asks { macs } else { plan.sent(script.done() + 1, j) }];
                let late = if script.done() >= ask.late.0 { ask.late.1 } else { 0 };
                if (ask.absent | late) >> j & 1 == 0 {
                    match self.parties[j].sign((ask.approve >> j & 1 == 1).then_some(&approval), &to[rank]) {
                        Ok(message) => out = message,
                        Err(why) => seen.refused = seen.refused.or(Some((j, why))),
                    }
                }
                sent.push(out);
            }
            if asks {
                let mac =
                    |j: usize, v: usize| sent[j].chunks(32).nth(v - (j < v) as usize).filter(|_| j != v);
                let sum = |v| {
                    (0..ids.len())
                        .filter_map(|j| mac(j, v))
                        .fold([0; 32], |s, m| core::array::from_fn(|b| s[b] ^ m[b]))
                };
                (to, asks) = ((0..ids.len()).map(|v| sum(v).to_vec()).collect(), false);
            } else {
                seen.sent.clone_from(&sent);
                // A seal that lacks a tag opens to noise, which may be no list of residues.
                let Ok(sums) = relay.round(&sent) else { break };
                to = sums;
                if matches!(script.stage, Stage::Low | Stage::Band | Stage::Release) && seen.refused.is_none()
                {
                    seen.opened.push((script.stage, script.opened(&relay)));
                }
                lie(
                    &script,
                    &relay,
                    &mut Replies { plan: &plan, ids: &ids, bytes: &mut to, told: &mut told },
                );
                match script.next(&group, &Told(&relay, &told)).unwrap() {
                    Flow::Send(None) => {}
                    Flow::Send(Some(longer)) => {
                        plan = *longer;
                        relay.grow(plan.clone()).unwrap();
                    }
                    _ => break,
                }
            }
            to.iter_mut().for_each(|m| m.insert(0, REPLY));
        }
        Seen { script: Some(script), relay: Some(relay), ..seen }
    }
}
