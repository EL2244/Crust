//! A pool and a block on dealt masks step by step, for tests that change a message or the order of steps.
use crate::common::dealt::{deal_coins, dealt, keys, plan};
use crate::common::keys::deal;
use crate::common::{Source, approval};
use glaze::draw::Draw;
use glaze::latent::Latent;
use glaze::steer;
use glaze_helped::dealt::attempt;
use glaze_helped::dealt::coordinator::{Coordinator, Session};
use glaze_helped::dealt::deal::Deal;
use glaze_helped::dealt::fp::Ext;
use glaze_helped::dealt::gf::Big;
use glaze_helped::dealt::names;
use glaze_helped::dealt::session::Pool;
use glaze_helped::key::dealt::Key;
use glaze_helped::key::{Group, Store};
use glaze_helped::pieces::{Held, Laws};
use glaze_helped::{Abort, Layout, nonce};
use harness::seed::Seeds;
use pingo::engine::Coins;
use pingo::hash::number;
use pingo::params::Q;
use pingo::shape::Shape;
use pingo::{score, shape, stream};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

pub const CTX: &[u8] = b"a context";
pub const MSG: &[u8] = b"a message";
pub type Messages = Vec<Vec<u8>>;
pub type Reply = Result<Vec<u8>, Abort>;

/// Five holders on pair keys, with cells of 11 bits. One receiver reads each deal.
pub fn five() -> &'static [Arc<Key>] {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    KEYS.get_or_init(|| dealt(&plan(5, 11, 1), Seeds::Fixed("five")))
}

/// The stores behind five or seven.
pub fn stores(n: usize) -> Vec<Store> {
    let (plan, seeds) =
        if n == 5 { (plan(5, 11, 1), Seeds::Fixed("five")) } else { (plan(7, 10, 2), Seeds::Fixed("seven")) };
    let one = |s| deal(&plan, &seeds.get("deal", 0, s)).ok().filter(|d| keys(&d.0).is_ok());
    (0..8).find_map(one).expect("a key passes its check").0
}

/// Seven holders on keys of three, with cells of 10 bits. Two receivers read each deal.
pub fn seven() -> &'static [Arc<Key>] {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    KEYS.get_or_init(|| dealt(&plan(7, 10, 2), Seeds::Fixed("seven")))
}

/// Two blocks of two attempts.
pub const SMALL: Layout = Layout { blocks: 2, attempts: 2 };

pub struct Rig {
    pub keys: &'static [Arc<Key>],
    pub group: Arc<Group>,
    pub layout: Layout,
    pub c: Coordinator,
    pub pools: Vec<Pool>,
    pub approvers: u64,
    pub seeds: Seeds,
}

/// What a signer draws for a block, formed again from its seeds, attempt by attempt.
pub struct Private {
    pub shape: Shape,
    pub share: Vec<[i64; 256]>,
    pub fixed: Vec<attempt::Fixed>,
    pub latents: Vec<Latent>,
    pub nonces: Vec<Vec<[i64; 256]>>,
    /// The challenge and the score, unless the attempt has no pick.
    pub scored: Vec<Option<([i64; 256], i64)>>,
}

/// The end of a block.
pub struct End {
    /// Whether the sums toward each keeper are its keys, modulo p and in the binary field.
    pub opened: Vec<(bool, bool)>,
    /// The sums less the keys.
    pub gaps: Vec<(Ext, Big)>,
    pub signature: Option<Vec<u8>>,
}

impl End {
    pub fn all(&self) -> bool {
        self.opened.iter().all(|&x| x == (true, true))
    }
    /// No keeper has both keys open, and nothing is signed.
    pub fn none(&self) -> bool {
        self.opened.iter().all(|&x| x != (true, true)) && self.signature.is_none()
    }
}

impl Rig {
    /// After Name, with the list of fresh bytes. The first f + 1 holders approve.
    pub fn named(keys: &'static [Arc<Key>], layout: Layout, seeds: Seeds) -> (Rig, Vec<u8>) {
        let group = keys[0].group().clone();
        let (mut c, request) = Coordinator::new(group.clone(), layout).unwrap();
        let name = |(i, k): (usize, &Arc<Key>)| {
            Pool::name(k.clone(), &request, layout, &seeds.get("name", i, 0)).unwrap()
        };
        let (pools, fresh): (Vec<_>, Messages) = keys.iter().enumerate().map(name).unzip();
        let (list, approvers) = (c.named(&fresh).unwrap(), (1 << (group.d.row.f + 1)) - 1);
        (Rig { keys, group, layout, c, pools, approvers, seeds }, list)
    }

    pub fn t(&self) -> usize {
        self.keys.len()
    }

    pub fn pid(&self) -> [u8; 64] {
        *self.c.names()[0]
    }

    /// One step at each place.
    pub fn each(&mut self, step: impl Fn(usize, &mut Pool) -> Reply) -> Result<Messages, Abort> {
        self.pools.iter_mut().enumerate().map(|(i, p)| step(i, p)).collect()
    }

    /// The messages of Roots on dealt coins. change sees each pool first.
    pub fn roots(
        keys: &'static [Arc<Key>],
        layout: Layout,
        seeds: Seeds,
        source: Source,
        change: &dyn Fn(usize, &mut Pool),
    ) -> (Rig, Messages) {
        let (mut rig, list) = Rig::named(keys, layout, seeds);
        let coins = deal_coins(&rig.group, layout, source, &seeds.get("coins", 0, 0));
        rig.c.coins_dealt(Coins { masked: coins[0].coins.masked.clone(), digest: [0; 64] });
        let mut sent = Vec::new();
        for (i, passed) in coins.into_iter().enumerate() {
            change(i, &mut rig.pools[i]);
            rig.pools[i].start_dealt(&list).unwrap();
            let (fresh, opening) = (seeds.get("roots", i, 0), seeds.get("opening", i, 0));
            sent.push(rig.pools[i].coins_dealt(passed, &fresh, &opening).unwrap());
        }
        (rig, sent)
    }

    pub fn tosses(&mut self, each: &[Vec<u8>]) -> Result<Messages, Abort> {
        self.each(|i, p| p.toss(&each[i]))
    }

    pub fn link(&mut self, i: usize, list: &[u8]) -> Reply {
        self.pools[i].link(list, &self.seeds.get("link", i, 0))
    }

    pub fn links(&mut self, list: &[u8]) -> Result<Messages, Abort> {
        (0..self.t()).map(|i| self.link(i, list)).collect()
    }

    pub fn readies(&mut self, each: &[Vec<u8>]) -> Result<(), Abort> {
        self.each(|i, p| p.ready(&each[i]).map(|()| Vec::new())).map(|_| ())
    }

    /// With the requests of Toss, on coins that pass each attempt.
    pub fn before_toss(keys: &'static [Arc<Key>]) -> (Rig, Messages) {
        let (mut rig, sent) = Rig::roots(keys, SMALL, Seeds::Fixed("rig"), Source::Middle(0), &|_, _| {});
        let each = rig.c.rooted(&sent).unwrap();
        (rig, each)
    }

    pub fn before_link(keys: &'static [Arc<Key>]) -> (Rig, Vec<u8>) {
        let (mut rig, each) = Rig::before_toss(keys);
        let sent = rig.tosses(&each).unwrap();
        let list = rig.c.tossed(&sent).unwrap();
        (rig, list)
    }

    pub fn before_ready(keys: &'static [Arc<Key>]) -> (Rig, Messages) {
        let (mut rig, list) = Rig::before_link(keys);
        let sent = rig.links(&list).unwrap();
        let each = rig.c.linked(&sent).unwrap();
        (rig, each)
    }

    /// From the messages of Roots to a ready pool.
    pub fn finish(&mut self, roots: &[Vec<u8>]) {
        let each = self.c.rooted(roots).unwrap();
        let sent = self.tosses(&each).unwrap();
        let list = self.c.tossed(&sent).unwrap();
        let sent = self.links(&list).unwrap();
        let each = self.c.linked(&sent).unwrap();
        self.readies(&each).unwrap();
    }

    /// A ready pool in which each attempt passes, with signers that change has seen.
    pub fn changed(keys: &'static [Arc<Key>], seeds: Seeds, change: &dyn Fn(usize, &mut Pool)) -> Rig {
        let (mut rig, sent) = Rig::roots(keys, SMALL, seeds, Source::Middle(0), change);
        rig.finish(&sent);
        rig
    }

    pub fn passing(keys: &'static [Arc<Key>]) -> Rig {
        Rig::changed(keys, Seeds::Fixed("rig"), &|_, _| {})
    }

    pub fn commit(&mut self, i: usize, request: &[u8]) -> Reply {
        self.pools[i].commit(request, &self.seeds.get("commit", i, request.first().map_or(0, |&b| b as u64)))
    }

    pub fn commits(&mut self, b: usize) -> Messages {
        let request = self.c.commit(b);
        (0..self.t()).map(|i| self.commit(i, &request).expect("commit")).collect()
    }

    /// Commits, and gives the requests of Reveal.
    pub fn before_reveal(&mut self, b: usize) -> (Session, Messages) {
        let sent = self.commits(b);
        let block = self.c.committed(b, &sent).unwrap();
        self.c.reveal(block, self.approvers, CTX, MSG).unwrap()
    }

    pub fn approve(&mut self, i: usize, request: &[u8], ctx: &[u8], msg: &[u8]) -> Reply {
        let set: Vec<usize> = (0..self.t()).collect();
        self.pools[i].approve(request, &approval(&self.group, &set, i, ctx, msg))
    }

    /// Reveal in the role that the rig's approvers give.
    pub fn reveal(&mut self, i: usize, request: &[u8]) -> Reply {
        if (self.approvers >> i) & 1 == 1 {
            self.approve(i, request, CTX, MSG)
        } else {
            self.pools[i].help(request)
        }
    }

    pub fn reveals(&mut self, each: &[Vec<u8>]) -> Result<Messages, Abort> {
        (0..self.t()).map(|i| self.reveal(i, &each[i])).collect()
    }

    pub fn before_score(&mut self, b: usize) -> (Session, Vec<u8>) {
        let (mut s, each) = self.before_reveal(b);
        let sent = self.reveals(&each).expect("reveal");
        let request = self.c.revealed(&mut s, &sent).unwrap();
        (s, request)
    }

    pub fn score(&mut self, i: usize, request: &[u8]) -> Reply {
        self.pools[i].score(request, &self.seeds.get("score", i, 0))
    }

    pub fn scores(&mut self, request: &[u8]) -> Result<Messages, Abort> {
        (0..self.t()).map(|i| self.score(i, request)).collect()
    }

    /// The private draws of a step of place i.
    pub fn draws(&self, i: usize, b: usize, step: u8, fresh: &[u8; 32]) -> Draw {
        let own = self.keys[i].groups().pair(i).0;
        Draw::new("pingo/draw", &[own, &self.pid(), &number(b), &number(i), &[step], fresh])
    }

    /// From the request of Reveal to an approver and the request of Score.
    pub fn private(&self, i: usize, b: usize, reveal: &[u8], score: &[u8]) -> Private {
        let (g, all, row) = (&*self.group, stores(self.t()), self.group.plan.row());
        let held = Held { sid: &g.sid, salt: &g.salt, groups: all[i].held().0, seeds: all[i].held().1 };
        let share = Laws::new(row).draw(&g.plan, held, i, &[g.plan.all()]).unwrap().shares[0].0.clone();
        let shape = shape::shape(&row.shaping(), &share, 1024).unwrap();
        let mut four = self.draws(i, b, 4, &self.draws(i, b, 3, &self.seeds.get("roots", i, 0)).key());
        let mut five = self.draws(i, b, 5, &self.seeds.get("commit", i, b as u64));
        let mut seven = self.draws(i, b, 7, &self.seeds.get("score", i, 0));
        five.fill(&mut [0; 48]);
        let (cms, padded) = reveal[10..].split_at(64 * self.t());
        let sds: Vec<[u8; 48]> = score[2..].chunks(48).map(|x| x.try_into().unwrap()).collect();
        let cells = names::open(g, self.layout, &self.pid(), b, cms, padded, &sds).unwrap();
        let table = steer::Table::new(&g.public, g.d.row.dev2, (Q - 1) >> row.cell);
        let mu = mldsa::hash::mu(&g.public.tr, CTX, MSG).unwrap();
        let (mut fixed, mut latents, mut nonces, mut scored) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for k in 0..self.layout.attempts {
            let (mut f, twist) = (attempt::fix(&mut four), attempt::twist(self.c.names()[2], b, k, i));
            four.key();
            let latent = attempt::draw(&mut five, &mut f, &twist);
            let made =
                nonce::build(&mut five, &nonce::Samplers::of(row), &g.public, &shape, &latent.g[..256]);
            let pick =
                steer::steer(&table, &mu, &cells[6 * k..6 * k + 6], self.t()).filter(|_| !twist.void());
            let n = |c: &[i64; 256]| score::rounded(&mut seven, &g.d, &shape.kappa, c, &latent).unwrap();
            scored.push(pick.map(|p| (p.c, { n }(&p.c))));
            nonces.push(made.y.clone());
            fixed.push(f);
            latents.push(latent);
        }
        Private { shape, share, fixed, latents, nonces, scored }
    }

    /// The first passing attempt, with all scores and the request of Prove.
    pub fn before_prove(&mut self, b: usize) -> (Session, Messages, Vec<u8>) {
        let (mut s, request) = self.before_score(b);
        let sent = self.scores(&request).expect("score");
        let request = self.c.scored(&mut s, &sent, 0).unwrap().expect("an attempt passes").1;
        (s, sent, request)
    }

    pub fn prove(&mut self, i: usize, request: &[u8]) -> Reply {
        self.pools[i].prove(request, &self.seeds.get("prove", i, 0))
    }

    pub fn proofs(&mut self, request: &[u8]) -> Result<Messages, Abort> {
        (0..self.t()).map(|i| self.prove(i, request)).collect()
    }

    /// The proofs, and the requests of Answer.
    pub fn before_answer(&mut self, b: usize) -> (Session, Messages, Messages) {
        let (mut s, _, request) = self.before_prove(b);
        let proofs = self.proofs(&request).expect("prove");
        let each = self.c.proved(&mut s, &proofs).unwrap();
        (s, proofs, each)
    }

    pub fn answers(&mut self, each: &[Vec<u8>]) -> Result<Messages, Abort> {
        self.each(|i, p| p.answer(&each[i]))
    }

    /// The true keys of a keeper under a view.
    pub fn keys_of(&self, keeper: usize, view: &[u8; 64]) -> (Ext, Big) {
        let part = |j: usize| {
            let (seed, pair) = self.keys[keeper].groups().pair(j);
            let input = pingo::names::input(view, &[keeper, j]);
            let prime = Ext::draw(&mut stream::one("pingo/dealt-key-prime", seed, pair, &input));
            (prime, Big::draw(&mut stream::one("pingo/dealt-key-binary", seed, pair, &input)))
        };
        let others = (0..self.t()).filter(|&j| j != keeper).map(part);
        others.fold((Ext::ZERO, Big::ZERO), |s, x| (s.0 + x.0, s.1.plus(&x.1)))
    }

    /// What the replies to Answer give. A signature must pass the stock verifiers.
    pub fn end(&self, s: Session, replies: &[Vec<u8>]) -> End {
        let gaps = (0..self.group.d.row.f + 1).map(|m| {
            let prime = |r: &Vec<u8>| Ext::decode(r[62 * m..62 * m + 30].try_into().unwrap()).unwrap();
            let binary = |r: &Vec<u8>| Big::decode(r[62 * m + 30..62 * m + 62].try_into().unwrap()).unwrap();
            let (one, two) = self.keys_of(m, s.view());
            (
                replies.iter().fold(-one, |x, r| x + prime(r)),
                replies.iter().fold(two, |x, r| x.plus(&binary(r))),
            )
        });
        let gaps: Vec<_> = gaps.collect();
        let opened = gaps.iter().map(|g| (g.0 == Ext::ZERO, g.1 == Big::ZERO)).collect();
        let signature = self.c.answered(s, replies).unwrap();
        if let Some(sig) = &signature {
            harness::stock::assert_verifies(&self.group.public.pk, CTX, MSG, sig);
        }
        End { opened, gaps, signature }
    }

    /// A whole block in which an attempt passes.
    pub fn whole(&mut self, b: usize) -> End {
        let (s, _, each) = self.before_answer(b);
        let replies = self.answers(&each).expect("answer");
        self.end(s, &replies)
    }

    /// In a request to place j that starts with head bytes: where the common bytes and the part of dealer p lie.
    pub fn span(
        &self,
        (head, len): (usize, usize),
        deal: impl Fn(usize) -> Deal,
        j: usize,
        p: usize,
    ) -> (Range<usize>, Range<usize>) {
        let before: usize = (0..p).filter(|&q| q != j).map(|q| len + deal(q).part_len(j)).sum();
        let at = head + before;
        (at..at + len, at + len..at + len + deal(p).part_len(j))
    }

    pub fn in_toss(&self, j: usize, p: usize) -> (Range<usize>, Range<usize>) {
        let deal = |q| names::pool_deal(&self.group, &self.pid(), self.layout, q);
        self.span((0, names::rooted_len(self.layout)), deal, j, p)
    }

    pub fn in_ready(&self, j: usize, p: usize) -> (Range<usize>, Range<usize>) {
        let deal = |q| names::link_deal(&self.group, &self.pid(), self.layout, q);
        self.span((0, names::linked_len(self.layout)), deal, j, p)
    }

    pub fn in_answer(&self, b: usize, j: usize, p: usize) -> (Range<usize>, Range<usize>) {
        let deal = |q| names::block_deal(&self.group, &self.pid(), b, q);
        self.span((52 + 2 * self.t(), names::proof_len(self.layout)), deal, j, p)
    }
}

/// The message with one bit flipped.
pub fn flipped(m: &[u8], at: usize) -> Vec<u8> {
    let mut out = m.to_vec();
    out[at] ^= 1;
    out
}

/// The message with bytes written from a place on.
pub fn written(m: &[u8], at: usize, bytes: &[u8]) -> Vec<u8> {
    let mut out = m.to_vec();
    out[at..at + bytes.len()].copy_from_slice(bytes);
    out
}

/// The message one byte shorter, and one byte longer.
pub fn resized(m: &[u8]) -> [Vec<u8>; 2] {
    [m[..m.len() - 1].to_vec(), [m, &[0]].concat()]
}
