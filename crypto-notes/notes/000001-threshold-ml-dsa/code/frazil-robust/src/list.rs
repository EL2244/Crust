//! A signer's part of a list: coin, masks, keys, tags and bodies, and the steps on a held list.
use crate::Abort;
use crate::Profile;
use crate::case;
use crate::draw;
use crate::holder::Holder;
use crate::items::Attempt;
use crate::items::Kit;
use crate::items::Name;
use crate::rule;
use crate::stock::Mark;
use crate::stock::Stock;
use crate::story;
use crate::story::Bunch;
use crate::story::Open;
use crate::story::Quarrel;
use crate::story::Step;
use crate::story::Story;
use frazil::profile::GAMMA;
use frazil::sources;
use frazil::sources::Expanded;
use frazil::sources::Want;
use frazil::view;
use mldsa::Stream;
use mldsa::ring;
use moulin_core::pick::Pick;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::crew;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What a signer keeps of a body that it has sent.
struct Body {
    /// The chain that covers it, and the accept key.
    chain: Digest,
    accept: [u8; 32],
    /// Its padded terms, and the points of the response in their lanes.
    terms: Vec<K>,
    places: Zeroizing<Vec<u32>>,
    /// The bytes of each (Z1) that it has answered, and whether it has given the account on the last one.
    asked: Vec<[u8; 32]>,
    proved: bool,
}

impl Drop for Body {
    fn drop(&mut self) {
        self.chain.zeroize();
        self.accept.zeroize();
        self.terms.zeroize();
    }
}

/// A list, open or held.
pub struct List {
    pub coin: Name,
    /// The attempt and the kit of each position.
    pub positions: Vec<(Name, Name)>,
    pub held: bool,
    /// Its number among the lists of this party.
    pub born: u64,
    story: Story,
    mu: Digest,
    chain: Digest,
    /// The points of kappa, and of xi and lambda of each signer.
    points: Vec<K>,
    /// For each masked position its challenge and the point of T(c) plus the mask.
    picks: Vec<Pick>,
    numbers: Vec<u64>,
    #[allow(clippy::vec_box)]
    bodies: Vec<Box<Body>>,
    /// The elements that went out in the clear, by use.
    sent: [Open; 5],
    /// The dispute that it has answered, with its sketches by other signer.
    quarrel: Option<(Quarrel, Open)>,
    /// The sketches that it has signed: bit 2l + ring for the other signer l.
    signed: u64,
}

impl Drop for List {
    fn drop(&mut self) {
        self.shut();
    }
}

/// What a Release reads of one kit.
struct Seeds {
    /// The points of sigma and delta of each signer, and the own values.
    points: Vec<K>,
    own: [K; 2],
    /// The points of lambda' of each keeper, and for the first kit those of xi' and the own value.
    blinds: Vec<Six>,
    own_key: Six,
}

impl Drop for Seeds {
    fn drop(&mut self) {
        self.points.zeroize();
        self.own.zeroize();
        self.blinds.zeroize();
        self.own_key.zeroize();
    }
}

impl Seeds {
    /// Takes the values of kit number k of a pass, whose blinds start at place at, and gives the number of its blinds.
    fn take(
        &mut self,
        p: &Profile,
        drawn: &Expanded,
        rank: usize,
        (k, at, first): (usize, usize, bool),
    ) -> usize {
        let len = (p.f + 1) * (1 + first as usize);
        self.points = drawn.k[2 * p.t * k..2 * p.t * (k + 1)].to_vec();
        self.own.copy_from_slice(&drawn.own_k[2 * (p.t * k + rank)..][..2]);
        self.blinds = drawn.p[at..at + len].to_vec();
        if first && rank <= p.f {
            self.own_key = drawn.own_p[at + p.f + 1 + rank];
        }
        len
    }

    /// The terms toward the seeds of all signers, for the point of the verdict bit.
    fn terms(&self, bit: &K, weight: &K, count: usize) -> Vec<K> {
        let mut terms = vec![K::ZERO; count];
        for l in 0..count {
            terms[l] = self.points[2 * l].plus(&bit.times(&self.points[2 * l + 1])).times(weight);
        }
        terms
    }
}

/// The values that one pass over the seeds of a batch expands, and the waiting positions that it serves.
struct Pass {
    over_k: Vec<Want>,
    over_p: Vec<Want>,
    these: Vec<usize>,
}

impl Pass {
    /// Adds waiting position i, whose kit has this index and slot.
    fn add(&mut self, all: &[usize], keepers: usize, i: usize, (index, slot): (usize, usize)) {
        for l in 0..all.len() {
            let (block, owner) = (sources::seed(index, all[l]), 1 << all[l]);
            self.over_k.push(Want { block, slot, owner });
            self.over_k.push(Want { block: block + 2, slot, owner });
        }
        for g in 0..keepers {
            self.over_p.push(Want { block: sources::keeper_blind(index, all[g]), slot: 0, owner: 0 });
        }
        for g in 0..if i == 0 { keepers } else { 0 } {
            let (block, owner) = (sources::keeper_key(index, all[g]), 1 << all[g]);
            self.over_p.push(Want { block, slot: 0, owner });
        }
        self.these.push(i);
    }

    /// Hands each position its values.
    fn hand(&self, p: &Profile, drawn: &Expanded, rank: usize, out: &mut [Seeds]) {
        let mut at = 0;
        for k in 0..self.these.len() {
            at += out[self.these[k]].take(p, drawn, rank, (k, at, self.these[k] == 0));
        }
    }
}

impl Body {
    /// Takes the bytes of a (Z1). Used after two.
    fn ask(&mut self, late: &[u8]) -> Result<(), Abort> {
        if self.asked.len() == 2 {
            return Err(Abort::Used);
        }
        let mut bytes = [0; 32];
        bytes.copy_from_slice(late);
        self.asked.push(bytes);
        self.proved = false;
        Ok(())
    }
}

/// The image in K of a secret point in E.
pub fn embed(z: &[K; 8], a: u8) -> K {
    let mut bits = [K::ZERO; 8];
    for c in 0..8 {
        bits[c] = K([(a as u64 >> c) & 1, 0, 0, 0]);
    }
    K::dot(z, &bits)
}

/// <c, u> + <cc*, gamma> modulo P, for public c.
pub fn form(c: &[i64], cc: &[i64], u: &[u64], gamma: &[u64]) -> u64 {
    let mut sum = 0u128;
    for i in 0..u.len() + gamma.len() {
        let (weight, x) = if i < u.len() { (c[i], u[i]) } else { (cc[i - u.len()], gamma[i - u.len()]) };
        let value = if weight < 0 { large::P.wrapping_sub(x) } else { x };
        let twice = 1 + (i > u.len()) as u64;
        sum = sum.wrapping_add((value as u128).wrapping_mul((twice * weight.unsigned_abs()) as u128));
    }
    large::reduce(sum)
}

fn number(h: &Holder, pick: &Pick, attempt: &Attempt, kit: &Kit) -> u64 {
    large::add(form(&pick.c, &pick.cc, &attempt.u, &h.share.points().2[..GAMMA]), kit.mask)
}

/// The values of a coin, and the place of the own key among them.
fn coin_wants(all: &[usize], me: usize, index: usize) -> (Vec<Want>, usize) {
    let (at, mut wants, mut own) = (sources::coin(index), Vec::with_capacity(2 + 3 * all.len()), 0);
    wants.push(Want { block: at, slot: 0, owner: 0 });
    wants.push(Want { block: at + 2, slot: 0, owner: 0 });
    for i in 0..all.len() {
        let block = sources::coin_key(index, all[i]);
        own = if all[i] == me { wants.len() } else { own };
        wants.push(Want { block, slot: 0, owner: 1 << all[i] });
        wants.push(Want { block: block + 2, slot: 0, owner: 0 });
        wants.push(Want { block: block + 4, slot: 0, owner: 0 });
    }
    (wants, own)
}

/// Adds the next elements of a stream to the terms.
fn pad_k(s: &mut Stream, terms: &mut [K]) {
    for i in 0..terms.len() {
        terms[i] = terms[i].plus(&K::draw(s));
    }
}

/// The next pad modulo P, a whole value or a single residue.
fn next_p(s: &mut Stream, kind: u8) -> Six {
    if kind == story::MASK { Six::embed(large::draw(s)) } else { Six::draw(s) }
}

/// Adds or subtracts such pads.
fn pad_six(s: &mut Stream, kind: u8, add: bool, terms: &mut [Six]) {
    for i in 0..terms.len() {
        let pad = next_p(s, kind);
        terms[i] = if add { terms[i].plus(&pad) } else { terms[i].minus(&pad) };
    }
}

/// Appends elements of K.
fn put_k(terms: &[K], out: &mut Vec<u8>) {
    for i in 0..terms.len() {
        terms[i].encode(out);
    }
}

/// Adds weight times the points in lane s to the bundles.
fn add_lane(bundles: &mut [u32], places: &[u32], (lanes, s): (usize, usize), weight: u32) {
    for t in 0..(places.len() - s).div_ceil(lanes) {
        bundles[t] = ring::add(bundles[t], ring::mul(weight, places[lanes * t + s]));
    }
}

/// Appends the point of the response, bundle by bundle.
fn put_response(p: &Profile, me: usize, places: &[u32], out: &mut Vec<u8>) {
    let mut bundles = Zeroizing::new(vec![0; p.bundles()]);
    for s in 0..p.lanes() {
        add_lane(&mut bundles, places, (p.lanes(), s), view::lane_weight(p, s, me));
    }
    wire::put_values(out, &bundles, 23);
}

/// The bytes of the sketch with this rank in a ring.
fn sketch(all: &Open, ring: usize, rank: usize) -> Vec<u8> {
    let mut out = Vec::new();
    if ring == 0 {
        all.k[rank].encode(&mut out);
    } else {
        all.p[rank].encode(&mut out);
    }
    out
}

impl List {
    /// Expands the values of the coin, and appends the first message. The caller has tested and marked all items.
    pub fn start(
        h: &Holder,
        (story, mu): (Story, &Digest),
        (coin, positions, born): (Name, Vec<(Name, Name)>, u64),
        out: &mut Vec<u8>,
    ) -> List {
        let (me, n) = (h.me(), positions.len());
        let (wants, own) = coin_wants(&members(story.signers), me, coin.index);
        let mut drawn = sources::expand(&h.keys, &story.sources[story.coin.0].rid, &wants, &[]);
        let mut key = Zeroizing::new(Vec::with_capacity(32));
        if h.holds(rule::COIN_KEY) {
            drawn.own_k[own].encode(&mut key);
        }
        let mut list = List {
            coin,
            positions,
            held: false,
            born,
            mu: *mu,
            chain: view::chain(&story.first, me, &key),
            story,
            points: core::mem::take(&mut drawn.k),
            picks: Vec::with_capacity(n),
            numbers: Vec::with_capacity(n),
            bodies: Vec::with_capacity(n),
            sent: story::unsent(),
            quarrel: None,
            signed: 0,
        };
        let weight = list.weight(h, 0);
        let mut terms = vec![K::ZERO; 2];
        (terms[0], terms[1]) = (list.points[0].times(&weight), list.points[1].times(&weight));
        list.pad(h, (story::COIN, 0), &mut terms);
        list.show(story::COIN, terms, out);
        list
    }

    /// Erases all that only an open list reads.
    pub fn shut(&mut self) {
        self.held = true;
        self.chain.zeroize();
        self.points.zeroize();
        self.numbers.zeroize();
    }

    /// The positions whose bodies were sent.
    pub fn released(&self) -> usize {
        self.bodies.len()
    }

    fn weight(&self, h: &Holder, slot: usize) -> K {
        let e = h.keys.terms.small();
        K::embed(e, e.lagrange_at(self.story.signers, h.me(), h.keys.terms.slot(slot)))
    }

    /// The number of signers before this one.
    fn rank(&self, h: &Holder) -> usize {
        (self.story.signers & ((1 << h.me()) - 1)).count_ones() as usize
    }

    /// Adds the pads with all other signers.
    fn pad(&self, h: &Holder, (kind, position): (u8, usize), terms: &mut [K]) {
        let (others, d) = (members(self.story.signers & !(1 << h.me())), self.story.d());
        for o in 0..others.len() {
            let mut s =
                story::pads(&h.layer[others[o]], &h.group().kid, (&d, kind, position), h.me(), others[o]);
            pad_k(&mut s, terms);
        }
    }

    /// The same modulo P, on whole values or on single residues.
    fn pad_p(&self, h: &Holder, (kind, position): (u8, usize), terms: &mut [Six]) {
        let (others, d) = (members(self.story.signers & !(1 << h.me())), self.story.d());
        for o in 0..others.len() {
            let mut s =
                story::pads(&h.layer[others[o]], &h.group().kid, (&d, kind, position), h.me(), others[o]);
            pad_six(&mut s, kind, h.me() < others[o], terms);
        }
    }

    /// Sends padded terms in the clear, and keeps them.
    fn show(&mut self, kind: u8, terms: Vec<K>, out: &mut Vec<u8>) {
        ct::open_slice(&terms);
        put_k(&terms, out);
        self.sent[kind as usize].k = terms;
    }

    /// Takes a reply and a number of positions, and appends the message. The caller closes the list at a refusal.
    pub fn step(
        &mut self,
        h: &Holder,
        stock: &mut Stock,
        count: usize,
        reply: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (p, from, sent) = (&h.group().profile, self.picks.len(), self.bodies.len());
        let told = self.told(count, reply)?;
        if self.story.steps.is_empty() {
            self.story.shown = reply.to_vec();
        }
        let challenges = self.pick(h, stock, count)?;
        let seeds = self.seeds(h, stock, told.len())?;
        self.note(count, &challenges, reply, &told);
        out.reserve(69 * p.t + told.len() * (view::body_bytes(p) + 32) + 7 * count + 80);
        if sent == 0 && !told.is_empty() {
            self.keys(h, out);
        }
        if !told.is_empty() {
            self.release(h, stock, &seeds, out)?;
        }
        self.masks(h, stock, from, out);
        Ok(())
    }

    /// Tests the lengths, and gives the reported numbers.
    fn told(&self, count: usize, reply: &[u8]) -> Result<Vec<u64>, Abort> {
        let (from, sent, first) = (self.picks.len(), self.bodies.len(), self.story.steps.is_empty());
        let expected = if first { 64 } else { wire::bytes(from - sent, 49) };
        if reply.len() != expected || from + count > self.positions.len() || count + from - sent == 0 {
            return Err(Abort::Malformed);
        }
        if first { Ok(Vec::new()) } else { large::take(reply, from - sent) }
    }

    /// Runs Pick on the next count positions, and gives what the digest reads of the challenges.
    fn pick(&mut self, h: &Holder, stock: &Stock, count: usize) -> Result<Vec<u8>, Abort> {
        let (from, mut challenges, mut result) = (self.picks.len(), Vec::with_capacity(52 * count), Ok(()));
        for i in from..from + count {
            if result.is_ok() {
                result = self.pick_at(h, stock, i, &mut challenges);
            }
        }
        result?;
        Ok(challenges)
    }

    fn pick_at(&mut self, h: &Holder, stock: &Stock, i: usize, to: &mut Vec<u8>) -> Result<(), Abort> {
        let Some((ready, _)) = stock.attempt(&self.positions[i].0) else { return Err(Abort::Used) };
        let Some((kit, _)) = stock.kit(&self.positions[i].1) else { return Err(Abort::Used) };
        let view = (&self.mu, &self.story.shown[..], &self.story.first);
        let Some(picked) = view::picked((h.group(), &h.table), view, i, &ready.w) else {
            return Err(Abort::Test);
        };
        self.numbers.push(number(h, &picked.pick, &ready.data, &kit.0));
        view::challenge(&picked.pick, to);
        self.picks.push(picked.pick);
        Ok(())
    }

    /// Writes the step on the last count positions into the story.
    fn note(&mut self, count: usize, challenges: &[u8], reply: &[u8], told: &[u64]) {
        let d = view::step(&self.story.d(), count, challenges, reply);
        self.story.steps.push(Step { d, masked: count, released: told.len() });
        for i in self.picks.len() - count..self.picks.len() {
            self.story.hashes.push(self.picks[i].ctilde);
        }
        self.story.numbers.extend_from_slice(told);
    }

    /// The masked term of position i.
    fn mask(&self, h: &Holder, weight: u64, i: usize) -> u64 {
        let mut x = [Six::embed(large::mul(weight, self.numbers[i]))];
        self.pad_p(h, (story::MASK, i), &mut x);
        ct::open(x[0].0[0])
    }

    /// Marks the kits of the positions from this one on, and appends their masked terms.
    fn masks(&mut self, h: &Holder, stock: &mut Stock, from: usize, out: &mut Vec<u8>) {
        let (weight, mut terms) =
            (large::lagrange(self.story.signers, h.me()), Vec::with_capacity(self.picks.len() - from));
        for i in from..self.picks.len() {
            stock.mark_kit(&self.positions[i].1, Some(Mark::Masked));
            let term = self.mask(h, weight, i);
            terms.push(term);
            self.sent[story::MASK as usize].p.push(Six::embed(term));
        }
        wire::put_wide(out, &terms, 49);
    }

    /// The terms for the keys of the coin.
    fn keys(&mut self, h: &Holder, out: &mut Vec<u8>) {
        let (x, weight, shown) = (&self.points, self.weight(h, 0), &self.story.shown);
        let gap = Zeroizing::new([x[0].plus(&K::decode(&shown[..32])), x[1].plus(&K::decode(&shown[32..]))]);
        let mut terms = vec![K::ZERO; h.group().profile.t];
        for l in 0..terms.len() {
            terms[l] = x[2 + 3 * l].plus(&K::dot(&x[3 + 3 * l..5 + 3 * l], &gap[..])).times(&weight);
        }
        self.pad(h, (story::KEYS, 0), &mut terms);
        self.show(story::KEYS, terms, out);
    }

    /// Whether the items of the count positions that wait are held.
    fn holds(&self, stock: &Stock, count: usize) -> bool {
        let (from, mut out) = (self.bodies.len(), true);
        for i in from..from + count {
            out &= stock.attempt(&self.positions[i].0).is_some() && stock.kit(&self.positions[i].1).is_some();
        }
        out
    }

    /// The values of the kits of count positions that wait, in one pass for each batch.
    fn seeds(&self, h: &Holder, stock: &Stock, count: usize) -> Result<Vec<Seeds>, Abort> {
        if !self.holds(stock, count) {
            return Err(Abort::Used);
        }
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(Seeds {
                points: Vec::new(),
                own: [K::ZERO; 2],
                blinds: Vec::new(),
                own_key: Six([0; 6]),
            });
        }
        for b in 0..self.story.sources.len() {
            self.pass(h, b, &mut out);
        }
        Ok(out)
    }

    /// The pass for source number b.
    fn pass(&self, h: &Holder, b: usize, out: &mut [Seeds]) {
        let (p, from, all) = (&h.group().profile, self.bodies.len(), members(self.story.signers));
        let source = &self.story.sources[b];
        let mut pass = Pass { over_k: Vec::new(), over_p: Vec::new(), these: Vec::new() };
        for i in 0..out.len() {
            let (at, index) = self.story.positions[from + i].kit;
            if at == b {
                pass.add(&all, p.f + 1, i, (index, source.slot(index)));
            }
        }
        if !pass.these.is_empty() {
            let drawn = sources::expand(&h.keys, &source.rid, &pass.over_k, &pass.over_p);
            pass.hand(p, &drawn, self.rank(h), out);
        }
    }

    /// xi' of keeper g plus the blinds times the gaps of the waiting positions.
    fn guarded(&self, seeds: &[Seeds], g: usize, keepers: usize) -> Six {
        let (from, mut term) = (self.bodies.len(), seeds[0].blinds[keepers + g]);
        for i in 0..seeds.len() {
            let gap = large::sub(self.numbers[from + i], self.story.numbers[from + i]);
            term = term.plus(&seeds[i].blinds[g].scale(gap));
        }
        term
    }

    /// The terms for the keys of the keepers. A keeper moves its chain.
    fn keepers(&mut self, h: &Holder, seeds: &[Seeds], out: &mut Vec<u8>) {
        let (f, weight) = (h.group().profile.f, large::lagrange(self.story.signers, h.me()));
        let mut terms = Vec::with_capacity(f + 1);
        for g in 0..f + 1 {
            terms.push(self.guarded(seeds, g, f + 1).scale(weight));
        }
        self.pad_p(h, (story::KEEPERS, self.bodies.len()), &mut terms);
        ct::open_slice(&terms);
        for g in 0..terms.len() {
            terms[g].encode(out);
        }
        self.sent[story::KEEPERS as usize].p.extend_from_slice(&terms);
        if self.rank(h) <= f {
            let mut key = Zeroizing::new(Vec::with_capacity(64));
            if h.holds(rule::KEEPER_KEY) {
                seeds[0].own_key.encode(&mut key);
            }
            self.chain = view::kept(&self.chain, &key);
        }
    }

    /// The terms for the keys of the keepers, the tag on the chain, and tags and bodies by position.
    fn release(
        &mut self,
        h: &Holder,
        stock: &Stock,
        seeds: &[Seeds],
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let d = self.story.d();
        self.keepers(h, seeds, out);
        out.extend_from_slice(&story::tag(&d, self.bodies.len(), h.me(), story::CHAIN, &self.chain));
        let (z, mut result) = (K::powers(h.keys.terms.small()), Ok(()));
        for i in 0..seeds.len() {
            if result.is_ok() {
                result = self.body(h, stock, &seeds[i], (&z, &d), out);
            }
        }
        result
    }

    /// The tags and the body of the next position.
    fn body(
        &mut self,
        h: &Holder,
        stock: &Stock,
        x: &Seeds,
        (z, d): (&[K; 8], &Digest),
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (p, me, i) = (&h.group().profile, h.me(), self.bodies.len());
        let Some((ready, _)) = stock.attempt(&self.positions[i].0) else { return Err(Abort::Used) };
        let Some((kit, _)) = stock.kit(&self.positions[i].1) else { return Err(Abort::Used) };
        let (at, index) = self.story.positions[i].kit;
        let bit = Zeroizing::new(embed(z, kit.0.bits[p.first_cell(self.story.numbers[i])]));
        let weight = self.weight(h, self.story.sources[at].slot(index));
        let places = draw::response(h.share.points().0, &self.picks[i].c, &ready.data.lanes);
        let (chain, accept, terms) = (self.chain, [0; 32], x.terms(&bit, &weight, p.t));
        let mut body = Box::new(Body { chain, accept, terms, places, asked: Vec::new(), proved: false });
        self.pad(h, (story::BODY, i), &mut body.terms);
        let mut keys = Zeroizing::new(Vec::with_capacity(64));
        x.own[0].encode(&mut keys);
        x.own[0].plus(&x.own[1]).encode(&mut keys);
        out.extend_from_slice(&story::tag(d, i, me, 0, &keys[..32]));
        out.extend_from_slice(&story::tag(d, i, me, 1, &keys[32..]));
        body.accept.copy_from_slice(&keys[32..]);
        self.seal(h, body, (d, &keys), out);
        Ok(())
    }

    /// Appends the terms and the locked point of the response, covers them, moves the chain and keeps the body.
    fn seal(&mut self, h: &Holder, body: Box<Body>, (d, keys): (&Digest, &[u8]), out: &mut Vec<u8>) {
        let (p, i, start) = (&h.group().profile, self.bodies.len(), out.len());
        put_k(&body.terms, out);
        put_response(p, h.me(), &body.places, out);
        view::lock(d, i, h.me(), &keys[32..], &mut out[start + 32 * p.t..]);
        view::wrap(d, i, &self.chain, &mut out[start..]);
        self.chain = view::rejected(&self.chain, &keys[..32]);
        self.bodies.push(body);
    }

    /// Whether this is the accept key of a position whose body was sent.
    pub fn accepts(&self, position: usize, key: &[u8]) -> bool {
        position < self.bodies.len() && ct::open(hash::same(&self.bodies[position].accept, key))
    }

    /// The sums of (Z1) on these bytes, which are public once they are sent.
    fn sums(&self, h: &Holder, d: &Digest, position: usize, late: &[u8]) -> Vec<F> {
        let weights = story::bundle_weights(h.group(), d, position, late);
        let sums = story::lane_sums(h.group(), &weights, &self.bodies[position].places);
        ct::open_slice(&sums);
        sums
    }

    /// (Z1), twice at most for a position. The caller has tested the showing.
    pub fn lanes(&mut self, h: &Holder, position: usize, late: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(d) = self.story.sent_under(position) else { return Err(Abort::Order) };
        self.bodies[position].ask(late)?;
        let (sums, mut out) = (self.sums(h, &d, position, late), Vec::new());
        for s in 0..sums.len() {
            wire::put_f(&mut out, &sums[s]);
        }
        Ok(out)
    }

    /// (Z2). The caller has tested the showing.
    pub fn places(&self, position: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(3680);
        ct::open_slice(&self.bodies[position].places);
        wire::put_values(&mut out, &self.bodies[position].places, 23);
        out
    }

    /// The account on the last sums that (Z1) has sent for a position, once.
    pub fn account(&mut self, h: &mut Holder, position: usize) -> Result<Vec<u8>, Abort> {
        if position >= self.bodies.len() || self.bodies[position].asked.is_empty() {
            return Err(Abort::Order);
        }
        let Some(d) = self.story.sent_under(position) else { return Err(Abort::Order) };
        if self.bodies[position].proved {
            return Err(Abort::Used);
        }
        let late = self.bodies[position].asked[self.bodies[position].asked.len() - 1];
        let sums = self.sums(h, &d, position, &late);
        let of = (h.group(), &h.keys.terms, h.me());
        let (case, shadow) = case::lanes(of, &self.story, (position, &late), &sums)?;
        self.bodies[position].proved = true;
        case::prove(h, (&case, &[]), shadow, None)
    }

    /// Appends the elements of a bunch, after at earlier ones of its kind.
    fn open_bunch(&self, b: &Bunch, at: usize, out: &mut Open) {
        if b.kind == story::BODY {
            out.k.extend_from_slice(&self.bodies[b.position].terms);
        } else {
            out.add(&self.sent[b.kind as usize], b, at);
        }
    }

    /// The open elements at a height.
    fn open(&self, h: &Holder, height: usize) -> Open {
        let (bunches, mut out, mut at) = (self.story.bunches(h.group(), height), Open::default(), [0; 5]);
        for i in 0..bunches.len() {
            let kind = bunches[i].kind as usize;
            self.open_bunch(&bunches[i], at[kind], &mut out);
            at[kind] += bunches[i].count;
        }
        out
    }

    /// The sketches with all other signers.
    fn sketches(&self, h: &Holder, q: &Quarrel) -> Open {
        let (bunches, me) = (self.story.bunches(h.group(), q.height), h.me());
        let (others, counts) = (members(self.story.signers & !(1 << me)), story::counts(&bunches));
        let (mut over_k, mut over_p) = (Vec::new(), Vec::new());
        for o in 0..others.len() {
            over_k.push(Quarrel::mask(me, others[o], 0));
            over_p.push(Quarrel::mask(me, others[o], 1));
        }
        let (masks, weights) = (sources::expand(&h.keys, &q.masks(), &over_k, &over_p), q.weights(counts));
        let mut out = Open { k: Vec::with_capacity(others.len()), p: Vec::with_capacity(others.len()) };
        for o in 0..others.len() {
            let (k, p) =
                Open::pads(&h.layer[others[o]], &h.group().kid, &bunches, me, others[o]).under(&weights);
            out.k.push(ct::open(k.plus(&masks.own_k[o])));
            if counts[1] > 0 {
                out.p.push(ct::open(p.minus(&masks.own_p[o])));
            }
        }
        out
    }

    /// (D1) and (D2), once: the height, dl and the chain. The caller has closed the list.
    pub fn dispute(&mut self, h: &mut Holder, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if b.len() < 65 || b.len() != 65 + 64 * (b[0] > 0) as usize {
            return Err(Abort::Malformed);
        }
        let (height, mut dl) = (b[0] as usize, [0; 64]);
        if height > self.bodies.len() || (self.quarrel.is_some() && h.holds(rule::ONE_ANSWER)) {
            return Err(Abort::Order);
        }
        if height > 0
            && h.holds(rule::HEIGHT)
            && !ct::open(hash::same(&self.bodies[height - 1].chain, &b[65..]))
        {
            return Err(Abort::Test);
        }
        dl.copy_from_slice(&b[1..65]);
        let (q, mut out) = (Quarrel { d: self.story.d(), height, dl }, Vec::new());
        let (sketches, open) = (self.sketches(h, &q), self.open(h, height));
        ct::open_slice(&open.k);
        sketches.put(&mut out);
        let (case, shadow) =
            case::dispute((h.group(), &h.keys.terms, h.me()), (&self.story, &q), &open, &sketches)?;
        out.extend_from_slice(&case::prove(h, (&case, &[]), shadow, None)?);
        #[cfg(feature = "lab")]
        if !h.holds(rule::CONSTANT) {
            open.under(&q.weights([open.k.len(), open.p.len()])).0.encode(&mut out);
        }
        (self.quarrel, self.signed) = (Some((q, sketches)), 0);
        Ok(out)
    }

    /// The signature on a sketch that it has sent, once, if its seeds give it again.
    pub fn sign(&mut self, h: &mut Holder, l: usize, ring: usize) -> Result<Vec<u8>, Abort> {
        let Some((q, sent)) = &self.quarrel else { return Err(Abort::Order) };
        let (others, me) = (self.story.signers & !(1 << h.me()), h.me());
        if l >= 32 || (others >> l) & 1 == 0 || ring > 1 || (ring == 1 && sent.p.is_empty()) {
            return Err(Abort::Order);
        }
        if (self.signed >> (2 * l + ring)) & 1 == 1 {
            return Err(Abort::Used);
        }
        let (again, rank) = (self.sketches(h, q), (others & ((1 << l) - 1)).count_ones() as usize);
        #[allow(unused_mut)]
        let (mut values, now) = (sketch(sent, ring, rank), sketch(&again, ring, rank));
        let key = crew::layers(&h.keys, &h.group().kid);
        if values != now || (!ct::open(hash::same(&key[l], &h.layer[l])) && h.holds(rule::FROM_SEEDS)) {
            return Err(Abort::Test);
        }
        let count = story::counts(&self.story.bunches(h.group(), q.height))[ring];
        let (q, count) = q.seen(count, h.holds(rule::SKETCH_VIEW));
        let on = q.digest(&h.group().kid, (me.min(l), me.max(l)), ring, count);
        self.signed |= 1 << (2 * l + ring);
        #[cfg(feature = "lab")]
        if !h.holds(rule::OWN_SKETCH) {
            values[3] ^= 1;
        }
        Ok(h.signer.sign(&h.share.group().kid, Tag::Sketch, &on, &values))
    }
}

#[cfg(feature = "lab")]
impl List {
    /// (Z2) at a masked position with no body, without the rule SENT.
    pub fn unsent(&self, h: &Holder, stock: &Stock, position: usize) -> Option<Vec<u8>> {
        let open = !h.holds(rule::SENT) && self.bodies.len() <= position && position < self.picks.len();
        let (ready, mut out) =
            (stock.attempt(&self.positions.get(position)?.0).filter(|_| open)?.0, Vec::new());
        let places = draw::response(h.share.points().0, &self.picks[position].c, &ready.data.lanes);
        wire::put_values(&mut out, &places, 23);
        Some(out)
    }

    /// The digest under which the body of a position was sent.
    pub fn sent_under(&self, position: usize) -> Option<Digest> {
        self.story.sent_under(position)
    }
}
