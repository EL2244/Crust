//! A signer's part of a list: the coin, masks, keys of chains and bodies.
#[cfg(feature = "levers")]
mod levers;

use crate::Abort;
use crate::fixed::Moved;
use crate::garble;
use crate::items::Kit;
use crate::key::Share;
use crate::profile::Form;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::sources;
use crate::sources::Expanded;
use crate::sources::Want;
use crate::stock::Mark;
use crate::stock::Ready;
use crate::stock::Stock;
use crate::view;
use crate::view::Name;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
use moulin_core::pick::OffsetTable;
use moulin_core::pick::Pick;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The uses of pads.
const COIN: u8 = 0;
const KEYS: u8 = 1;
const KEEPERS: u8 = 2;
const BODY: u8 = 3;
const MASK: u8 = 4;

/// What a signer keeps for the life of its key.
pub struct Signer {
    pub share: Share,
    pub keys: Keys,
    pub layer: Zeroizing<Vec<Key>>,
    pub table: OffsetTable,
    /// For each lane and polynomial, minus and then plus l_s(j) times the points of s_1.
    pub turns: Zeroizing<Vec<u32>>,
    /// With fixed signers, the seeds of their family and the move of the key.
    pub second: Option<(Keys, Moved)>,
    /// The rules of this crate and of the engine that tests leave out.
    pub without: (u64, u64),
    /// The digest and the own key of a sealed share.
    #[cfg(feature = "sealed")]
    pub sealed: Option<Box<crate::sealed::Own>>,
}

/// An open list.
pub struct List {
    pub coin: Name,
    /// The attempt and the kit of each position. In two rounds the attempt stands for both.
    pub positions: Vec<(Name, Name)>,
    signers: Set,
    mu: Digest,
    first: Digest,
    d: Digest,
    steps: usize,
    chain: Digest,
    /// The points of kappa, and of xi and lambda of each signer.
    points: Vec<K>,
    /// The reported coin.
    shown: Vec<u8>,
    /// For each position so far its challenge and the point of T(c) plus the mask.
    picks: Vec<Pick>,
    numbers: Vec<u64>,
    /// The accept key of each position whose body was sent.
    pub accept: Vec<Digest>,
    /// Whether it started on an announcement and lacks its approval.
    unapproved: bool,
    /// The own key of the coin, until the chain of a sealed key starts.
    #[cfg(feature = "sealed")]
    own: K,
    /// Whether the index goes first, and then the rest of each body that was sent.
    #[cfg(feature = "levers")]
    pub index: bool,
    #[cfg(feature = "levers")]
    rests: Vec<Vec<u8>>,
}

/// A list that waits for its approval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waiting {
    /// d_1, which names the list.
    pub list: Digest,
    /// mu of the announced message.
    pub mu: Digest,
    /// The signers.
    pub signers: Set,
    /// The coin, by which entries name the list.
    pub coin: Name,
}

impl Drop for List {
    fn drop(&mut self) {
        #[cfg(feature = "sealed")]
        self.own.zeroize();
        #[cfg(feature = "levers")]
        self.rests.zeroize();
        self.chain.zeroize();
        self.points.zeroize();
        self.numbers.zeroize();
        self.accept.zeroize();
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
        let len = (p.late() + 1) * (1 + first as usize);
        self.points = drawn.k[2 * p.t * k..2 * p.t * (k + 1)].to_vec();
        self.own.copy_from_slice(&drawn.own_k[2 * (p.t * k + rank)..][..2]);
        self.blinds = drawn.p[at..at + len].to_vec();
        if first && rank <= p.late() {
            self.own_key = drawn.own_p[at + p.late() + 1 + rank];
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

/// The image in K of a secret point in E.
fn embed(z: &[K; 8], a: u8) -> K {
    let mut bits = [K::ZERO; 8];
    for c in 0..8 {
        bits[c] = K([(a as u64 >> c) & 1, 0, 0, 0]);
    }
    K::dot(z, &bits)
}

/// x mod m for x under 2^60.
fn modulo(x: u64, m: u64) -> u64 {
    let guess = ((x as u128).wrapping_mul((u64::MAX / m) as u128) >> 64) as u64;
    let y = x.wrapping_sub(guess.wrapping_mul(m)).wrapping_sub(m);
    y.wrapping_add(m & (y >> 63).wrapping_neg())
}

/// The sum of public weights times residues modulo m, before its reduction.
fn weighed(weights: &[i64], x: &[u64], m: u64) -> u64 {
    let mut sum = 0u64;
    for i in 0..weights.len() {
        let value = if weights[i] < 0 { m.wrapping_sub(x[i]) } else { x[i] };
        sum = sum.wrapping_add(value.wrapping_mul(weights[i].unsigned_abs()));
    }
    sum
}

/// The first count weights of the challenge on Gamma.
fn on_gamma(cc: &[i64; 256], count: usize) -> [i64; GAMMA] {
    let mut weights = [0; GAMMA];
    for i in 0..count {
        weights[i] = if i == 0 { cc[0] } else { 2 * cc[i] };
    }
    weights
}

/// For each place b of the challenge that is not zero, 256 - b and whether it is negative.
fn taps(c: &[i64; 256]) -> Vec<(usize, bool)> {
    let mut places = Vec::with_capacity(49);
    for b in 0..256 {
        if c[b] != 0 {
            places.push((256 - b, c[b] < 0));
        }
    }
    places
}

/// The sum of the entries of a row at these places, with their signs.
#[inline(always)]
fn tapped(row: &[u32], places: &[(usize, bool)]) -> u64 {
    let mut sum = 0u64;
    for b in 0..places.len() {
        let x = row[places[b].0];
        sum = sum.wrapping_add(if places[b].1 { Q.wrapping_sub(x) } else { x } as u64);
    }
    sum
}

/// Writes minus and then plus the weight times the points, polynomial by polynomial.
fn turn(out: &mut [u32], points: &[u32], weight: u32) {
    for i in 0..PLACES[0] {
        let (x, at) = (ring::mul(weight, points[i]), 512 * (i / 256) + i % 256);
        (out[at], out[at + 256]) = (ring::sub(0, x), x);
    }
}

/// The same for all lanes.
fn turns(share: &Share, lanes: &[Vec<u32>]) -> Zeroizing<Vec<u32>> {
    let (p, len) = (&share.group.profile, 2 * PLACES[0]);
    let mut out = Zeroizing::new(vec![0; len * lanes.len()]);
    for s in 0..lanes.len() {
        turn(&mut out[len * s..len * (s + 1)], &lanes[s], view::lane_weight(p, s, share.me));
    }
    out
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

/// A term modulo P with the next pad of each stream.
fn pad_p(mut x: u64, pads: &mut [(Stream, bool)]) -> u64 {
    for o in 0..pads.len() {
        let pad = large::draw(&mut pads[o].0);
        x = if pads[o].1 { large::add(x, pad) } else { large::sub(x, pad) };
    }
    x
}

/// The same in the field of P^6 elements.
fn pad_six(mut x: Six, pads: &mut [(Stream, bool)]) -> Six {
    for o in 0..pads.len() {
        let pad = Six::draw(&mut pads[o].0);
        x = if pads[o].1 { x.plus(&pad) } else { x.minus(&pad) };
    }
    x
}

impl Signer {
    /// From a share and its keys.
    pub fn new(share: Share, keys: Keys, second: Option<(Keys, Moved)>) -> Signer {
        let layer = crate::key::layer(&keys, &share.group.kid);
        let turns = if let Some((_, moved)) = &second {
            turns(&share, &moved.lanes)
        } else {
            turns(&share, &share.lanes)
        };
        Signer {
            table: view::offsets(&share.group),
            #[cfg(feature = "sealed")]
            sealed: crate::sealed::own(&share, &keys),
            share,
            keys,
            layer,
            turns,
            second,
            without: (0, 0),
        }
    }

    /// The keys whose seeds give all that no gate reads: the second ones, or the only ones.
    pub fn seeds(&self) -> &Keys {
        if let Some((keys, _)) = &self.second { keys } else { &self.keys }
    }

    /// The lasting points of g_0 Gamma.
    fn gamma(&self) -> &[u64] {
        if let Some((_, moved)) = &self.second { &moved.gamma } else { &self.share.gamma }
    }

    /// Whether a rule is in force.
    pub fn holds(&self, rule: u64) -> bool {
        rule::holds(self.without.0, rule)
    }

    /// Whether the keys of the coin take tags.
    #[cfg(feature = "sealed")]
    fn tags(&self) -> bool {
        self.share.group.profile.sealed() && self.holds(rule::TAGS)
    }

    /// The weight of this signer in K at a slot.
    fn weight(&self, signers: Set, slot: usize) -> K {
        let p = &self.share.group.profile;
        K::embed(p.small(), p.small().lagrange_at(signers, self.share.me, p.slot(slot)))
    }

    /// The number of signers before this one.
    fn rank(&self, signers: Set) -> usize {
        (signers & ((1 << self.share.me) - 1)).count_ones() as usize
    }

    /// The point of T(c) plus the mask.
    fn number(&self, pick: &Pick, ready: &Ready, kit: &Kit) -> u64 {
        let (p, weights) =
            (&self.share.group.profile, on_gamma(&pick.cc, if self.holds(rule::GAMMA) { GAMMA } else { 0 }));
        let m = p.modulus();
        let part = if p.form == Form::Three {
            weighed(&weights, self.gamma(), m)
        } else {
            weighed(&weights, &ready.data.gamma, m)
        };
        modulo(weighed(&pick.c, &ready.data.u, m).wrapping_add(part).wrapping_add(kit.mask), m)
    }

    /// Appends the point of the response.
    fn response(&self, pick: &Pick, ready: &Ready, out: &mut Vec<u8>) {
        let (p, places) = (&self.share.group.profile, taps(&pick.c));
        let (lanes, mut sums, mut z) =
            (p.lanes(), Zeroizing::new(vec![0u64; p.bundles()]), Zeroizing::new(vec![0; p.bundles()]));
        for i in 0..PLACES[0] {
            let sum = tapped(&self.turns[512 * (5 * (i % lanes) + i / 256) + i % 256..], &places);
            sums[i / lanes] = sums[i / lanes].wrapping_add(sum);
        }
        for t in 0..z.len() {
            z[t] = ring::reduce(sums[t].wrapping_add(ready.data.packed[t] as u64));
        }
        wire::put_values(out, &z, 23);
    }

    /// The stream of pads with signer l, and whether it is added.
    fn pad(&self, d: &Digest, (kind, at): (u8, u8), l: usize) -> (Stream, bool) {
        let me = self.share.me;
        let tail = if me < l { [kind, at, me as u8, l as u8] } else { [kind, at, l as u8, me as u8] };
        (hash::prf(&self.layer[l], "frazil/pad", &[&self.share.group.kid, d, &tail]), me < l)
    }
}

impl List {
    /// Expands the values of the coin, and gives the list with its first message. The caller has tested and marked all
    /// items. digests holds d_a of each position.
    pub fn start(
        signer: &Signer,
        (signers, mu, unapproved): (Set, &Digest, bool),
        (coin, rid): (Name, &Digest),
        positions: Vec<(Name, Name)>,
        digests: &[(Digest, Name)],
        out: &mut Vec<u8>,
        #[cfg(feature = "levers")] index: bool,
    ) -> List {
        let (wants, own) = coin_wants(&members(signers), signer.share.me, coin.index);
        let mut drawn = sources::expand_under(signer.seeds(), rid, &wants, &[], signer.without.0);
        let (first, mut key) = (
            view::list(&signer.share.group, signers, mu, &coin, digests),
            Zeroizing::new(Vec::with_capacity(32)),
        );
        #[cfg(feature = "levers")]
        let first = view::formed(&signer.share.group.profile, &first, index && signer.holds(rule::FORM));
        if !signer.holds(rule::HIDDEN_COIN) {
            (drawn.k[0], drawn.k[1]) = (K::node(coin.index), K::ONE);
        }
        if signer.holds(rule::COIN_KEY) {
            drawn.own_k[own].encode(&mut key);
        }
        #[cfg(feature = "sealed")]
        if signer.tags() {
            key.zeroize();
        }
        let n = positions.len();
        let list = List {
            coin,
            positions,
            signers,
            mu: *mu,
            first,
            d: first,
            steps: 0,
            chain: view::chain(&first, signer.share.me, &key),
            points: core::mem::take(&mut drawn.k),
            shown: Vec::new(),
            picks: Vec::with_capacity(n),
            numbers: Vec::with_capacity(n),
            accept: Vec::with_capacity(n),
            unapproved,
            #[cfg(feature = "sealed")]
            own: drawn.own_k[own],
            #[cfg(feature = "levers")]
            index,
            #[cfg(feature = "levers")]
            rests: Vec::with_capacity(n),
        };
        let weight = signer.weight(signers, 0);
        let mut terms = [list.points[0].times(&weight), list.points[1].times(&weight)];
        out.reserve(64);
        list.put_k(signer, (COIN, 0), &mut terms, out);
        list
    }

    /// Its names, if it lacks its approval.
    pub fn waiting(&self) -> Option<Waiting> {
        let out = Waiting { list: self.first, mu: self.mu, signers: self.signers, coin: self.coin };
        if self.unapproved { Some(out) } else { None }
    }

    /// Whether it has this d_1.
    pub fn named(&self, list: &Digest) -> bool {
        self.first == *list
    }

    /// Takes an approval, if it lacks one and this one names its d_1, its signers and its mu.
    pub fn approve(&mut self, signer: &Signer, list: &Digest, signers: Set, mu: &Digest) -> bool {
        let named = self.named(list) | !signer.holds(rule::APPROVED_LIST);
        let same = (self.mu == *mu) | !signer.holds(rule::APPROVED_MESSAGE);
        let taken = self.unapproved & named & same & (self.signers == signers);
        self.unapproved &= !taken;
        taken
    }

    /// The bodies that are due at a Step on count positions.
    fn due(&self, p: &Profile, count: usize) -> usize {
        if p.form == Form::Three { self.picks.len() - self.accept.len() } else { count }
    }

    /// Whether a Step on count positions must not run: bodies are due, and the approval has not come.
    pub fn holds_back(&self, signer: &Signer, count: usize) -> bool {
        self.unapproved && self.due(&signer.share.group.profile, count) > 0 && signer.holds(rule::APPROVAL)
    }

    /// Whether a Step passes the tests on lengths and on the reported numbers.
    pub fn fits(&self, count: usize, reply: &[u8]) -> bool {
        self.told(count, reply).is_ok()
    }

    /// The streams of pads with all other signers, and whether each is added.
    fn pads(&self, signer: &Signer, (kind, position): (u8, usize)) -> Vec<(Stream, bool)> {
        let others = members(self.signers & !(1 << signer.share.me));
        let d = if signer.holds(rule::DIGEST) { self.d } else { [self.steps as u8; 64] };
        let (at, mut out) =
            (position as u8 * signer.holds(rule::POSITION) as u8, Vec::with_capacity(others.len()));
        for o in 0..others.len() {
            out.push(signer.pad(&d, (kind, at), others[o]));
        }
        out
    }

    /// Appends terms over K with their pads, and erases them.
    fn put_k(&self, signer: &Signer, label: (u8, usize), terms: &mut [K], out: &mut Vec<u8>) {
        let mut pads = self.pads(signer, label);
        for o in 0..pads.len() {
            pad_k(&mut pads[o].0, terms);
        }
        for i in 0..terms.len() {
            terms[i].encode(out);
        }
        terms.zeroize();
    }

    /// Takes a reply and a number of positions, and appends the message. The caller has tested holds_back, and closes
    /// the list at a refusal.
    pub fn step(
        &mut self,
        signer: &Signer,
        stock: &mut Stock,
        count: usize,
        reply: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (p, from, sent) = (&signer.share.group.profile, self.picks.len(), self.accept.len());
        let (told, bodies) = (self.told(count, reply)?, self.due(p, count));
        if self.steps == 0 {
            self.shown = reply.to_vec();
        }
        let challenges = self.pick(signer, stock, count)?;
        (self.d, self.steps) = (view::step(&self.d, count, &challenges, reply), self.steps + 1);
        out.reserve(69 * p.t + bodies * view::body_bytes(p) + 7 * count + 64);
        if sent == 0 && bodies > 0 {
            self.keys(signer, out);
            #[cfg(feature = "sealed")]
            self.start_chain(signer);
        }
        if p.form != Form::Three {
            return self.answer(signer, stock, out);
        }
        if bodies > 0 {
            self.release(signer, stock, &told, out)?;
        }
        self.masks(signer, stock, from, out);
        Ok(())
    }

    /// Tests the lengths, and gives the reported numbers.
    fn told(&self, count: usize, reply: &[u8]) -> Result<Vec<u64>, Abort> {
        let (from, sent) = (self.picks.len(), self.accept.len());
        let expected = if self.steps == 0 { 64 } else { wire::bytes(from - sent, 49) };
        if reply.len() != expected || from + count > self.positions.len() || count + from - sent == 0 {
            return Err(Abort::Malformed);
        }
        if self.steps == 0 { Ok(Vec::new()) } else { large::take(reply, from - sent) }
    }

    /// Runs Pick on the next count positions, and gives what the digest reads of the challenges.
    fn pick(&mut self, signer: &Signer, stock: &Stock, count: usize) -> Result<Vec<u8>, Abort> {
        let (from, mut challenges, mut result) = (self.picks.len(), Vec::with_capacity(52 * count), Ok(()));
        for i in from..from + count {
            if result.is_ok() {
                result = self.pick_at(signer, stock, i, &mut challenges);
            }
        }
        result?;
        Ok(challenges)
    }

    fn pick_at(&mut self, signer: &Signer, stock: &Stock, i: usize, to: &mut Vec<u8>) -> Result<(), Abort> {
        let Some((ready, _)) = stock.attempt(&self.positions[i].0) else { return Err(Abort::Used) };
        let view = (&self.mu, &self.shown[..], &self.first);
        let Some(picked) = view::picked((&signer.share.group, &signer.table), view, i, &ready.w) else {
            return Err(Abort::Test);
        };
        let number = match (&ready.kit, stock.kit(&self.positions[i].1)) {
            (Some(kit), _) => signer.number(&picked.pick, ready, kit),
            (None, Some((held, _))) => signer.number(&picked.pick, ready, &held.0),
            _ => return Err(Abort::Used),
        };
        self.numbers.push(number);
        view::challenge(&picked.pick, to);
        self.picks.push(picked.pick);
        Ok(())
    }

    /// Marks the kits of the positions from this one on, and appends their masked terms.
    fn masks(&self, signer: &Signer, stock: &mut Stock, from: usize, out: &mut Vec<u8>) {
        let (weight, mut terms) =
            (large::lagrange(self.signers, signer.share.me), Vec::with_capacity(self.picks.len() - from));
        for i in from..self.picks.len() {
            stock.mark_kit(&self.positions[i].1, Some(Mark::Masked));
            let mut pads = self.pads(signer, (MASK, i));
            terms.push(ct::open(pad_p(large::mul(weight, self.numbers[i]), &mut pads)));
        }
        wire::put_wide(out, &terms, 49);
    }

    /// The terms for the keys of the coin.
    fn keys(&self, signer: &Signer, out: &mut Vec<u8>) {
        let (x, weight) = (&self.points, signer.weight(self.signers, 0));
        let gap = Zeroizing::new([
            x[0].plus(&K::decode(&self.shown[..32])),
            x[1].plus(&K::decode(&self.shown[32..])),
        ]);
        let mut terms = vec![K::ZERO; signer.share.group.profile.t];
        for l in 0..terms.len() {
            terms[l] = x[2 + 3 * l].plus(&K::dot(&x[3 + 3 * l..5 + 3 * l], &gap[..])).times(&weight);
        }
        #[cfg(feature = "sealed")]
        self.add_tags(signer, &mut terms);
        self.put_k(signer, (KEYS, 0), &mut terms, out);
    }

    /// The lock of a plain or a sealed key.
    #[cfg(feature = "sealed")]
    fn lock(&self, signer: &Signer, i: usize, key: &[u8], bytes: &mut [u8]) {
        let kit = (signer.share.group.profile.sealed(), &self.positions[i].1);
        crate::sealed::lock(kit, &self.d, (i, signer.share.me), key, bytes);
    }

    /// Adds the tag toward each other signer to the term for its key.
    #[cfg(feature = "sealed")]
    fn add_tags(&self, signer: &Signer, terms: &mut [K]) {
        let (all, me, kid) = (members(self.signers), signer.share.me, &signer.share.group.kid);
        for l in 0..if signer.tags() { all.len() } else { 0 } {
            if all[l] != me {
                terms[l] =
                    terms[l].plus(&crate::sealed::tag(&signer.layer[all[l]], kid, &self.d, me, all[l]));
            }
        }
    }

    /// Starts the chain on the newest digest, from the own key plus the tags of all others.
    #[cfg(feature = "sealed")]
    fn start_chain(&mut self, signer: &Signer) {
        if signer.tags() {
            let (me, kid) = (signer.share.me, &signer.share.group.kid);
            let (others, mut key) =
                (members(self.signers & !(1 << me)), Zeroizing::new(Vec::with_capacity(32)));
            for o in 0..others.len() {
                let j = others[o];
                self.own = self.own.plus(&crate::sealed::tag(&signer.layer[j], kid, &self.d, j, me));
            }
            if signer.holds(rule::COIN_KEY) {
                self.own.encode(&mut key);
            }
            self.chain = view::chain(&self.d, me, &key);
        }
        self.own.zeroize();
    }

    /// Locks the point of the response behind the terms from byte start on, covers the body and moves the chain.
    fn seal(
        &mut self,
        signer: &Signer,
        ready: &Ready,
        (reject, accept): (&[u8], &[u8]),
        start: usize,
        out: &mut Vec<u8>,
    ) {
        let (i, at, mut kept) = (self.accept.len(), out.len(), [0; 64]);
        #[cfg(feature = "levers")]
        self.put_zeros(signer, out);
        signer.response(&self.picks[i], ready, out);
        #[cfg(not(feature = "sealed"))]
        view::lock(&self.d, i, signer.share.me, accept, &mut out[at..]);
        #[cfg(feature = "sealed")]
        self.lock(signer, i, accept, &mut out[at..]);
        view::wrap(&self.d, i, &self.chain, &mut out[start..]);
        #[cfg(feature = "levers")]
        self.keep_rest(signer, (start, at), out);
        let len = if signer.holds(rule::REJECT_KEY) { reject.len() } else { 0 };
        self.chain = view::rejected(&self.chain, &reject[..len]);
        kept[..accept.len()].copy_from_slice(accept);
        self.accept.push(kept);
    }

    /// The bodies of two rounds.
    fn answer(&mut self, signer: &Signer, stock: &Stock, out: &mut Vec<u8>) -> Result<(), Abort> {
        let mut result = Ok(());
        for i in self.accept.len()..self.picks.len() {
            if result.is_ok() {
                result = self.answer_at(signer, stock, i, out);
            }
        }
        result
    }

    fn answer_at(
        &mut self,
        signer: &Signer,
        stock: &Stock,
        i: usize,
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (p, name, start) = (&signer.share.group.profile, self.positions[i].0, out.len());
        let Some((ready, held)) = stock.attempt(&name) else { return Err(Abort::Used) };
        let (signers, garblers, v) = (self.signers, p.garblers(held.turn, name.index), self.numbers[i]);
        let (answer, mut pads) = (garble::Answer { signers, garblers, v }, self.pads(signer, (BODY, i)));
        garble::terms(p, signer.share.me, (&ready.data, &held.steps), &answer, &mut pads, out);
        self.seal(signer, ready, (&ready.keys[0], &ready.keys[1]), start, out);
        Ok(())
    }

    /// The values of the kits of count positions that wait, in one pass for each batch.
    fn seeds(&self, signer: &Signer, stock: &Stock, count: usize) -> Result<Vec<Seeds>, Abort> {
        let (mut out, mut done, mut result) = (Vec::with_capacity(count), vec![false; count], Ok(()));
        for _ in 0..count {
            out.push(Seeds {
                points: Vec::new(),
                own: [K::ZERO; 2],
                blinds: Vec::new(),
                own_key: Six([0; 6]),
            });
        }
        for first in 0..count {
            if result.is_ok() {
                result = self.pass(signer, stock, first, &mut done, &mut out);
            }
        }
        result?;
        Ok(out)
    }

    /// The pass for the batch of waiting position first, which serves all positions that are not done.
    fn pass(
        &self,
        signer: &Signer,
        stock: &Stock,
        first: usize,
        done: &mut [bool],
        out: &mut [Seeds],
    ) -> Result<(), Abort> {
        let (p, from, all) = (&signer.share.group.profile, self.accept.len(), members(self.signers));
        let Some((_, held)) = stock.kit(&self.positions[from + first].1) else { return Err(Abort::Used) };
        let mut pass = Pass { over_k: Vec::new(), over_p: Vec::new(), these: Vec::new() };
        for i in first..done.len() {
            let name = self.positions[from + i].1;
            if let Some(slot) = waits(stock, &name, &held.digest, done[i]) {
                pass.add(&all, p.late() + 1, i, (name.index, slot));
                done[i] = true;
            }
        }
        if !pass.these.is_empty() {
            let drawn = sources::expand_under(
                signer.seeds(),
                &held.rid,
                &pass.over_k,
                &pass.over_p,
                signer.without.0,
            );
            pass.hand(p, &drawn, signer.rank(self.signers), out);
        }
        Ok(())
    }

    /// xi' of keeper g plus the blinds times the gaps of the waiting positions.
    fn guarded(&self, seeds: &[Seeds], told: &[u64], g: usize, keepers: usize) -> Six {
        let (from, mut term) = (self.accept.len(), seeds[0].blinds[keepers + g]);
        for i in 0..told.len() {
            let gap = large::sub(self.numbers[from + i], told[i]);
            term = term.plus(&seeds[i].blinds[g].scale(gap));
        }
        term
    }

    /// The terms for the keys of the keepers. A keeper moves its chain.
    fn keepers(&mut self, signer: &Signer, seeds: &[Seeds], told: &[u64], out: &mut Vec<u8>) {
        let (f, weight) = (signer.share.group.profile.late(), large::lagrange(self.signers, signer.share.me));
        let mut pads = self.pads(signer, (KEEPERS, self.accept.len()));
        for g in 0..f + 1 {
            pad_six(self.guarded(seeds, told, g, f + 1).scale(weight), &mut pads).encode(out);
        }
        if signer.rank(self.signers) <= f {
            let mut key = Zeroizing::new(Vec::with_capacity(64));
            if signer.holds(rule::KEEPER_KEY) {
                seeds[0].own_key.encode(&mut key);
            }
            self.chain = view::kept(&self.chain, &key);
        }
    }

    /// The terms for the keys of the keepers, and the bodies of three rounds.
    fn release(
        &mut self,
        signer: &Signer,
        stock: &Stock,
        told: &[u64],
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let seeds = self.seeds(signer, stock, told.len())?;
        self.keepers(signer, &seeds, told, out);
        let (z, mut result) = (K::powers(signer.share.group.profile.small()), Ok(()));
        for i in 0..told.len() {
            if result.is_ok() {
                result = self.body(signer, stock, &seeds[i], (&z, told[i]), out);
            }
        }
        result
    }

    /// The body of the next position, for this reported number.
    fn body(
        &mut self,
        signer: &Signer,
        stock: &Stock,
        x: &Seeds,
        (z, told): (&[K; 8], u64),
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (p, i, start) = (&signer.share.group.profile, self.accept.len(), out.len());
        let Some((ready, _)) = stock.attempt(&self.positions[i].0) else { return Err(Abort::Used) };
        let Some((kit, _)) = stock.kit(&self.positions[i].1) else { return Err(Abort::Used) };
        let bit = Zeroizing::new(embed(z, kit.0.bits[p.first_cell(told)]));
        let mut terms = x.terms(&bit, &signer.weight(self.signers, kit.0.slot), p.t);
        self.put_k(signer, (BODY, i), &mut terms, out);
        let mut keys = Zeroizing::new(Vec::with_capacity(64));
        x.own[0].encode(&mut keys);
        x.own[0].plus(&x.own[1]).encode(&mut keys);
        self.seal(signer, ready, (&keys[..32], &keys[32..]), start, out);
        Ok(())
    }
}

/// The slot of a kit that is held, lies in this batch and is not done.
fn waits(stock: &Stock, name: &Name, batch: &Digest, done: bool) -> Option<usize> {
    match stock.kit(name) {
        Some((kit, _)) if !done && name.batch == *batch => Some(kit.0.slot),
        _ => None,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn weighted_sums_agree_with_long_arithmetic() {
        for m in [large::P, 95_041_567, 259_106_347] {
            let (x, w) = ([m - 1, 0, m / 3, 5], [-49, -500, 300, 46]);
            let want =
                x.iter().zip(w).map(|(x, w)| *x as i128 * w as i128).sum::<i128>().rem_euclid(m as i128);
            assert_eq!(modulo(weighed(&w, &x, m), m) as i128, want);
            assert!([0, m - 1, m, 945 * m - 1, 945 * m].iter().all(|&y| modulo(y, m) == y % m));
        }
    }

    /// Holder 0 of 3 of 4, with three listed positions.
    #[cfg(feature = "lab")]
    pub(crate) fn listed(form: Form) -> (Signer, Stock, List) {
        use seed_engine::keys::{Long, Terms, deal};
        let (p, three) = (Profile::row(form, 3, 4, 1).unwrap(), form == Form::Three);
        let mut keys =
            deal(&Terms { n: 4, f: 1, holders: [7; 64], long: Long::Aes, slots: 2 }, &[5; 64], &[1; 64])
                .unwrap();
        let (mut shares, secret) = crate::lab::deal(&p, &keys, &[2; 64]);
        let order =
            crate::items::Order { attempts: 3, kits: 3 * three as usize, coins: 1, short: true, turn: 0 };
        let mut made = crate::ideal::batch(&shares, &secret, order, &[3; 64], &[4; 64]).0.remove(0);
        let (mut attempts, mut kits) = (Vec::new(), Vec::new());
        for (data, kit) in made.attempts.drain(..).zip(made.kits.drain(..)) {
            let (own, apart) = if three { (None, Some(kit)) } else { (Some(kit), None) };
            let (keys, w, d, mark) = ([[5; 64]; 2], vec![6; 1536], [7; 64], Mark::Listed);
            attempts.push(Some(Box::new(Ready { data, kit: own, keys, w, d, mark })));
            kits.extend(apart.map(|x| Some(Box::new((x, Mark::Listed)))));
        }
        let (coins, steps) = (vec![false], Zeroizing::new(made.steps.clone()));
        let held = crate::stock::Held {
            digest: [4; 64],
            rid: [3; 64],
            turn: 0,
            attempts,
            kits,
            coins,
            steps,
            #[cfg(feature = "sealed")]
            signers: 0,
        };
        let (signer, name) =
            (Signer::new(shares.remove(0), keys.remove(0), None), |index| Name { batch: [4; 64], index });
        let positions: Vec<_> = (0..3).map(|i| (name(i), name(i))).collect();
        let digests: Vec<_> = positions.iter().map(|x| ([7; 64], x.1)).collect();
        let (view, coin) = ((7, &[8; 64], false), (name(0), &[3; 64]));
        let list = List::start(
            &signer,
            view,
            coin,
            positions,
            &digests,
            &mut Vec::new(),
            #[cfg(feature = "levers")]
            false,
        );
        (signer, Stock(vec![held]), list)
    }

    #[test]
    #[cfg(feature = "lab")]
    fn a_missing_item_stops_a_step_at_its_position() {
        for (form, kit, at) in [Form::Three, Form::Two]
            .map(|f| [(f, false), (f, true)])
            .as_flattened()
            .iter()
            .flat_map(|x| (0..4).map(|at| (x.0, x.1, at)))
        {
            let lost = at < 3 && !(kit && form == Form::Two);
            let (want, three) = (if lost { Err(Abort::Used) } else { Ok(()) }, form == Form::Three);
            let spend = |stock: &mut Stock| {
                let name = Name { batch: [4; 64], index: at };
                if kit { stock.mark_kit(&name, None) } else { stock.mark_attempt(&name, None) }
            };
            let (signer, mut stock, mut list) = listed(form);
            spend(&mut stock);
            assert_eq!(list.step(&signer, &mut stock, 3, &[9; 64], &mut Vec::new()), want);
            assert_eq!(list.picks.len(), if lost { at } else { 3 });
            let (signer, mut stock, mut list) = listed(form);
            list.shown = vec![9; 64];
            list.pick(&signer, &stock, 3).unwrap();
            spend(&mut stock);
            let sent = if three {
                list.release(&signer, &stock, &[1, 2, 3], &mut Vec::new())
            } else {
                list.answer(&signer, &stock, &mut Vec::new())
            };
            assert_eq!(
                (sent, list.accept.len()),
                (
                    want,
                    if !lost {
                        3
                    } else if kit {
                        0
                    } else {
                        at
                    }
                )
            );
        }
    }
}
