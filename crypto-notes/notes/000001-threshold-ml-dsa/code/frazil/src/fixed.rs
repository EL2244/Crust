//! Fixed signers: a move of the key to the degree of their family. It is one batch of all holders.
use crate::Abort;
use crate::key::Group;
use crate::key::Share;
use crate::profile::Form::Three;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::sources;
use crate::sources::OverE;
use crate::sources::OverP;
use crate::sources::OverQ;
use crate::sources::SPAN;
use mldsa::Q;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::family::Family;
use seed_engine::fq;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::pieces::Pieces;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
// The products modulo q lie under 2^46, and are added in words.
const _: () = assert!(SPAN < 1 << 17);

/// What names a move: the signers, the set-up of their family and the last digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Names {
    /// The signers.
    pub signers: Set,
    /// The name of the set-up of their family.
    pub setup: Digest,
    /// The last digest of the move.
    pub last: Digest,
}

impl Names {
    /// The 132 bytes that the name of each later batch hashes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.signers.to_le_bytes().to_vec();
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&self.last);
        out
    }
}

/// What a holder stores of a move.
pub struct Moved {
    /// Its names.
    pub names: Names,
    /// At a signer, the points of s_1 in each lane, and in three rounds those of g_0 Gamma.
    pub(crate) lanes: Vec<Vec<u32>>,
    pub(crate) gamma: Vec<u64>,
    /// The digest of the second keys, the names and these vectors.
    digest: Box<Digest>,
}

impl Drop for Moved {
    fn drop(&mut self) {
        self.lanes.zeroize();
        self.gamma.zeroize();
        self.digest.zeroize();
    }
}

/// The digest of kid, the number and the stored form of the second keys.
fn bound(share: &Share, second: &Keys) -> Zeroizing<Vec<u8>> {
    let parts: [&[u8]; 3] = [&share.group.kid, &[share.me as u8], &second.encode()];
    Zeroizing::new(hash::digest("frazil/second", &parts).to_vec())
}

/// The lanes and the coefficients of Gamma that a holder keeps.
fn kept(p: &Profile, signers: Set, me: usize) -> (usize, usize) {
    let signs = ((signers >> me) & 1) as usize;
    (signs * p.lanes(), signs * GAMMA * (p.form == Three) as usize)
}

impl Moved {
    /// Whether it was made under the kid and number of this share on these second keys, and is whole.
    pub fn fits(&self, share: &Share, second: &Keys) -> bool {
        ct::wiped!(STACK, {
            share.group.profile.fixed() && hash::same(&self.digest[..], &self.sealed(&bound(share, second)))
        })
    }

    /// The digest that it must hold. It reads secret seeds, so a writer who lacks them cannot form it.
    fn sealed(&self, bound: &[u8]) -> Digest {
        let mut vectors = Zeroizing::new(Vec::with_capacity(self.room()));
        self.put_vectors(&mut vectors);
        hash::digest("frazil/moved", &[bound, &self.names.encode(), &vectors])
    }

    /// Room for the stored form.
    fn room(&self) -> usize {
        204 + 3680 * self.lanes.len() + 7 * GAMMA
    }

    fn put_vectors(&self, out: &mut Vec<u8>) {
        for s in 0..self.lanes.len() {
            wire::put_values(out, &self.lanes[s], 23);
        }
        wire::put_wide(out, &self.gamma, 49);
    }

    /// The points, as a cheater reads its own.
    #[cfg(feature = "lab")]
    pub fn points(&self) -> (&[Vec<u32>], &[u64]) {
        (&self.lanes, &self.gamma)
    }

    /// Puts other points of s_1 in their place.
    #[cfg(feature = "lab")]
    pub fn replace(&mut self, lanes: &[Vec<u32>]) {
        self.lanes = lanes.to_vec();
    }

    /// The stored form: the names, the digest and the vectors.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = Zeroizing::new(Vec::with_capacity(self.room()));
            out.extend_from_slice(&self.names.encode());
            out.extend_from_slice(&self.digest[..]);
            self.put_vectors(&mut out);
            out
        })
    }

    /// From the stored form, for this share. It tests lengths and ranges, and fits tests the digest.
    pub fn decode(share: &Share, b: &[u8]) -> Result<Moved, Abort> {
        ct::wiped!(STACK, {
            if b.len() < 196 {
                return Err(Abort::Malformed);
            }
            let signers = Set::from_le_bytes([b[0], b[1], b[2], b[3]]);
            let (lanes, gamma) = kept(&share.group.profile, signers, share.me);
            if b.len() != 196 + 3680 * lanes + wire::bytes(gamma, 49) {
                return Err(Abort::Malformed);
            }
            let names = Names { signers, setup: [0; 64], last: [0; 64] };
            let (digest, mut at, mut over) = (Box::new([0; 64]), 196, 0);
            let mut out = Moved { names, lanes: Vec::with_capacity(lanes), gamma: Vec::new(), digest };
            out.names.setup.copy_from_slice(&b[4..68]);
            out.names.last.copy_from_slice(&b[68..132]);
            out.digest.copy_from_slice(&b[132..196]);
            for _ in 0..lanes {
                out.lanes.push(crate::key::read_lane(b, &mut at, &mut over));
            }
            out.gamma = crate::key::read(b, &mut at, gamma, 49, large::P, &mut over);
            if ct::open(over != 0) { Err(Abort::Malformed) } else { Ok(out) }
        })
    }
}

/// By piece s_1 less its mask, and in three rounds the same for g_0 Gamma.
struct Layout {
    key: Vec<(Wire, Public)>,
    gamma: Option<(Wire, Public)>,
}

fn program(p: &Profile, terms: &Terms, signers: Set, without: u64) -> Result<(Plan, Layout), Abort> {
    if !p.valid() || !p.serves(signers) || !p.fits(terms) {
        return Err(Abort::Order);
    }
    let senders = if rule::holds(without, rule::SENDERS) { p.second_senders() } else { p.f + 1 };
    let (wide, narrow) = (p.all(), p.arc(0, p.f + 1));
    let parties = Parties { preparers: p.all(), outsiders: 0, wide, narrow, folds: p.folds() };
    let (mut c, mut key, mut gamma) = (p.program(terms, parties), Vec::new(), None);
    for k in 0..p.n {
        let form = c.given(Ring::Residue, p.piece(0, k).1 - p.piece(0, k).0, 0, 0);
        key.push((form, c.open(Form::linear(form), p.arc(k, senders), 0)));
    }
    if p.form == Three {
        let form = c.given(Ring::Large, GAMMA, 0, 0);
        gamma = Some((form, c.open(Form::linear(form), p.arc(0, senders), 0)));
    }
    Ok((c.finish()?, Layout { key, gamma }))
}

/// The body of the request: eight bytes 255, which name no batch of items, the signers and the set-up.
fn body(signers: Set, setup: &Digest) -> Vec<u8> {
    let mut out = vec![255; 8];
    out.extend_from_slice(&signers.to_le_bytes());
    out.extend_from_slice(setup);
    out
}

/// The masks: modulo q for all holders at 0 and then for signers in each lane, and modulo P in both forms.
struct Masks {
    long: Zeroizing<Vec<u64>>,
    large: Zeroizing<Vec<u128>>,
}

/// The residues modulo q of seed number at, from strings of four bytes.
fn residues(pieces: &Pieces, at: usize, words: &[u64], x: &mut [u32]) {
    for i in 0..x.len() {
        x[i] = (words[i / 2] >> (32 * (i % 2))) as u32 & 0x7f_ffff;
        if ct::open(x[i] >= Q) {
            x[i] = pieces.spare(at, i);
        }
    }
}

impl Masks {
    /// Adds weight times x to vector number s.
    fn add_long(&mut self, s: usize, x: &[u32], weight: u32) {
        for i in 0..x.len() {
            let term = (x[i] as u64).wrapping_mul(weight as u64);
            self.long[PLACES[0] * s + i] = self.long[PLACES[0] * s + i].wrapping_add(term);
        }
    }

    /// Adds the strings under the weight of each form.
    fn add_large(&mut self, strings: &[u64], by: [u64; 2]) {
        for i in 0..self.large.len() {
            let term = (strings[i % GAMMA] as u128).wrapping_mul(by[i / GAMMA] as u128);
            self.large[i] = self.large[i].wrapping_add(term);
        }
    }

    fn reduce(&mut self) {
        for i in 0..self.long.len() {
            self.long[i] = fq::reduce_word(self.long[i]) as u64;
        }
        for i in 0..self.large.len() {
            self.large[i] = large::reduce_long(self.large[i]) as u128;
        }
    }

    /// Adds the residues of a set at 0, and of its set of signers in each lane.
    fn add_lanes(&mut self, over: &[OverQ], (set, signed): (Set, Set), x: &[u32]) {
        for s in 0..over.len() {
            self.add_long(s, x, over[s].of(if s == 0 { set } else { signed }));
        }
    }
}

fn draw(p: &Profile, second: &Keys, rid: &Digest, (lanes, gamma): (usize, usize)) -> Masks {
    let mut pieces = Pieces::new(second, &hash::digest("frazil/key-move", &[rid]));
    let (over_p, mut over_q, count) = (OverP::new(second), Vec::new(), GAMMA * (p.form == Three) as usize);
    for s in 0..1 + lanes {
        over_q.push(OverQ::new(second, s));
    }
    let (long, large) = (vec![0; (1 + lanes) * PLACES[0]], vec![0; count + gamma]);
    let mut out = Masks { long: Zeroizing::new(long), large: Zeroizing::new(large) };
    let mut words = Zeroizing::new(vec![0u64; PLACES[0] / 2 + GAMMA]);
    let mut x = Zeroizing::new(vec![0u32; PLACES[0]]);
    for at in 0..pieces.sets().len() {
        let set = pieces.sets()[at];
        let signed = sources::form(second, at, set);
        pieces.read(at, &[(0, PLACES[0] / 4 + GAMMA / 2)], &mut words);
        residues(&pieces, at, &words, &mut x);
        out.add_lanes(&over_q, (set, signed), &x);
        sources::mend(&pieces, at, PLACES[0] / 4, &mut words[PLACES[0] / 2..], large::ROOM);
        out.add_large(&words[PLACES[0] / 2..], [over_p.of(set), over_p.of(signed)]);
        if (at + 1).is_multiple_of(SPAN) {
            out.reduce();
        }
    }
    out.reduce();
    out
}

/// Adds 128 bits to the planes that a weight in E names.
fn add_bits(planes: &mut [u128; 8], bits: u128, weight: u8) {
    for c in 0..8 {
        planes[c] ^= bits & 0u128.wrapping_sub(((weight >> c) & 1) as u128);
    }
}

/// Adds one block for each kit, under the weights of a set and of its set of signers at the slot of the kit.
fn add_kits(out: &mut [[[u128; 8]; 2]], over: &[OverE], (set, signed): (Set, Set), words: &[u64]) {
    for y in 0..out.len() {
        let bits = words[2 * y] as u128 | (words[2 * y + 1] as u128) << 64;
        add_bits(&mut out[y][0], bits, over[y % over.len()].of(set));
        add_bits(&mut out[y][1], bits, over[y % over.len()].of(signed));
    }
}

/// For count kits the planes of the masks of their verdict bits, for all holders and then for signers.
pub(crate) fn verdict_masks(
    p: &Profile,
    second: &Keys,
    rid: &Digest,
    count: usize,
) -> Zeroizing<Vec<[[u128; 8]; 2]>> {
    let (mut out, mut words) =
        (Zeroizing::new(vec![[[0; 8]; 2]; count]), Zeroizing::new(vec![0u64; 2 * count]));
    let (mut pieces, mut over, mut runs) = (Pieces::new(second, &sources::name(rid)), Vec::new(), Vec::new());
    for s in 0..p.slots {
        over.push(OverE::new(second, s));
    }
    for y in 0..count {
        runs.push((sources::verdicts(y), 1));
    }
    for at in 0..pieces.sets().len() {
        let set = pieces.sets()[at];
        pieces.read(at, &runs, &mut words);
        add_kits(&mut out, &over, (set, sources::form(second, at, set)), &words);
    }
    out
}

/// The point in E of mask j.
pub(crate) fn point(planes: &[u128; 8], j: usize) -> u8 {
    let mut out = 0;
    for c in 0..8 {
        out |= ((planes[c] >> j) as u8 & 1) << c;
    }
    out
}

/// The planes of the wide form of mask j, with one lane for each of the count kits of a slot.
pub(crate) fn planes(
    p: &Profile,
    masks: &[[[u128; 8]; 2]],
    (slot, count): (usize, usize),
    j: usize,
) -> Vec<u64> {
    let words = count.div_ceil(64);
    let mut out = vec![0; p.small().m * words];
    for k in 0..p.small().m * count {
        let (c, i) = (k / count, k % count);
        out[c * words + i / 64] |= ((masks[p.slots * i + slot][0][c] >> j) as u64 & 1) << (i % 64);
    }
    out
}

/// The points of a piece less their masks.
fn less(points: &[u32], masks: &[u64]) -> Vec<u32> {
    let mut out = vec![0; points.len()];
    for i in 0..points.len() {
        out[i] = ring::sub(points[i], masks[i] as u32);
    }
    out
}

/// Writes a reply plus its masks.
fn put_sums(out: &mut [u32], shown: &[u32], masks: &[u64]) {
    for i in 0..shown.len() {
        out[i] = ring::add(masks[i] as u32, shown[i]);
    }
}

/// The same in each lane, from place from on.
fn put_lanes(lanes: &mut [Vec<u32>], from: usize, shown: &[u32], masks: &[u64]) {
    for s in 0..lanes.len() {
        put_sums(&mut lanes[s][from..], shown, &masks[PLACES[0] * (s + 1) + from..]);
    }
}

/// A holder's state in a move. Each error ends it for good.
pub struct Mover {
    layout: Layout,
    names: Names,
    bound: Zeroizing<Vec<u8>>,
    waiting: Option<(Salt, Plan)>,
    run: Option<Run>,
    masks: Option<Masks>,
    without: u64,
}

impl Mover {
    /// Gives the salt, from fresh bytes. Order unless the share fits the first keys, and the second keys lie beside them
    /// on this family, which has the bound on cheaters and the count of signers of the profile.
    pub fn new(
        share: &Share,
        keys: (&Keys, &Keys),
        family: &Family,
        fresh: &[u8; 64],
    ) -> Result<(Mover, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Mover::started(share, keys, family, fresh, 0) })
    }

    /// The same, with rules left out.
    #[cfg(feature = "lab")]
    pub fn without(
        share: &Share,
        keys: (&Keys, &Keys),
        family: &Family,
        fresh: &[u8; 64],
        rules: u64,
    ) -> Result<(Mover, Vec<u8>), Abort> {
        Mover::started(share, keys, family, fresh, rules)
    }

    fn started(
        share: &Share,
        (keys, second): (&Keys, &Keys),
        family: &Family,
        fresh: &[u8; 64],
        without: u64,
    ) -> Result<(Mover, Vec<u8>), Abort> {
        let p = &share.group.profile;
        let (plan, layout) = program(p, &keys.terms, family.signers(), without)?;
        let bears = family.cheaters() == p.cheaters || !rule::holds(without, rule::MOVE_BOUND);
        let same = second.beside(keys) && second.family() == family.digest();
        if !share.fits(keys) || !bears || !same {
            return Err(Abort::Order);
        }
        let names = Names { signers: family.signers(), setup: second.name, last: [0; 64] };
        let salt = Salt::draw(keys, &share.group.kid, fresh);
        let (out, bound) = (salt.bytes().to_vec(), bound(share, second));
        Ok((
            Mover { layout, names, bound, waiting: Some((salt, plan)), run: None, masks: None, without },
            out,
        ))
    }

    /// Whether the share fits the first keys, and kid, the number and the second keys are those of new.
    fn holds(&self, share: &Share, (keys, second): (&Keys, &Keys)) -> bool {
        share.fits(keys) && hash::same(&bound(share, second), &self.bound)
    }

    /// Takes the request, and then each reply but the last, and gives the next message. Order unless the share fits the
    /// first keys, and kid, the number and the second keys are those of new.
    pub fn step(&mut self, share: &Share, keys: (&Keys, &Keys), b: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = match self.waiting.take() {
                _ if !self.holds(share, keys) => Err(Abort::Order),
                Some((salt, plan)) => self.join(keys.0, (salt, plan), b),
                None => self.round(share, keys, b),
            };
            if out.is_err() {
                (self.run, self.masks) = (None, None);
            }
            out
        })
    }

    /// The salt names kid, and the body must name the own signers and second set-up.
    fn join(&mut self, keys: &Keys, start: (Salt, Plan), b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (request, own) = (Request::decode(b)?, body(self.names.signers, &self.names.setup));
        if request.body != own && rule::holds(self.without, rule::MOVE_BODY) {
            return Err(Abort::Order);
        }
        let (run, out) = Run::start(keys, start.0, &request, &[], start.1)?;
        self.run = Some(run);
        Ok(out)
    }

    fn round(&mut self, share: &Share, (keys, second): (&Keys, &Keys), b: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(mut run) = self.run.take() else { return Err(Abort::Order) };
        run.take(keys, b)?;
        if run.done() == 0 {
            let p = &share.group.profile;
            let masks = draw(p, second, &run.rid(), kept(p, self.names.signers, share.me));
            self.give(share, &masks, &mut run);
            self.masks = Some(masks);
        }
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }

    /// Gives the key less the wide forms of its masks.
    fn give(&self, share: &Share, masks: &Masks, run: &mut Run) {
        for k in 0..self.layout.key.len() {
            let (from, to) = share.group.profile.piece(0, k);
            run.give_residues(self.layout.key[k].0, less(&share.lanes[0][from..to], &masks.long[from..to]));
        }
        if let Some((wire, _)) = self.layout.gamma {
            let mut form = vec![0; GAMMA];
            for i in 0..GAMMA {
                form[i] = large::sub(share.gamma[i], masks.large[i] as u64);
            }
            run.give_large(wire, form);
        }
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        if let Some(run) = &self.run { run.waits_for_verdict() } else { false }
    }

    /// Takes the reply to Verdict, and gives what the holder stores if it passes. Order as in step.
    pub fn finish(mut self, share: &Share, keys: (&Keys, &Keys), reply: &[u8]) -> Result<Moved, Abort> {
        ct::wiped!(STACK, {
            let (Some(mut run), Some(masks)) = (self.run.take(), self.masks.take()) else {
                return Err(Abort::Order);
            };
            if !self.holds(share, keys) {
                return Err(Abort::Order);
            }
            let (names, p) = (Names { last: run.finish(reply)?, ..self.names }, &share.group.profile);
            let ((lanes, gamma), digest) = (kept(p, names.signers, share.me), Box::new([0; 64]));
            let mut out =
                Moved { names, lanes: vec![vec![0; PLACES[0]]; lanes], gamma: vec![0; gamma], digest };
            self.add(p, &masks, &run, &mut out);
            *out.digest = out.sealed(&self.bound);
            Ok(out)
        })
    }

    /// Writes the replies plus the signers' forms of the masks.
    fn add(&self, p: &Profile, masks: &Masks, run: &Run, out: &mut Moved) {
        for k in 0..p.n {
            let (from, shown) = (p.piece(0, k).0, run.public_residues(self.layout.key[k].1));
            put_lanes(&mut out.lanes, from, shown, &masks.long);
        }
        if let Some((_, shown)) = self.layout.gamma {
            for i in 0..out.gamma.len() {
                out.gamma[i] = large::add(masks.large[GAMMA + i] as u64, run.public_wide(shown)[i]);
            }
        }
    }
}

/// The coordinator's part. Messages come and go in the order of the holders.
pub struct Host {
    group: Group,
    names: Names,
    plan: Option<Plan>,
    relay: Option<Relay>,
}

impl Host {
    /// For a key, the signers and the name of the set-up of their family. Order unless the profile serves them.
    pub fn new(group: &Group, terms: &Terms, signers: Set, setup: &Digest) -> Result<Host, Abort> {
        Host::started(group, terms, Names { signers, setup: *setup, last: [0; 64] }, 0)
    }

    /// The same, with rules left out.
    #[cfg(feature = "lab")]
    pub fn without(group: &Group, terms: &Terms, names: Names, rules: u64) -> Result<Host, Abort> {
        Host::started(group, terms, names, rules)
    }

    fn started(group: &Group, terms: &Terms, names: Names, without: u64) -> Result<Host, Abort> {
        let plan = program(&group.profile, terms, names.signers, without)?.0;
        Ok(Host { group: group.clone(), names, plan: Some(plan), relay: None })
    }

    /// Takes the salts and gives the request for each holder, and then takes messages and gives replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(mut relay) = self.relay.take() else { return self.request(messages) };
        let out = relay.round(messages)?;
        self.relay = Some(relay);
        Ok(out)
    }

    fn request(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(plan) = self.plan.take() else { return Err(Abort::Order) };
        let n = self.group.profile.n;
        if messages.len() != n {
            return Err(Abort::Order);
        }
        let (salts, body) = (crate::keygen::salts(messages)?, body(self.names.signers, &self.names.setup));
        let (kid, setup, preparers) = (self.group.kid, self.group.setup, self.group.profile.all());
        let request = Request { kid, setup, preparers, outsiders: 0, body, salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); n])
    }

    /// After the replies to Verdict, the names of the move as the coordinator saw them. They are a claim only.
    pub fn names(&self) -> Option<Names> {
        match &self.relay {
            Some(relay) if relay.ended() => Some(Names { last: relay.digest(), ..self.names }),
            _ => None,
        }
    }
}
