//! Key generation: one batch of all holders on the engine. A party stores nothing before its own pass.
mod compare;
mod program;

use crate::Abort;
use crate::deposits::GAMMA;
use crate::key::CAPS;
use crate::key::Group;
use crate::key::STACK;
use crate::key::Share;
use crate::key::WORDS;
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::rule;
use compare::Nodes;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use nunatak_cores::batch::Secret;
use nunatak_cores::key::SLOTS;
use nunatak_cores::key::recorded;
use nunatak_cores::key::slot;
use program::BITS;
use program::CANDIDATES;
use program::DIGITS;
#[cfg(not(feature = "lab"))]
use program::Layout;
use program::TOP;
use program::TOP_DIGITS;
use program::Trits;
use program::after;
use seed_engine::fq::F;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::prime;
use seed_engine::prime::P;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::roots;
use seed_engine::run::Run;
use zeroize::Zeroize;
use zeroize::Zeroizing;

#[cfg(feature = "lab")]
pub use program::Layout;

/// What stands for kid in the salts and the request of a key generation.
fn stand_in(profile: &Profile, terms: &Terms) -> Digest {
    hash::digest("serac/profile", &[&profile.encode(), &terms.encode()])
}

fn seed_of(words: &[u64]) -> [u8; 32] {
    let mut out = [0; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

/// The group from the names of holders and set-up, the last digest, rho and t.
fn group(profile: &Profile, names: [&Digest; 3], rho: &[u64], t: &[u32]) -> Option<Group> {
    let (kid, mut polys) = (seed_engine::name::key_name(names[2]), [[0; 256]; 6]);
    polys.as_flattened_mut().copy_from_slice(t);
    Group::new(profile, [names[0], names[1], &kid], &seed_of(rho), &polys)
}

/// Step 5: for each coefficient, the integer in [-4, P - 4) in the class of the reply e.
fn lifted(run: &Run, places: &[(Wire, Public)]) -> Vec<i64> {
    let mut out = Vec::with_capacity(NONCE);
    for k in 0..places.len() {
        let e = run.public_wide(places[k].1);
        for i in 0..e.len() {
            out.push(unwrapped(e[i]));
        }
    }
    out
}

fn unwrapped(e: u64) -> i64 {
    if e < P - 4 { e as i64 } else { e as i64 - P as i64 }
}

/// Step 7: the number of the bit that is this digit of mask i, whose top is this candidate.
fn digit(i: usize, candidate: usize, at: usize) -> usize {
    let low = DIGITS - TOP_DIGITS;
    if at < low { TOP_DIGITS * CANDIDATES + low * i + at } else { TOP_DIGITS * candidate + at - low }
}

/// Step 8, for a reply D and a bound y: the numbers D + 1 and D - y with which the mask is compared, and whether D < y.
fn ends(d: u64, y: i64) -> [u64; 3] {
    [d + 1, prime::sub(d, y as u64), (d < y as u64) as u64]
}

/// The points of the residues and of their squares, and the cubes, of all runs modulo P.
fn runs_p(run: &Run, runs: &[Trits]) -> (Secret<u64>, Secret<u64>, Vec<u64>) {
    let room = 2 * NONCE + roots::SPARES;
    let (mut a, mut squares) = (Secret::new(Vec::with_capacity(room)), Secret::new(Vec::with_capacity(room)));
    let mut cubes = Vec::new();
    for k in 0..runs.len() {
        a.extend_from_slice(run.wide(runs[k].0));
        squares.extend_from_slice(run.wide(runs[k].1));
        cubes.extend_from_slice(run.public_wide(runs[k].2));
    }
    (a, squares, cubes)
}

/// The same modulo q.
fn runs_q(run: &Run, runs: &[Trits]) -> (Secret<u32>, Secret<u32>, Vec<u32>) {
    let room = 2 * CORE + roots::SPARES;
    let (mut a, mut squares) = (Secret::new(Vec::with_capacity(room)), Secret::new(Vec::with_capacity(room)));
    let mut cubes = Vec::new();
    for k in 0..runs.len() {
        a.extend_from_slice(run.residues(runs[k].0));
        squares.extend_from_slice(run.residues(runs[k].1));
        cubes.extend_from_slice(run.public_residues(runs[k].2));
    }
    (a, squares, cubes)
}

/// The sums modulo P on count lanes from lane at on.
fn added(a: &[u64], b: &[u64], at: usize, count: usize) -> Vec<u64> {
    let mut out = vec![0; count];
    for i in 0..count {
        out[i] = prime::add(a[at + i], b[at + i]);
    }
    out
}

/// The factor of all sigma_v, from the transform of s_2.
fn factor(s2: &[Poly]) -> Vec<F> {
    let mut out = Vec::with_capacity(SLOTS);
    for i in 0..SLOTS {
        out.push(slot(&[[0; 256]; 5], s2, i).scale(Q - 16));
    }
    out
}

/// The candidates whose reply is 1.
fn picked(under: &[u64]) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..CANDIDATES {
        if under[i] == 1 {
            out.push(i);
        }
    }
    out
}

/// Writes the digits of mask i twice, and adds the mask to a point.
fn masked(bits: &[u64], i: usize, candidate: usize, digits: &mut [u64], mut sum: u64) -> u64 {
    for at in 0..DIGITS {
        let bit = bits[digit(i, candidate, at)];
        digits[2 * i * DIGITS + at] = bit;
        digits[(2 * i + 1) * DIGITS + at] = bit;
        sum = prime::add(sum, prime::mul(bit, 1 << at));
    }
    sum
}

/// Step 8: gives b_1 and b_2, from the four roots.
fn inside(run: &mut Run, l: &Layout, below: &[u64]) {
    for i in 0..2 {
        let wraps = ends(run.public_wide(l.sums.1)[i], CAPS[i])[2];
        run.give_primes(l.inside[i], vec![prime::add(prime::sub(below[2 * i], below[2 * i + 1]), wraps)]);
    }
}

/// Gives a vector of residues in runs.
fn in_runs(run: &mut Run, runs: &[(Wire, Public)], values: &[u32]) {
    let mut at = 0;
    for k in 0..runs.len() {
        let count = run.plan().count(runs[k].0);
        run.give_residues(runs[k].0, values[at..at + count].to_vec());
        at += count;
    }
}

/// The replies to all runs of residues.
fn replies(run: &Run, runs: &[(Wire, Public)]) -> Vec<u32> {
    let mut out = Vec::with_capacity(CORE);
    for k in 0..runs.len() {
        out.extend_from_slice(run.public_residues(runs[k].1));
    }
    out
}

/// The planes of s_1 modulo 2^17 in one slot, from those of r.
fn moved(e: &[i64], r: &[u64]) -> Vec<u64> {
    let mut out = r.to_vec();
    for i in 0..out.len() {
        let value = if i < NONCE { e[i] as u64 } else { 0 };
        out[i] = value.wrapping_sub(out[i]) & gr::mask(17);
    }
    out
}

/// The same in all slots.
fn rings(run: &Run, l: &Layout) -> Vec<Vec<u64>> {
    let (e, mut out) = (lifted(run, &l.moves), Vec::new());
    for s in 0..l.mask.2.len() {
        out.push(moved(&e, run.wide(l.mask.2[s])));
    }
    out
}

/// The own tag keys, if there are any.
fn own_tag(run: &Run, l: &Layout, me: usize) -> (Vec<F>, Vec<K>) {
    if me < l.tags.len() {
        (run.known_f(l.tags[me].0).to_vec(), run.known_k(l.tags[me].1).to_vec())
    } else {
        (Vec::new(), Vec::new())
    }
}

/// The points of all tag keys, and of all sigma_v.
fn all_tags(run: &Run, l: &Layout) -> ((Vec<F>, Vec<K>), Vec<F>) {
    let n = l.tags.len();
    let (mut over_f, mut over_k) = (Vec::with_capacity(n * SLOTS), Vec::with_capacity(n * WORDS));
    let mut sigmas = Vec::with_capacity(n * SLOTS);
    for v in 0..n {
        over_f.extend_from_slice(run.f(l.tags[v].0));
        over_k.extend_from_slice(run.k(l.tags[v].1));
        sigmas.extend_from_slice(run.f(l.sigmas[v]));
    }
    ((over_f, over_k), sigmas)
}

/// A holder's state in a key generation. It must never be copied or restored, since a second run from one state shows
/// the key that the first has stored.
pub struct Keygen {
    profile: Profile,
    me: usize,
    setup: Digest,
    keys: Box<Digest>,
    layout: Layout,
    /// The salt and the plan, until the request comes.
    waiting: Option<(Salt, Plan)>,
    run: Option<Run>,
    fresh: Box<[u8; 32]>,
    /// The points of the bits modulo P, and of the comparisons in work.
    bits: Zeroizing<Vec<u64>>,
    nodes: Nodes,
    /// The points of s_1 and s_2 modulo q, as transforms.
    s1: Vec<Poly>,
    s2: Vec<Poly>,
    without: u64,
    /// Whether the run must end by finish_sealed.
    #[cfg(feature = "sealed")]
    shut: bool,
}

impl Drop for Keygen {
    fn drop(&mut self) {
        self.keys.zeroize();
        self.fresh.zeroize();
        self.s1.zeroize();
        self.s2.zeroize();
    }
}

impl Keygen {
    /// Starts on the caller's profile and a stored set-up, and gives the salt. It takes fresh bytes for the salt and for
    /// the key that only this holder has. From its own record the caller gives the public key of the dealer that it
    /// trusts, or none for a run, and the holders' ML-KEM keys. Order unless the profile is a row that fits the keys,
    /// and these have this origin and these holders.
    pub fn new(
        profile: &Profile,
        (keys, dealer, kems): (&Keys, Option<&[u8]>, &[Vec<u8>]),
        salt: &[u8; 64],
        own: &[u8; 32],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !recorded(keys, dealer, kems) | keys.sealed() | !keys.family().is_empty() {
                return Err(Abort::Order);
            }
            let (layout, plan) = Layout::new(profile, &keys.terms)?;
            let salt = Salt::draw(keys, &stand_in(profile, &keys.terms), salt);
            let out = salt.bytes().to_vec();
            #[cfg(feature = "sealed")]
            if profile.sealed {
                return Err(Abort::Order);
            }
            let party = Keygen {
                profile: *profile,
                me: keys.me,
                setup: keys.name,
                keys: Box::new(*keys.digest()),
                layout,
                waiting: Some((salt, plan)),
                run: None,
                fresh: Box::new(*own),
                bits: Zeroizing::new(Vec::new()),
                nodes: Nodes::default(),
                s1: vec![[0; 256]; 5],
                s2: vec![[0; 256]; 6],
                without: 0,
                #[cfg(feature = "sealed")]
                shut: false,
            };
            Ok((party, out))
        })
    }

    /// The same in the sealed form, where the 64 bytes need not be secret. finish_sealed ends the run. Order also on a
    /// plain profile, on plain keys, on keys of a family and on the keys of a dealer.
    #[cfg(feature = "sealed")]
    pub fn sealed(
        profile: &Profile,
        (keys, kems): (&mut Keys, &[Vec<u8>]),
        bytes: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !recorded(keys, None, kems) | !profile.sealed | !keys.family().is_empty() {
                return Err(Abort::Order);
            }
            let ((layout, plan), kid) = (Layout::new(profile, &keys.terms)?, stand_in(profile, &keys.terms));
            let salt = Salt::sealed(keys, &kid, &kid, bytes)?;
            let out = salt.bytes().to_vec();
            let party = Keygen {
                profile: *profile,
                me: keys.me,
                setup: keys.name,
                keys: Box::new(*keys.digest()),
                layout,
                waiting: Some((salt, plan)),
                run: None,
                fresh: Box::new([0; 32]),
                bits: Zeroizing::new(Vec::new()),
                nodes: Nodes::default(),
                s1: vec![[0; 256]; 5],
                s2: vec![[0; 256]; 6],
                without: 0,
                shut: true,
            };
            Ok((party, out))
        })
    }

    /// Takes the request, and then each reply but the last, and gives the next message. An error ends the run: Order
    /// if the keys are not those that new got, and Test at a failed public test, which one honest run in a hundred
    /// meets. The caller counts the run and starts again on new bytes.
    pub fn step(mut self, keys: &Keys, incoming: &[u8]) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !hash::same(&keys.digest()[..], &self.keys[..]) {
                return Err(Abort::Order);
            }
            let out = match self.waiting.take() {
                Some((salt, plan)) => self.join(keys, salt, plan, incoming)?,
                None => self.round(keys, incoming)?,
            };
            Ok((self, out))
        })
    }

    fn join(&mut self, keys: &Keys, salt: Salt, plan: Plan, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let request = Request::decode(incoming)?;
        if !request.body.is_empty() {
            return Err(Abort::Order);
        }
        #[cfg(feature = "lab")]
        let (run, out) = Run::start_without(keys, salt, &request, &[], plan, self.without)?;
        #[cfg(not(feature = "lab"))]
        let (run, out) = Run::start(keys, salt, &request, &[], plan)?;
        self.run = Some(run);
        Ok(out)
    }

    fn round(&mut self, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut run = self.run.take().ok_or(Abort::Order)?;
        run.take(keys, reply)?;
        self.work(&mut run)?;
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }

    fn work(&mut self, run: &mut Run) -> Result<(), Abort> {
        match run.done() {
            after::JOIN => {
                run.give_primes(self.layout.zeros[0], vec![0; GAMMA]);
                run.give_primes(self.layout.zeros[1], vec![0; 1]);
            }
            after::SQUARES => self.candidates(run)?,
            after::CUBES => {
                self.first_part(run)?;
                self.second_part(run)?;
            }
            after::MOVE => self.other_forms(run),
            after::UNDER => self.masks(run)?,
            after::SUMS => self.compare_masks(run),
            after::TEST => self.key_test(run)?,
            after::RHO => self.public_key(run)?,
            _ => {}
        }
        self.climb(run);
        Ok(())
    }

    /// One level of the tree in work, and what its roots give.
    fn climb(&mut self, run: &mut Run) {
        if run.done() < after::SUMS {
            if self.nodes.step(&self.layout.trees[0], run) {
                run.give_primes(self.layout.under.0, self.nodes.roots().to_vec());
            }
        } else if self.nodes.step(&self.layout.trees[1], run) {
            inside(run, &self.layout, self.nodes.roots());
        }
    }

    /// Steps 3 and 7: the bits, and the leaves for the candidates.
    fn candidates(&mut self, run: &Run) -> Result<(), Abort> {
        let (a, squares) = self.layout.bits;
        self.bits = roots::wide::bits(run.wide(a), run.public_wide(squares), BITS)?;
        self.nodes = Nodes::leaves(&self.bits[..TOP_DIGITS * CANDIDATES], &[TOP; CANDIDATES]);
        Ok(())
    }

    /// Steps 1 and 5: s_1 modulo P, and s_1 + r.
    fn first_part(&self, run: &mut Run) -> Result<(), Abort> {
        let (l, (a, squares, cubes)) = (&self.layout, runs_p(run, &self.layout.trits_p));
        let (trits, mut s) = (roots::wide::trits(&a, &squares, &cubes, 2 * NONCE)?, vec![0; NONCE]);
        for i in 0..NONCE {
            s[i] = prime::add(trits[i], prime::mul(3, trits[NONCE + i]));
        }
        run.give_primes(l.s1, s);
        let mut at = 0;
        for k in 0..l.moves.len() {
            let sum = added(run.wide(l.s1), run.wide(l.mask.0), at, run.plan().count(l.moves[k].0));
            at += sum.len();
            run.give_primes(l.moves[k].0, sum);
        }
        Ok(())
    }

    /// Step 2: s_2, and the factor of all sigma_v.
    fn second_part(&mut self, run: &mut Run) -> Result<(), Abort> {
        let (a, squares, cubes) = runs_q(run, &self.layout.trits_q);
        let trits = roots::trits(&a, &squares, &cubes, 2 * CORE)?;
        for i in 0..CORE {
            self.s2[i / 256][i % 256] = ring::add(trits[i], ring::mul(3, trits[CORE + i]));
        }
        ring::vector_ntt(&mut self.s2, 6);
        if let Some(wire) = self.layout.factor {
            run.give_f(wire, factor(&self.s2));
        }
        Ok(())
    }

    /// Steps 5 and 6: s_1 modulo q, and Gamma without its first value.
    fn other_forms(&mut self, run: &mut Run) {
        let (l, mut rest) = (&self.layout, vec![0; 256]);
        let e = lifted(run, &l.moves);
        for i in 0..NONCE {
            self.s1[i / 256][i % 256] =
                ring::sub(e[i].rem_euclid(Q as i64) as u32, run.residues(l.mask.1)[i]);
        }
        ring::vector_ntt(&mut self.s1, 5);
        rest[..GAMMA - 1].copy_from_slice(&run.wide(l.gamma)[1..]);
        run.give_primes(l.squares.0, rest);
    }

    /// Step 7: both masks and Y_i + R_i. It keeps the digits of each mask twice, once for each comparison.
    fn masks(&mut self, run: &mut Run) -> Result<(), Abort> {
        let (l, tops) = (&self.layout, picked(run.public_wide(self.layout.under.1)));
        if tops.len() < 2 {
            return Err(Abort::Test);
        }
        let mut digits = Zeroizing::new(vec![0; 4 * DIGITS]);
        let first = masked(&self.bits, 0, tops[0], &mut digits, run.wide(l.gamma)[0]);
        let second = masked(&self.bits, 1, tops[1], &mut digits, run.wide(l.squares.1)[0]);
        run.give_primes(l.sums.0, vec![first, second]);
        self.bits = digits;
        Ok(())
    }

    /// Step 8: the leaves for the masks.
    fn compare_masks(&mut self, run: &Run) {
        let (d, mut bounds) = (run.public_wide(self.layout.sums.1), [0; 4]);
        for i in 0..2 {
            bounds[2 * i..2 * i + 2].copy_from_slice(&ends(d[i], CAPS[i])[..2]);
        }
        self.nodes = Nodes::leaves(&self.bits, &bounds);
        self.bits.zeroize();
    }

    /// Step 8: Test unless the key passes. Only tests leave this rule out.
    fn key_test(&self, run: &Run) -> Result<(), Abort> {
        let off = cfg!(feature = "lab") && self.without & rule::KEY_TEST != 0;
        if run.public_wide(self.layout.passes)[0] == 1 || off { Ok(()) } else { Err(Abort::Test) }
    }

    /// Steps 9 and 10: the points of A s_1 + s_2. Test if ExpandA runs out of bytes.
    fn public_key(&self, run: &mut Run) -> Result<(), Abort> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &seed_of(run.public_bits(self.layout.rho)));
        if !whole {
            return Err(Abort::Test);
        }
        let mut t = [[0; 256]; 6];
        a.times_ntt(&self.s1, &mut t);
        for i in 0..6 {
            ring::add_assign(&mut t[i], &self.s2[i]);
            ring::intt(&mut t[i]);
        }
        in_runs(run, &self.layout.t, t.as_flattened());
        t.zeroize();
        Ok(())
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.run {
            Some(run) => run.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes the reply to Verdict, and gives the share if this holder passes. The share has admitted the keys of the run.
    pub fn finish(mut self, reply: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "sealed")]
            if self.shut {
                return Err(Abort::Order);
            }
            let mut run = self.run.take().ok_or(Abort::Order)?;
            let last = run.finish(reply)?;
            let (l, names) = (&self.layout, [&run.plan().terms().holders, &self.setup, &last]);
            let made = group(&self.profile, names, run.public_bits(l.rho), &replies(&run, &l.t));
            let (group, (tags, sigmas)) = (made.ok_or(Abort::Test)?, all_tags(&run, l));
            let mut share = Share {
                group,
                me: self.me,
                own: Box::new([0; 32]),
                s1: self.s1.to_vec(),
                s2: self.s2.to_vec(),
                ring: rings(&run, l),
                gamma: run.wide(l.gamma).to_vec(),
                tag: own_tag(&run, l, self.me),
                tags,
                sigmas,
                origin: Origin::Run,
                keys: Box::new([0; 64]),
            };
            share.draw_own(&self.fresh);
            share.bind(Origin::Run, &self.keys[..]);
            Ok(share)
        })
    }

    /// The same in the sealed form, where the own key comes from the keys. Order on other keys than sealed got and on a
    /// plain profile, and Used if kid is among the names that the process holds or has held.
    #[cfg(feature = "sealed")]
    pub fn finish_sealed(mut self, keys: &Keys, held: &[Digest], reply: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let stored = keys.digest();
            if !self.shut || !hash::same(&stored[..], &self.keys[..]) {
                return Err(Abort::Order);
            }
            self.shut = false;
            let mut share = self.finish(reply)?;
            if held.contains(&share.group.kid) {
                return Err(Abort::Used);
            }
            share.derive_own(keys);
            share.bind(Origin::Run, &stored[..]);
            Ok(share)
        })
    }

    /// Leaves out rules of the engine, or the key test.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }
}

/// The coordinator's part. Messages come and go in the order of the holders.
pub struct Host {
    profile: Profile,
    terms: Terms,
    setup: Digest,
    #[cfg(feature = "lab")]
    layout: Layout,
    plan: Option<Plan>,
    relay: Option<Relay>,
}

impl Host {
    /// For a profile, and the terms and name of a set-up.
    pub fn new(profile: &Profile, terms: &Terms, setup: &Digest) -> Result<Host, Abort> {
        let made = Layout::new(profile, terms)?;
        Ok(Host {
            profile: *profile,
            terms: *terms,
            setup: *setup,
            #[cfg(feature = "lab")]
            layout: made.0,
            plan: Some(made.1),
            relay: None,
        })
    }

    /// Takes the salts and gives the request for each holder, and then takes messages and gives replies. Order on another
    /// number of messages.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if let Some(relay) = &mut self.relay {
            return relay.round(messages);
        }
        let (plan, n) = (self.plan.take().ok_or(Abort::Order)?, self.terms.n);
        let mut salts = vec![[0; 64]; n];
        if messages.len() != n {
            return Err(Abort::Order);
        }
        for j in 0..n {
            if messages[j].len() != 64 {
                return Err(Abort::Malformed);
            }
            salts[j].copy_from_slice(&messages[j]);
        }
        let (kid, setup) = (stand_in(&self.profile, &self.terms), self.setup);
        let request = Request { kid, setup, preparers: (1 << n) - 1, outsiders: 0, body: Vec::new(), salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); n])
    }

    /// After the replies to Verdict, the group as the coordinator saw it, which nobody vouches for.
    #[cfg(feature = "lab")]
    pub fn group(&self) -> Option<Group> {
        match &self.relay {
            Some(relay) if relay.ended() => {
                let mut t = Vec::new();
                for k in 0..self.layout.t.len() {
                    t.extend_from_slice(relay.public_residues(self.layout.t[k].1));
                }
                let names = [&self.terms.holders, &self.setup, &relay.digest()];
                group(&self.profile, names, relay.public_bits(self.layout.rho), &t)
            }
            _ => None,
        }
    }

    /// The relay and the layout, once the request is made.
    #[cfg(feature = "lab")]
    pub fn layout(&self) -> (&Relay, &Layout) {
        (self.relay.as_ref().expect("a request"), &self.layout)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_lift_returns_each_sum_of_a_coefficient_and_a_mask() {
        for (s, r) in (-4..5).flat_map(|s| [0i64, 1, 3, 4, 5_200_300 * ((1 << 26) - 1)].map(|r| (s, r))) {
            assert_eq!(unwrapped((s + r).rem_euclid(P as i64) as u64), s + r);
        }
    }

    #[test]
    fn the_arc_holds_the_mask_exactly_if_the_value_is_in_bounds() {
        for (cap, y) in
            CAPS.into_iter().flat_map(|c| [0, 1, c - 1, c, c + 1, 127 * 20480 * 20480].map(|y| (c, y as u64)))
        {
            for r in [
                0,
                1,
                cap as u64 - 1,
                cap as u64,
                (TOP << 40) - 1,
                P - y - 1,
                P - y,
                P - y + cap as u64,
                P - 1,
            ] {
                let [a, b, wraps] = ends((y + r % P) % P, cap);
                assert_eq!((r % P < a) as u64 + wraps - (r % P < b) as u64, (y <= cap as u64) as u64);
            }
        }
    }

    #[test]
    fn the_masks_take_the_bits_of_step_seven() {
        let mask = |i, candidate| (0..DIGITS).map(|at| digit(i, candidate, at)).collect::<Vec<_>>();
        assert_eq!(mask(0, 3), (108..148).chain(27..36).collect::<Vec<_>>());
        assert_eq!(mask(1, 11), (148..188).chain(99..108).collect::<Vec<_>>());
    }
}
