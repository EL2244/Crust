//! Key generation: one batch of all holders on the engine. A party stores nothing before its own pass.
use crate::Abort;
use crate::key;
use crate::key::Group;
use crate::key::SLOTS;
use crate::key::STACK;
use crate::key::Share;
use crate::profile::Profile;
use mldsa::Poly;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::roots;
use seed_engine::run::Run;
use zeroize::Zeroize;

#[cfg(feature = "sealed")]
pub mod sealed;

/// Coefficients of s_1 and s_2.
const PLACES: usize = 2816;

/// The wires and public vectors of the program.
#[derive(Clone, Debug)]
pub struct Layout {
    /// The residues a, their kept squares and their opened cubes.
    pub trits: (Wire, Wire, Public),
    /// K_v and K'_v by slot, holder by holder.
    pub tags: Vec<(Wire, Vec<Wire>)>,
    /// <8 s_1, -16 s_2>.
    pub scaled: Wire,
    /// sigma_v, holder by holder.
    pub sigmas: Vec<Wire>,
    /// rho.
    pub rho: Public,
    /// A s_1 + s_2, and t.
    pub t: (Wire, Public),
}

/// The program. Order unless the profile is a row that fits the terms.
fn program(profile: &Profile, terms: &Terms) -> Result<(Plan, Layout), Abort> {
    if !profile.valid() || !profile.fits(terms) {
        return Err(Abort::Order);
    }
    let (all, narrow) = ((1 << terms.n) - 1, (1 << (terms.f + 1)) - 1);
    let (folds, words) = (terms.slots == 1, profile.words());
    #[cfg(feature = "sealed")]
    let (few, narrow) = (narrow, if profile.sealed { all } else { narrow });
    let mut p = Program::new(terms, Parties { preparers: all, outsiders: 0, wide: all, narrow, folds });
    #[cfg(feature = "sealed")]
    if profile.sealed {
        p.guard(all, false);
    }
    let a = p.source(Family::All, Ring::Residue, 2 * PLACES + roots::SPARES);
    let squares = p.keep(Form::product(a, a, None), all, 0);
    let cubes = p.open(Form::product(a, squares, None), all, 0);
    let (mut tags, mut sigmas) = (Vec::with_capacity(terms.n), Vec::with_capacity(terms.n));
    for v in 0..terms.n {
        let (tag, mut parts) = (p.source(Family::Known(v, 0), Ring::F, SLOTS), Vec::new());
        for s in 0..terms.slots {
            p.turn_to(s);
            parts.push(p.source(Family::Known(v, 0), Ring::K, words[s + 1] - words[s]));
        }
        tags.push((tag, parts));
    }
    p.turn_to(0);
    let scaled = p.given(Ring::F, SLOTS, 2, 0);
    for v in 0..terms.n {
        sigmas.push(p.keep(Form::product(tags[v].0, scaled, None), all, 0));
    }
    let bits = p.source(Family::All, Ring::Bit, 256);
    let rho = p.open(Form::linear(bits), narrow, 2);
    let side = p.given(Ring::Residue, 1536, 3, 0);
    #[cfg(feature = "sealed")]
    let narrow = few;
    let t = (side, p.open(Form::linear(side), narrow, 0));
    Ok((p.finish()?, Layout { trits: (a, squares, cubes), tags, scaled, sigmas, rho, t }))
}

/// What stands for kid in the salts and the request of a key generation.
fn stand_in(profile: &Profile, terms: &Terms) -> Digest {
    hash::digest("nunatak-cores/profile", &[&profile.encode(), &terms.encode()])
}

fn seed_of(words: &[u64]) -> [u8; 32] {
    let mut out = [0; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

/// The group that a finished run gives.
fn group(profile: &Profile, terms: &Terms, last: &Digest, rho: &[u64], t: &[u32]) -> Option<Group> {
    let (kid, mut polys) = (seed_engine::name::key_name(last), [[0; 256]; 6]);
    for i in 0..6 {
        polys[i].copy_from_slice(&t[256 * i..256 * (i + 1)]);
    }
    Group::new(profile, &terms.holders, &kid, &seed_of(rho), &polys)
}

/// A holder's state in a key generation. Each error ends it for good.
pub struct Keygen {
    profile: Profile,
    terms: Terms,
    me: usize,
    setup: Box<Digest>,
    layout: Layout,
    /// The salt and the plan, until the request comes.
    waiting: Option<(Salt, Plan)>,
    run: Option<Run>,
    fresh: Box<[u8; 32]>,
    /// The points of s_1 and s_2, as transforms.
    s1: Vec<Poly>,
    s2: Vec<Poly>,
    #[cfg(feature = "lab")]
    without: u64,
}

impl Drop for Keygen {
    fn drop(&mut self) {
        self.fresh.zeroize();
        self.setup.zeroize();
        self.s1.zeroize();
        self.s2.zeroize();
    }
}

impl Keygen {
    /// Starts on the caller's profile and a stored set-up, and gives the salt. The first 64 fresh bytes give the salt,
    /// and the others serve the key that only this holder has. From its own record the caller gives the public key of
    /// the dealer that it trusts, or none for a run, and the holders' ML-KEM keys. Order on keys of another origin or
    /// of other holders.
    pub fn new(
        profile: &Profile,
        (keys, dealer, kems): (&Keys, Option<&[u8]>, &[Vec<u8>]),
        fresh: &[u8; 96],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !key::recorded(keys, dealer, kems) | keys.sealed() | !keys.family().is_empty() {
                return Err(Abort::Order);
            }
            let ((plan, layout), mut bytes) = (program(profile, &keys.terms)?, [0; 64]);
            #[cfg(feature = "sealed")]
            if profile.sealed {
                return Err(Abort::Order);
            }
            bytes.copy_from_slice(&fresh[..64]);
            let salt = Salt::draw(keys, &stand_in(profile, &keys.terms), &bytes);
            let out = salt.bytes().to_vec();
            let mut party = Keygen {
                profile: *profile,
                terms: keys.terms,
                me: keys.me,
                setup: Box::new(*keys.digest()),
                layout,
                waiting: Some((salt, plan)),
                run: None,
                fresh: Box::new([0; 32]),
                s1: vec![[0; 256]; 5],
                s2: vec![[0; 256]; 6],
                #[cfg(feature = "lab")]
                without: 0,
            };
            party.fresh.copy_from_slice(&fresh[64..]);
            Ok((party, out))
        })
    }

    /// Takes the request, and then each reply but the last, and gives the next message. Order on other keys than those
    /// of new.
    pub fn step(&mut self, keys: &Keys, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = match self.waiting.take() {
                _ if !hash::same(&keys.digest()[..], &self.setup[..]) => Err(Abort::Order),
                Some((salt, plan)) => self.join(keys, salt, plan, incoming),
                None => self.round(keys, incoming),
            };
            if out.is_err() {
                self.run = None;
            }
            out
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
        if run.done() == 2 {
            self.parts(&mut run)?;
        } else if run.done() == 3 {
            self.side(&mut run)?;
        }
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }

    /// After the cubes: coefficient i of (s_1, s_2) is trit i plus three times trit 2,816 + i.
    fn parts(&mut self, run: &mut Run) -> Result<(), Abort> {
        let (a, squares, cubes) = self.layout.trits;
        let trits =
            roots::trits(run.residues(a), run.residues(squares), run.public_residues(cubes), 2 * PLACES)?;
        for i in 0..PLACES {
            let x = ring::add(trits[i], ring::mul(3, trits[PLACES + i]));
            if i < 1280 {
                self.s1[i / 256][i % 256] = x;
            } else {
                self.s2[i / 256 - 5][i % 256] = x;
            }
        }
        ring::vector_ntt(&mut self.s1, 5);
        ring::vector_ntt(&mut self.s2, 6);
        run.give_f(self.layout.scaled, key::scaled(&self.s1, &self.s2));
        Ok(())
    }

    /// After rho: the points of A s_1 + s_2. Test if ExpandA runs out of bytes.
    fn side(&self, run: &mut Run) -> Result<(), Abort> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &seed_of(run.public_bits(self.layout.rho)));
        if !whole {
            return Err(Abort::Test);
        }
        let (mut t, mut points) = ([[0; 256]; 6], Vec::with_capacity(1536));
        a.times_ntt(&self.s1, &mut t);
        for i in 0..6 {
            ring::add_assign(&mut t[i], &self.s2[i]);
            ring::intt(&mut t[i]);
            points.extend_from_slice(&t[i]);
        }
        t.zeroize();
        run.give_residues(self.layout.t.0, points);
        Ok(())
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.run {
            Some(run) => run.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes the reply to Verdict, and gives the share if this holder passes.
    pub fn finish(mut self, reply: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let mut run = self.run.take().ok_or(Abort::Order)?;
            let last = run.finish(reply)?;
            let (l, n, words) = (&self.layout, self.terms.n, self.profile.words()[self.terms.slots]);
            let (rho, t) = (run.public_bits(l.rho), run.public_residues(l.t.1));
            let mut share = Share {
                group: group(&self.profile, &self.terms, &last, rho, t).ok_or(Abort::Test)?,
                me: self.me,
                s1: self.s1.to_vec(),
                s2: self.s2.to_vec(),
                tag: run.known_f(l.tags[self.me].0).to_vec(),
                bit_tag: Vec::with_capacity(words),
                tags: Vec::with_capacity(n * SLOTS),
                bit_tags: Vec::with_capacity(n * words),
                sigmas: Vec::with_capacity(n * SLOTS),
                own: Box::new([0; 32]),
                origin: Origin::Run,
                setup: Box::new([0; 64]),
            };
            for v in 0..n {
                share.tags.extend_from_slice(run.f(l.tags[v].0));
                for s in 0..self.terms.slots {
                    share.bit_tags.extend_from_slice(run.k(l.tags[v].1[s]));
                    share.bit_tag.extend_from_slice(run.known_k(l.tags[v].1[s]));
                }
                share.sigmas.extend_from_slice(run.f(l.sigmas[v]));
            }
            let mut held = Vec::with_capacity(key::vector_bytes(&self.profile));
            share.put_vectors(&mut held);
            *share.own = key::own_key(&self.fresh, &share.group.kid, self.me, &held);
            held.zeroize();
            share.bind(Origin::Run, &self.setup[..]);
            Ok(share)
        })
    }

    /// Leaves out rules of the engine.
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
    layout: Layout,
    plan: Option<Plan>,
    relay: Option<Relay>,
}

impl Host {
    /// For a profile, and the terms and name of a set-up.
    pub fn new(profile: &Profile, terms: &Terms, setup: &Digest) -> Result<Host, Abort> {
        let (plan, layout) = program(profile, terms)?;
        Ok(Host { profile: *profile, terms: *terms, setup: *setup, layout, plan: Some(plan), relay: None })
    }

    /// Takes the salts and gives the request for each holder, and then takes messages and gives replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if let Some(relay) = &mut self.relay {
            let out = relay.round(messages);
            if out.is_err() {
                self.relay = None;
            }
            return out;
        }
        let (plan, n) = (self.plan.take().ok_or(Abort::Order)?, self.terms.n);
        if messages.len() != n {
            return Err(Abort::Order);
        }
        let (mut salts, mut good) = (vec![[0; 64]; n], true);
        for j in 0..n {
            good &= messages[j].len() == 64;
            if good {
                salts[j].copy_from_slice(&messages[j]);
            }
        }
        if !good {
            return Err(Abort::Malformed);
        }
        let (kid, setup) = (stand_in(&self.profile, &self.terms), self.setup);
        let request = Request { kid, setup, preparers: (1 << n) - 1, outsiders: 0, body: Vec::new(), salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); n])
    }

    /// After the replies to Verdict, the group as the coordinator saw it. Only a holder's share vouches for a key.
    pub fn group(&self) -> Option<Group> {
        match &self.relay {
            Some(relay) if relay.ended() => {
                let (rho, t) = (relay.public_bits(self.layout.rho), relay.public_residues(self.layout.t.1));
                group(&self.profile, &self.terms, &relay.digest(), rho, t)
            }
            _ => None,
        }
    }

    /// The plan and its layout, once the request is made.
    #[cfg(feature = "lab")]
    pub fn layout(&self) -> (&Plan, &Layout) {
        (self.relay.as_ref().expect("a request").plan(), &self.layout)
    }
}
