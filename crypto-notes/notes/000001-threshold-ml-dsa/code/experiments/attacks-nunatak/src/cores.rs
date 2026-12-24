//! Nunatak on cores: holders with their stores, recorded runs, and the steps of a coordinator that lies. A copy is a
//! new process on the same stores and the same bytes, which takes recorded replies.
use crate::ring::{SET, plus, polys};
use harness::seed::fixed;
use mldsa::{Poly, PublicKey, ring};
use nunatak_cores::batch::{Batch, Watch, summed};
use nunatak_cores::items::{Order, Seen};
use nunatak_cores::key::{Group, Share, slot};
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::layout::Layout;
use nunatak_cores::party::{NEXT, REPLY, START};
use nunatak_cores::profile::{G, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Abort, Approval, Party, import};
use rayon::prelude::*;
use seed_engine::fq::F;
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long, Origin, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Family, Parties, Plan, Program, Ring, Tie, members};
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::{rule, wire};

/// The messages or replies of each round, by party.
pub type Rounds = Vec<Vec<Vec<u8>>>;

/// The digest of the key that authenticates the links of the owner of an import.
pub const OWNER: Digest = [9; 64];

/// The key that authenticates the links of the dealer of a set-up.
pub const DEALER: &[u8] = &[5; 32];

/// A set of holders.
pub fn set(ids: &[usize]) -> u32 {
    ids.iter().fold(0, |s, j| s | 1 << j)
}

/// Keys as read again from their store.
pub fn again(keys: &Keys) -> Keys {
    Keys::decode(&keys.encode()).unwrap()
}

/// A recorded set-up on ML-KEM keys.
pub struct SetUp {
    /// The terms.
    pub terms: Terms,
    /// The lasting ML-KEM seeds.
    pub seeds: Vec<[u8; 64]>,
    /// The 64 bytes of each holder for this run.
    pub bytes: Vec<[u8; 64]>,
    /// The encapsulation keys.
    pub kems: Vec<Vec<u8>>,
    /// What the holders sent.
    pub sent: Rounds,
    /// What the coordinator replied.
    pub replies: Rounds,
    /// The stores.
    pub keys: Vec<Keys>,
    /// The public key of the dealer, if a dealer has replaced the stores.
    pub dealer: Option<&'static [u8]>,
}

impl SetUp {
    /// A run among the holders of these seeds, under the digest of their keys or under a given one.
    pub fn among(
        p: &Profile,
        seeds: Vec<[u8; 64]>,
        holders: Option<Digest>,
        label: &str,
    ) -> Result<SetUp, Abort> {
        let kems: Vec<_> = seeds.iter().map(setup::kem_key).collect();
        let holders = holders.unwrap_or(setup::holders(&kems).unwrap());
        let terms = Terms { n: p.n, f: p.f, holders, long: Long::Aes, slots: p.slots };
        let bytes: Vec<[u8; 64]> = (0..p.n).map(|j| fixed(&format!("{label}/set-up"), j as u64)).collect();
        let start = |j: usize| Setup::new(&terms, j, &kems, &seeds[j], &bytes[j]);
        let (mut states, mut now): (Vec<_>, Vec<_>) = (0..p.n).map(start).collect::<Result<_, _>>()?;
        let (mut sent, mut replies) = (Vec::new(), Vec::new());
        for round in 1..setup::ROUNDS {
            replies.push(setup::relay(&terms, round, &now)?);
            sent.push(now);
            let next = states.into_iter().zip(&replies[round - 1]).map(|(x, r)| x.step(r));
            (states, now) = next.collect::<Result<_, _>>()?;
        }
        replies.push(setup::relay(&terms, setup::ROUNDS, &now)?);
        sent.push(now);
        let ends = states.into_iter().zip(&replies[setup::ROUNDS - 1]).map(|(x, r)| x.finish(r));
        let keys = ends.collect::<Result<_, _>>()?;
        Ok(SetUp { terms, seeds, bytes, kems, sent, replies, keys, dealer: None })
    }

    /// An honest run among new holders.
    pub fn new(p: &Profile, label: &str) -> SetUp {
        let seeds = (0..p.n).map(|j| fixed(&format!("{label}/kem"), j as u64)).collect();
        SetUp::among(p, seeds, None, label).unwrap()
    }

    /// The same holders on dealt stores.
    pub fn dealt(self) -> SetUp {
        let Origin::Dealt(digest) = Origin::of(DEALER) else { unreachable!() };
        let keys = seed_engine::keys::deal(&self.terms, &digest, &fixed("dealer", 0)).unwrap();
        SetUp { keys, dealer: Some(DEALER), ..self }
    }

    /// The keys of j beside the record of this set-up.
    pub fn with(&self, j: usize) -> (&Keys, Option<&[u8]>, &[Vec<u8>]) {
        (&self.keys[j], self.dealer, &self.kems)
    }
}

/// A recorded key generation.
pub struct Generation {
    /// The profile.
    pub p: Profile,
    /// The rules of the engine that all holders leave out.
    pub without: u64,
    /// The 96 bytes of each holder.
    pub bytes: Vec<[u8; 96]>,
    /// The salts, Join, and round r at place r + 1.
    pub sent: Rounds,
    /// The request, the reply to Join, and the reply to round r at place r + 1.
    pub replies: Rounds,
    /// The shares.
    pub shares: Vec<Share>,
    /// The coordinator, with the public plan.
    pub host: Host,
    dealer: Option<&'static [u8]>,
    kems: Vec<Vec<u8>>,
}

impl Generation {
    /// An honest run.
    pub fn new(p: &Profile, up: &SetUp, label: &str) -> Generation {
        Generation::without(p, up, label, 0)
    }

    /// The same with some rules of the engine left out.
    pub fn without(p: &Profile, up: &SetUp, label: &str, without: u64) -> Generation {
        let (keys, dealer, kems) = (&up.keys, up.dealer, up.kems.clone());
        let bytes: Vec<[u8; 96]> = (0..p.n).map(|j| fixed(&format!("{label}/keygen"), j as u64)).collect();
        let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
        let start = |j: usize| Keygen::new(p, up.with(j), &bytes[j]);
        let (mut states, mut now): (Vec<_>, Vec<_>) = (0..p.n).map(|j| start(j).unwrap()).unzip();
        states.iter_mut().for_each(|x: &mut Keygen| x.leave_out(without));
        let (mut sent, mut replies) = (Vec::new(), Vec::new());
        loop {
            let r = host.round(&now).unwrap();
            sent.push(now);
            replies.push(r.clone());
            if states[0].waits_for_verdict() {
                let shares = states.into_iter().zip(&r).map(|(x, r)| x.finish(r).unwrap()).collect();
                return Generation { p: *p, without, bytes, sent, replies, shares, host, dealer, kems };
            }
            now = (0..p.n).map(|j| states[j].step(&keys[j], &r[j]).unwrap()).collect();
        }
    }

    /// The public key.
    pub fn pk(&self) -> &[u8] {
        self.shares[0].group().pk()
    }

    /// A new process of an honest holder on these keys and bytes. It takes the recorded replies up to place last,
    /// which change may alter, and gives its last message.
    pub fn replay(
        &self,
        keys: &Keys,
        bytes: &[u8; 96],
        last: usize,
        change: impl Fn(usize, &mut Vec<u8>),
    ) -> Result<Vec<u8>, Abort> {
        let (mut k, mut out) = Keygen::new(&self.p, (keys, self.dealer, &self.kems), bytes)?;
        k.leave_out(self.without);
        for step in 0..=last {
            let mut r = self.replies[step][keys.me].clone();
            change(step, &mut r);
            out = k.step(keys, &r)?;
        }
        Ok(out)
    }

    /// The adversary's own run of the recorded request on keys that it holds, after Join, with sources and masks
    /// drawn. It needs no salt, and forms the reply to Join from these keys.
    pub fn run_on(&self, keys: &Keys) -> Run {
        let request = Request::decode(&self.replies[0][0]).unwrap();
        let (salt, plan) = (Salt::draw(keys, &request.kid, &[1; 64]), self.host.layout().0.clone());
        let (mut run, _) = Run::start_without(keys, salt, &request, &[], plan, rule::OWN_SALT).unwrap();
        let join = run.kept().to_vec();
        run.take(keys, &join).unwrap();
        run.send(keys).unwrap();
        run
    }

    /// s1 from the residues under the trits and the recorded cubes.
    pub fn s1_from(&self, a: &[u32]) -> Option<Vec<u32>> {
        let (plan, l) = self.host.layout();
        let cubes = plan.place_of_public(l.trits.2);
        let reply = &self.replies[plan.round(cubes) + 1][0][plan.reply_at(cubes, 0)];
        let squares: Vec<u32> = a.iter().map(|&x| ring::mul(x, x)).collect();
        let trits = seed_engine::roots::trits(a, &squares, &residues(reply, a.len()), 5632).ok()?;
        Some((0..1280).map(|i| ring::add(trits[i], ring::mul(3, trits[2816 + i]))).collect())
    }
}

/// The stores of all holders of a key.
pub struct Holders {
    /// The profile.
    pub p: Profile,
    /// The terms.
    pub terms: Terms,
    /// The stored shares.
    pub shares: Vec<Vec<u8>>,
    /// The stored keys.
    pub keys: Vec<Vec<u8>>,
    /// The public group.
    pub group: Group,
}

/// The strings of an owner's split of a stock key for a set-up, with the public key.
pub fn strings(p: &Profile, up: &SetUp, label: &str) -> (Vec<u8>, Vec<Vec<u8>>) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &fixed(label, 1), &mut pk, &mut sk));
    let names = (&up.kems[..], &OWNER, &up.keys[0].name);
    let split = import::split(p, &up.terms, names, &import::keep(&sk), &fixed(label, 2));
    (pk, split.unwrap().iter().map(|s| s.to_vec()).collect())
}

/// A holder takes a string that came on the link of this owner.
pub fn take(
    p: &Profile,
    owner: &Digest,
    (up, j): (&SetUp, usize),
    pk: &[u8],
    string: &[u8],
) -> Result<Share, Abort> {
    import::take(p, (owner, &[]), up.with(j), pk, string, &fixed("own key", j as u64))
}

impl Holders {
    /// From shares and keys.
    pub fn of(shares: &[Share], keys: &[Keys]) -> Holders {
        Holders {
            p: shares[0].group().profile,
            terms: keys[0].terms,
            shares: shares.iter().map(|s| s.encode().to_vec()).collect(),
            keys: keys.iter().map(|k| k.encode().to_vec()).collect(),
            group: shares[0].group().clone(),
        }
    }

    /// A set-up and a key generation.
    pub fn generated(p: &Profile, label: &str) -> Holders {
        let up = SetUp::new(p, label);
        Holders::of(&Generation::new(p, &up, label).shares, &up.keys)
    }

    /// A set-up and an import.
    pub fn imported(p: &Profile, label: &str) -> Holders {
        Holders::imported_on(p, &SetUp::new(p, label), label)
    }

    /// An import on this set-up.
    pub fn imported_on(p: &Profile, up: &SetUp, label: &str) -> Holders {
        let (pk, strings) = strings(p, up, label);
        let taken = strings.iter().enumerate().map(|(j, s)| take(p, &OWNER, (up, j), &pk, s).unwrap());
        Holders::of(&taken.collect::<Vec<Share>>(), &up.keys)
    }

    /// The share of j.
    pub fn share(&self, j: usize) -> Share {
        Share::decode(&self.shares[j]).unwrap()
    }

    /// The keys of j.
    pub fn key(&self, j: usize) -> Keys {
        Keys::decode(&self.keys[j]).unwrap()
    }

    /// A new process of j.
    pub fn party(&self, j: usize) -> Result<Party, Abort> {
        Party::new(self.share(j), self.key(j))
    }

    /// The first 2f + 1 holders prepare, and the last f + 1 of them sign.
    pub fn signers(&self) -> Vec<usize> {
        (self.p.f..=2 * self.p.f).collect()
    }

    /// The request for a batch of new items, on the bytes of this label.
    pub fn ask(&self, attempts: usize, label: &str) -> Asked {
        let m = 2 * self.p.f + 1;
        let attempts = vec![vec![None; 1 + self.p.stages]; attempts];
        let order = Order { signers: set(&self.signers()), approvers: 0, attempts };
        self.ask_for(order, m, label)
    }

    /// The request for an order among the first m holders.
    pub fn ask_for(&self, order: Order, m: usize, label: &str) -> Asked {
        self.ask_among(order, (1 << m) - 1, label)
    }

    /// The request for an order among these preparers. Lists go by rank among them.
    pub fn ask_among(&self, order: Order, preparers: u32, label: &str) -> Asked {
        let all = members(preparers);
        let bytes: Vec<[u8; 64]> = all.iter().map(|&j| fixed(&format!("{label}/salt"), j as u64)).collect();
        let masks = all.iter().map(|&j| fixed(&format!("{label}/masks"), j as u64)).collect();
        let salt = |(&j, bytes)| Salt::draw(&self.key(j), &self.group.kid, bytes).bytes();
        let (kid, setup, salts) =
            (self.group.kid, self.key(0).name, all.iter().zip(&bytes).map(salt).collect());
        let request = Request { kid, setup, preparers, outsiders: 0, body: order.encode(), salts };
        let (layout, plan) = Layout::new(&self.p, &self.terms, preparers, &order).unwrap();
        Asked { order, request, bytes, masks, layout, plan }
    }

    /// An honest batch of new items in new processes, with its record.
    pub fn batch(&self, attempts: usize, label: &str) -> Result<(Record, Vec<Party>), Abort> {
        self.run(self.ask(attempts, label))
    }

    /// An honest batch on a request.
    pub fn run(&self, asked: Asked) -> Result<(Record, Vec<Party>), Abort> {
        let m = asked.bytes.len();
        let all = members(asked.request.preparers).into_iter().map(|j| self.party(j));
        let mut parties = all.collect::<Result<Vec<Party>, Abort>>()?;
        let mut watch = Watch::new(&self.group, &self.terms, &asked.request, &asked.order, &[], &[])?;
        let mut now = Vec::new();
        for j in 0..m {
            parties[j].salt(&asked.bytes[j], &[])?;
            now.push(parties[j].join(&asked.masks[j], &asked.request.encode())?);
        }
        let (mut sent, mut replies) = (Vec::new(), Vec::new());
        loop {
            let r = watch.round(&now)?;
            sent.push(now);
            replies.push(r.clone());
            if let Some(seen) = watch.seen(&self.group) {
                (0..m).try_for_each(|j| parties[j].verdict(&r[j]))?;
                return Ok((Record { asked, sent, replies, seen }, parties));
            }
            now = (0..m).map(|j| parties[j].step(&r[j])).collect::<Result<_, _>>()?;
        }
    }

    /// A new process of j on these bytes for salt and masks, which takes the recorded request and all replies.
    pub fn copy(&self, j: usize, r: &Record, salt: &[u8; 64], masks: &[u8; 48]) -> Result<Party, Abort> {
        let mut x = self.party(j)?;
        x.salt(salt, &[])?;
        x.join(masks, &r.asked.request.encode())?;
        let (last, rounds) = r.replies.split_last().unwrap();
        rounds.iter().try_for_each(|replies| x.step(&replies[j]).map(|_| ()))?;
        x.verdict(&last[j])?;
        Ok(x)
    }

    /// A process of j in the batch of a request, after Join.
    pub fn start(&self, j: usize, a: &Asked) -> (Batch, Vec<u8>) {
        let salt = Salt::draw(&self.key(j), &self.group.kid, &a.bytes[j]);
        Batch::start(&self.share(j), &self.key(j), salt, &a.request, &a.order, &[], &[], &a.masks[j]).unwrap()
    }

    /// A copy of j that takes the recorded replies before round last, which change may alter, and its message of
    /// this round. Through look a cheater reads its own state, and the judge any state.
    pub fn resume(
        &self,
        j: usize,
        r: &Record,
        last: usize,
        change: impl Fn(usize, &mut Vec<u8>),
        look: &mut dyn FnMut(&Run),
    ) -> Vec<u8> {
        let (share, keys, (mut b, mut out)) = (self.share(j), self.key(j), self.start(j, &r.asked));
        for round in 0..last {
            let mut reply = r.replies[round][j].clone();
            change(round, &mut reply);
            out = b.step_with(&share, &keys, &reply, &mut |_, _, run| look(run)).unwrap();
        }
        out
    }

    /// The public view of attempt k after a top.
    pub fn view(&self, seen: &Seen, k: usize, message: &[u8], top: &[u8]) -> View {
        let limits = Limits::new(&self.group);
        let mu = mldsa::hash::mu(self.group.tr(), b"", message).unwrap();
        let mut v = View::new(&limits, &seen.attempts[k].1, &mu);
        assert!(v.take(&limits, 0, top).unwrap());
        v
    }

    /// A reply to the block of stage s that passes its tests, whatever the signers sent.
    pub fn made_up(&self, v: &View, s: usize) -> Vec<u8> {
        let n = self.p.block();
        packed(
            &(s * n..(s + 1) * n).map(|l| ring::sub(8 * G as u32, v.low_part(l) as u32)).collect::<Vec<_>>(),
        )
    }

    /// A coordinator leads these signers up to the nonce, on their own top or a given one, and on made-up blocks. It
    /// gives the view and the messages of each step. Nothing is released.
    pub fn lead(
        &self,
        who: &mut [Party],
        seen: &Seen,
        k: usize,
        message: &[u8],
        top: Option<&[u8]>,
    ) -> Result<(View, Rounds), Abort> {
        let a = Approval::new(&self.group, b"", message).unwrap();
        let mut ask = |e: &[u8]| who.iter_mut().map(|x| x.sign(&a, e)).collect::<Result<Vec<_>, _>>();
        let mut steps = vec![ask(&entry(START, seen, k, &[]))?];
        let top = top.map_or_else(|| xor(&steps[0]), <[u8]>::to_vec);
        let v = self.view(seen, k, message, &top);
        steps.push(ask(&on(seen, k, &top))?);
        for s in 0..self.p.stages {
            steps.push(ask(&on(seen, k, &self.made_up(&v, s)))?);
        }
        Ok((v, steps))
    }

    /// A coordinator takes attempt k to its end on true replies, and gives the signature if all tests pass. It serves
    /// the rows whose release runs modulo a power of two.
    pub fn sign(&self, who: &mut [Party], seen: &Seen, k: usize, message: &[u8]) -> Option<Vec<u8>> {
        self.signed(who, seen, k, message).map(|x| x.0)
    }

    /// The same, with the public view of the run.
    pub fn signed(
        &self,
        who: &mut [Party],
        seen: &Seen,
        k: usize,
        message: &[u8],
    ) -> Option<(Vec<u8>, View)> {
        let (z, v) = self.released(who, seen, k, message)?;
        let w1: Vec<Poly> = v.w1.to_vec();
        let mut sig = vec![0; SET.sig_len()];
        let made = PublicKey::expand(SET, self.group.pk())?.assemble(&v.c_tilde, &z, &w1, &mut sig);
        (made && harness::stock::verifies(self.group.pk(), b"", message, &sig)).then_some((sig, v))
    }

    /// The first private sum toward the corrupt signer v after lead, with the pads of v taken off.
    pub fn toward(&self, v: usize, seen: &Seen, k: usize, message: &[u8], view: &View, steps: &Rounds) -> F {
        let message = hash::digest("nunatak-cores/message", &[&[0, 0], message]);
        let mut d = hash::digest("nunatak-cores/view", &[&seen.digest, &[k as u8], &message]);
        for reply in [view.top.clone()].into_iter().chain((0..self.p.stages).map(|s| self.made_up(view, s))) {
            d = hash::digest("nunatak-cores/reply", &[&d, &reply]);
        }
        let mut out = wire::take_f(&tags(steps.last().unwrap(), v - self.p.f)[..32]).unwrap();
        for l in self.signers().into_iter().filter(|&l| l != v) {
            let (mut layer, ends) = ([0; 32], [v as u8, v.min(l) as u8, v.max(l) as u8]);
            self.key(v).pair(l, "nunatak-cores/layer", &[&self.group.encode()], &mut layer);
            let pad = F::draw(&mut hash::prf(&layer, "nunatak-cores/tag", &[&self.group.kid, &d, &ends]));
            out = if v < l { out.plus(&pad) } else { out.minus(&pad) };
        }
        out
    }

    /// The points of the new nonces of a recorded batch, from the adversary's own run on keys that it holds, with a
    /// share of zeros.
    pub fn nonces_on(&self, keys: &Keys, r: &Record) -> Vec<u32> {
        let (share, a, mut out) = (zeros(&self.shares[0], keys), &r.asked, Vec::new());
        let salt = Salt::draw(keys, &self.group.kid, &[1; 64]);
        let begun =
            Batch::start_without(&share, keys, salt, &a.request, &a.order, &[], &[0; 48], rule::OWN_SALT);
        let mut look = |_, l: &Layout, run: &mut Run| {
            out = summed(run, &self.p, l.slots[0].nonces.as_ref().unwrap(), &l.slots[0].runs[0]).to_vec()
        };
        begun.unwrap().0.step_with(&share, keys, &r.replies[0][keys.me], &mut look).unwrap();
        out
    }
}

/// A share of zeros under the public group at the head of a stored share, bound to these keys. Anyone can write it.
pub fn zeros(stored: &[u8], keys: &Keys) -> Share {
    let mut b = stored.to_vec();
    b[nunatak_cores::key::GROUP_BYTES..].fill(0);
    b[nunatak_cores::key::GROUP_BYTES] = keys.me as u8;
    let mut share = Share::decode(&b).unwrap();
    share.forge(keys);
    share
}

/// A request with the bytes of its preparers and its public plan.
pub struct Asked {
    /// The order.
    pub order: Order,
    /// The request.
    pub request: Request,
    /// The 64 bytes of each salt.
    pub bytes: Vec<[u8; 64]>,
    /// The 48 bytes for the masks.
    pub masks: Vec<[u8; 48]>,
    /// The layout.
    pub layout: Layout,
    /// The plan.
    pub plan: Plan,
}

/// A recorded batch.
pub struct Record {
    /// The request.
    pub asked: Asked,
    /// Join, round r at place r, and Verdict.
    pub sent: Rounds,
    /// The replies to these.
    pub replies: Rounds,
    /// What the coordinator keeps.
    pub seen: Seen,
}

/// The handle of the vector of ties with number i in any plan.
pub fn tie(terms: &Terms, i: usize) -> Tie {
    let all = (1 << terms.n) - 1;
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true };
    let mut p = Program::new(terms, parties);
    let side = p.source(Family::All, Ring::Residue, 1);
    (0..=i).map(|_| p.tie(side)).last().unwrap()
}

/// An entry of the coordinator.
pub fn entry(kind: u8, seen: &Seen, k: usize, reply: &[u8]) -> Vec<u8> {
    [&[kind], &seen.digest[..8], &[k as u8], reply].concat()
}

/// A reply, and the call for the next step.
pub fn on(seen: &Seen, k: usize, reply: &[u8]) -> Vec<u8> {
    [entry(REPLY, seen, k, reply), entry(NEXT, seen, k, &[])].concat()
}

/// The sum of messages of bits.
pub fn xor(all: &[Vec<u8>]) -> Vec<u8> {
    (0..all[0].len()).map(|i| all.iter().fold(0, |s, m| s ^ m[i])).collect()
}

/// The residues at the head of a message.
pub fn residues(message: &[u8], count: usize) -> Vec<u32> {
    wire::take_residues(&message[..wire::bytes(count, 23)], count).unwrap()
}

/// The sum of the residues at the heads of messages.
pub fn sum(all: &[Vec<u8>], count: usize) -> Vec<u32> {
    all.iter().fold(vec![0; count], |s, m| plus(&s, &residues(m, count)))
}

/// Residues as bytes.
pub fn packed(values: &[u32]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_values(&mut out, values, 23);
    out
}

/// The two private sums toward signer number v, from the answers to the nonce.
pub fn tags(all: &[Vec<u8>], v: usize) -> Vec<u8> {
    let (mut x, mut y, mut out) = (F::ZERO, K::ZERO, Vec::new());
    for j in (0..all.len()).filter(|&j| j != v) {
        let part = &all[j][3680 + 64 * (v - usize::from(v > j))..];
        (x, y) = (x.plus(&wire::take_f(&part[..32]).unwrap()), y.plus(&K::decode(&part[32..])));
    }
    wire::put_f(&mut out, &x);
    y.encode(&mut out);
    out
}

/// The 256 values <a, b>_s of the specification, for five and six polynomials.
pub fn slots(a: &[u32], b: &[u32]) -> Vec<F> {
    let (mut a, mut b) = (polys(a), polys(b));
    a.iter_mut().chain(&mut b).for_each(ring::ntt);
    (0..256).map(|s| slot(&a, &b, s)).collect()
}

/// The solution over the field of q^11 elements of rows of n coefficients and a right side.
pub fn solve(mut m: Vec<Vec<F>>, n: usize) -> Option<Vec<F>> {
    for col in 0..n {
        let pivot = (col..m.len()).find(|&r| m[r][col] != F::ZERO)?;
        m.swap(col, pivot);
        let k = inverse(&m[col][col]);
        m[col][col..].iter_mut().for_each(|x| *x = x.times(&k));
        let (top, rest) = m.split_at_mut(col + 1);
        rest.par_iter_mut().for_each(|row| {
            let k = row[col];
            row[col..].iter_mut().zip(&top[col][col..]).for_each(|(x, y)| *x = x.minus(&y.times(&k)));
        });
    }
    let mut x = vec![F::ZERO; n];
    for r in (0..n).rev() {
        x[r] = m[r][n].minus(&F::dot(&m[r][r + 1..n], &x[r + 1..]));
    }
    Some(x)
}

/// How many of some runs end with the key, or the first refusal.
pub fn count(runs: &[String]) -> String {
    match runs.iter().find(|x| *x != "key" && *x != "no key") {
        Some(refusal) => refusal.clone(),
        None => format!("key in {} of {} runs", runs.iter().filter(|x| *x == "key").count(), runs.len()),
    }
}

/// The inverse in the field of q^11 elements: the product of the ten other conjugates, over the norm.
pub fn inverse(x: &F) -> F {
    let power = |b: &F| {
        let step = |r: F, bit: u32| if mldsa::Q >> bit & 1 == 1 { r.times(&r).times(b) } else { r.times(&r) };
        (0..23).rev().fold(F::embed(1), step)
    };
    let (mut conjugate, mut product) = (*x, F::embed(1));
    for _ in 0..10 {
        conjugate = power(&conjugate);
        product = product.times(&conjugate);
    }
    product.scale(seed_engine::fq::inverse(product.times(x).0[0]))
}

impl Holders {
    /// The steps of sign up to the release. It gives z with the public view, also if Verify would refuse, and None if
    /// the attempt ends earlier.
    pub fn released(
        &self,
        who: &mut [Party],
        seen: &Seen,
        k: usize,
        message: &[u8],
    ) -> Option<([Poly; 5], View)> {
        let (a, limits) = (Approval::new(&self.group, b"", message).unwrap(), Limits::new(&self.group));
        if seen.attempts[k].0 {
            return None;
        }
        let mut ask = |e: &dyn Fn(usize) -> Vec<u8>| -> Option<Vec<Vec<u8>>> {
            who.iter_mut().enumerate().map(|(i, x)| x.sign(&a, &e(i)).ok()).collect()
        };
        let mut reply = xor(&ask(&|_| entry(START, seen, k, &[]))?);
        let mut v = self.view(seen, k, message, &reply);
        for s in 1..=self.p.stages {
            reply = packed(&sum(&ask(&|_| on(seen, k, &reply))?, self.p.block()));
            v.take(&limits, s, &reply).unwrap().then_some(())?;
        }
        let all = ask(&|_| on(seen, k, &reply))?;
        let reply = packed(&sum(&all, 1280));
        v.take(&limits, self.p.stages + 1, &reply).unwrap().then_some(())?;
        let last = ask(&|i| on(seen, k, &[reply.clone(), tags(&all, i)].concat()))?;
        let bits = self.p.release_bits().unwrap();
        let parts: Vec<_> = last.iter().map(|m| wire::take_values(m, 1280, bits).unwrap()).collect();
        let sums: Vec<u32> =
            (0..1280).map(|l| parts.iter().map(|x| x[l]).sum::<u32>() & ((1 << bits) - 1)).collect();
        let g = &seen.g.iter().find(|x| x.0 == k * (1 + self.p.stages)).unwrap().1;
        Some((v.response(&limits, g, &sums)?, v))
    }
}
