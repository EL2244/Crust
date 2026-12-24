//! The steps of the coordinator. It holds no secret, and keeps the sums of the deposits. Lists of replies follow
//! places, so the signers come first.
use super::Call;
use super::Proof;
use super::Shape;
use super::Sizes;
use super::View;
use super::binary::Big;
use super::blocks::seconds;
use super::fold;
use super::fold::Basis;
use super::powers;
use super::values;
use crate::coordinator::add_cells;
use crate::coordinator::add_response;
use crate::coordinator::add_scores;
use crate::coordinator::coefficients;
use crate::coordinator::joined;
use crate::coordinator::lengths;
use crate::coordinator::scores_of;
use crate::key::Group;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::Abort;
use pingo::engine::Coins;
use pingo::engine::Relay;
use pingo::engine::Replies;
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::latent;
use pingo::names;
use pingo::names::CELL_BYTES;
use pingo::names::HASH;
use pingo::names::SD;
use pingo::params::Derived;
use pingo::params::FORMAT;
use pingo::params::KAPPA;
use pingo::params::Q;
use pingo::steer;
use pingo::steer::Pick;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;

/// The coordinator of one pool.
pub struct Coordinator {
    group: Arc<Group>,
    order: Vec<usize>,
    request: Vec<u8>,
    z: Sizes,
    basis: Basis,
    pid: Digest,
    round: usize,
    relay: Option<Relay>,
    coins: Coins,
    roots: Vec<super::Roots>,
    lst: Digest,
    tr: Digest,
    /// The sums of the deposits: for 1, each kappa and each series modulo P, and for 1, each series and each attempt
    /// in L.
    one: Fe,
    kappa: Vec<Fe>,
    prime: Vec<Fe>,
    binary: Vec<Big>,
    #[cfg(feature = "lab")]
    off: u64,
    #[cfg(feature = "lab")]
    told: (Fe, Fe),
}

/// A committed block.
pub struct Committed {
    pid: Digest,
    b: usize,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

/// A block on a message.
pub struct Session {
    block: Committed,
    mu: Digest,
    ct: Digest,
    sds: Vec<[u8; SD]>,
    /// The pick, the call, and the bytes that name it.
    call: Option<(Pick, Call, Vec<u8>)>,
    proofs: Vec<Proof>,
    first: Digest,
    coin: Fe,
    second: Vec<Vec<Fe>>,
    view: Digest,
    weights: Vec<Fe>,
}

/// What follows a round of the engines, with one message for each place.
pub enum After {
    /// One more round.
    Engines(Vec<Vec<u8>>),
    /// Roots.
    Roots(Vec<Vec<u8>>),
}

/// For each signer a head, then the replies of the other signers.
fn others(head: &[u8], replies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(replies.len());
    for p in 0..replies.len() {
        out.push(without(head, replies, p));
    }
    out
}

/// The same for one signer.
fn without(head: &[u8], replies: &[Vec<u8>], p: usize) -> Vec<u8> {
    let mut out = head.to_vec();
    for a in 0..replies.len() {
        if p != a {
            out.extend_from_slice(&replies[a]);
        }
    }
    out
}

/// A number in two bytes, then a string.
fn after(x: usize, bytes: &[u8]) -> Vec<u8> {
    let mut out = number(x).to_vec();
    out.extend_from_slice(bytes);
    out
}

/// Adds as many values of each field as its slice holds. Those modulo P come first in the bytes.
fn add(r: &mut Reader, prime: &mut [Fe], binary: &mut [Big]) -> Result<(), Abort> {
    let values = values::read(r.take(32 * prime.len())?, prime.len())?;
    let twins = r.take(32 * binary.len())?;
    add_both(&values, twins, prime, binary);
    Ok(())
}

fn add_both(values: &[Fe], twins: &[u8], prime: &mut [Fe], binary: &mut [Big]) {
    for x in 0..prime.len() {
        prime[x] = prime[x] + values[x];
    }
    for x in 0..binary.len() {
        binary[x] = binary[x].plus(&Big::decode(&twins[32 * x..]));
    }
}

/// The same on each reply from its start.
fn add_each(replies: &[Vec<u8>], prime: &mut [Fe], binary: &mut [Big]) -> Result<(), Abort> {
    for a in 0..replies.len() {
        add(&mut Reader::new(&replies[a]), prime, binary)?;
    }
    Ok(())
}

/// The first bytes of each reply.
fn heads(replies: &[Vec<u8>], len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for p in 0..replies.len() {
        out.push(replies[p][..len].to_vec());
    }
    out
}

/// Appends the messages of Roots as values.
fn read_roots(d: &Derived, z: &Sizes, replies: &[Vec<u8>], out: &mut Vec<super::Roots>) -> Result<(), Abort> {
    for a in 0..replies.len() {
        out.push(super::read_roots(d, z, &replies[a])?);
    }
    Ok(())
}

/// The same for proofs.
fn read_proofs(d: &Derived, z: &Sizes, replies: &[Vec<u8>], out: &mut Vec<Proof>) -> Result<(), Abort> {
    for a in 0..replies.len() {
        out.push(super::read_proof(d, z, &replies[a])?);
    }
    Ok(())
}

/// The sums of the deposits: once for the pool and for each series modulo P, and all in L.
struct Sums {
    pool: Vec<Fe>,
    prime: Vec<Fe>,
    binary: Vec<Big>,
}

/// Hands the tags of place p to the other signers.
fn tags(p: usize, r: &mut Reader, out: &mut [Vec<u8>]) -> Result<(), Abort> {
    for a in 0..out.len() {
        if a != p {
            out[a].extend_from_slice(r.take(32)?);
        }
    }
    Ok(())
}

/// Adds the deposits for the series s.
fn add_one(z: &Sizes, s: usize, r: &mut Reader, prime: &mut [Fe], binary: &mut [Big]) -> Result<(), Abort> {
    let (each, values) = (1 + z.signers, &mut prime[s * z.of_series()..(s + 1) * z.of_series()]);
    add(r, values, &mut binary[1 + s * each..1 + (s + 1) * each])
}

/// The same for each series.
fn add_series(z: &Sizes, r: &mut Reader, prime: &mut [Fe], binary: &mut [Big]) -> Result<(), Abort> {
    for s in 0..z.series {
        add_one(z, s, r, prime, binary)?;
    }
    Ok(())
}

/// Takes the reply of place p to Echo.
fn echo(z: &Sizes, p: usize, reply: &[u8], out: &mut [Vec<u8>], sums: &mut Sums) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    tags(p, &mut r, out)?;
    if p < z.signers {
        return Ok(());
    }
    add(&mut r, &mut sums.pool, &mut sums.binary[..1])?;
    add_series(z, &mut r, &mut sums.prime, &mut sums.binary)?;
    add(&mut r, &mut [], &mut sums.binary[1 + z.series * (1 + z.signers)..])
}

fn echoes(z: &Sizes, replies: &[Vec<u8>], out: &mut [Vec<u8>], sums: &mut Sums) -> Result<(), Abort> {
    for p in 0..replies.len() {
        echo(z, p, &replies[p], out, sums)?;
    }
    Ok(())
}

/// Adds one reply to Answer.
fn add_answer(reply: &[u8], keys: &mut [Fe], twins: &mut [Big], sum: &mut [Poly]) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    add(&mut r, keys, twins)?;
    add_response(&wire::unpack(r.take(names::RESPONSE)?, 23, 5 * 256)?, sum)
}

fn add_answers(
    replies: &[Vec<u8>],
    keys: &mut [Fe],
    twins: &mut [Big],
    sum: &mut [Poly],
) -> Result<(), Abort> {
    for a in 0..replies.len() {
        add_answer(&replies[a], keys, twins, sum)?;
    }
    Ok(())
}

/// The shift and matrix of each of these signers.
fn twists(tr: &Digest, call: &Call, signers: &[usize]) -> Vec<(u64, Vec<i32>)> {
    let mut out = Vec::with_capacity(signers.len());
    for a in 0..signers.len() {
        let twist = latent::twist(tr, call.b, call.k, signers[a]);
        out.push((twist.shift, twist.matrix()));
    }
    out
}

impl Coordinator {
    /// A pool for holders and signers, each rising, with the request of Name.
    pub fn new(
        group: Arc<Group>,
        set: &[usize],
        signers: &[usize],
        shape: Shape,
    ) -> Result<(Coordinator, Vec<u8>), Abort> {
        if group.plan.forms() & if shape.coin { 2 } else { 1 } == 0 || !shape.fine() {
            return Err(Abort::Refused);
        }
        let (order, request) = (group.places(set, signers)?, super::request(set, signers, shape));
        let c = Coordinator {
            z: Sizes::new(&group.d, shape),
            basis: Basis::new(shape.coin),
            request: request.clone(),
            pid: [0; 64],
            round: 1,
            relay: None,
            coins: Coins { masked: Vec::new(), digest: [0; 64] },
            roots: Vec::new(),
            lst: [0; 64],
            tr: [0; 64],
            one: Fe::ZERO,
            kappa: Vec::new(),
            prime: Vec::new(),
            binary: Vec::new(),
            #[cfg(feature = "lab")]
            off: 0,
            #[cfg(feature = "lab")]
            told: (Fe::ONE, Fe::ZERO),
            group,
            order,
        };
        Ok((c, request))
    }

    /// The holders by place.
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    /// Takes the fresh bytes, and gives their list for all.
    pub fn named(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.z.holders, 32)?;
        let list = joined(replies);
        self.pid = names::pool(&self.group.kid, &self.request, &list);
        self.relay = Some(Relay::new(&self.group.d, &self.pid, self.z.layout()));
        Ok(list)
    }

    /// Takes the messages of a round of the engines.
    pub fn engines(&mut self, replies: &[Vec<u8>]) -> Result<After, Abort> {
        let (d, z, r) = (&self.group.d, &self.z, self.round);
        let last = z.rounds(d);
        if self.relay.is_none() || r > last {
            return Err(Abort::Refused);
        }
        let (first, second) = (z.of_coins(d, r).0, z.of_powers(r).0);
        lengths(replies, z.holders, first + second)?;
        let mut out = self.coins_round(replies, first)?;
        self.powers_round(replies, first, second, &mut out)?;
        self.round += 1;
        Ok(if r == last { After::Roots(out) } else { After::Engines(out) })
    }

    /// The replies of the engine for coins on the first bytes of each message, or empty ones after its last round.
    fn coins_round(&mut self, replies: &[Vec<u8>], first: usize) -> Result<Vec<Vec<u8>>, Abort> {
        if first == 0 {
            return Ok(vec![Vec::new(); self.z.holders]);
        }
        let Some(mut relay) = self.relay.take() else { return Err(Abort::Refused) };
        let next = relay.round(&heads(replies, first));
        self.relay = Some(relay);
        match next? {
            Replies::All(message) => Ok(vec![message; self.z.holders]),
            Replies::Last(messages, coins) => {
                self.coins = coins;
                Ok(messages)
            }
        }
    }

    /// Appends those of the engine for the powers, on the bytes that follow.
    fn powers_round(
        &self,
        replies: &[Vec<u8>],
        first: usize,
        second: usize,
        out: &mut [Vec<u8>],
    ) -> Result<(), Abort> {
        if second == 0 {
            return Ok(());
        }
        let more = powers::relay(self.z.holders, self.z.series, self.round, replies, first)?;
        for p in 0..self.z.holders {
            out[p].extend_from_slice(&more[p]);
        }
        Ok(())
    }

    /// Takes these masked coins in place of those of the engine.
    #[cfg(feature = "dealer")]
    pub fn deal(&mut self, masked: Vec<u16>) {
        self.coins.masked = masked;
    }

    /// Leaves these equations out, as the signers of a test do.
    #[cfg(feature = "lab")]
    pub fn without(&mut self, equations: u64) {
        self.off = equations;
    }

    /// Takes the messages of Roots from the signers. It gives each signer those of the others, and each helper the
    /// digest of all.
    pub fn rooted(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (d, z) = (&self.group.d, &self.z);
        if self.coins.masked.len() != z.layout().count() {
            return Err(Abort::Refused);
        }
        lengths(replies, z.signers, z.roots(d))?;
        self.roots.clear();
        read_roots(d, z, replies, &mut self.roots)?;
        let (digest, mut out) = (names::list(&self.pid, replies), others(&[], replies));
        self.lst = super::list(&self.pid, &digest);
        out.resize(z.holders, digest.to_vec());
        Ok(out)
    }

    /// Takes the points of the toss, and gives the coefficients for all.
    pub fn tossed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.z.holders, 32)?;
        let points = values::read(&joined(&replies[..self.z.signers]), self.z.signers)?;
        let out = values::write(&coefficients(&points));
        self.tr = names::turn(&self.lst, &self.coins, &out);
        Ok(out)
    }

    /// Takes tags and deposits. It keeps the sums of the deposits, and gives each signer the tags toward it.
    pub fn echoed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let z = &self.z;
        if replies.len() != z.holders || self.roots.len() != z.signers {
            return Err(Abort::Refused);
        }
        lengths(&replies[..z.signers], z.signers, 32 * (z.signers - 1))?;
        lengths(&replies[z.signers..], z.holders - z.signers, 32 * z.signers + z.deposits())?;
        let pool = vec![Fe::ZERO; 1 + KAPPA * z.signers];
        let prime = vec![Fe::ZERO; z.series * z.of_series()];
        let binary = vec![Big::ZERO; 1 + z.series * (1 + z.signers) + z.layout().count()];
        let (mut out, mut sums) = (vec![Vec::new(); z.signers], Sums { pool, prime, binary });
        echoes(z, replies, &mut out, &mut sums)?;
        (self.one, self.kappa) = (sums.pool[0], super::kappas(&self.roots, &sums.pool));
        (self.prime, self.binary) = (sums.prime, sums.binary);
        Ok(out)
    }

    /// The request of Commit.
    pub fn commit(&self, b: usize) -> Vec<u8> {
        number(b).to_vec()
    }

    /// Takes the commitments, and adds their padded cells.
    pub fn committed(&self, b: usize, replies: &[Vec<u8>]) -> Result<Committed, Abort> {
        let z = &self.z;
        if b >= z.layout().blocks || self.prime.is_empty() {
            return Err(Abort::Refused);
        }
        let count = z.attempts * names::CELLS;
        lengths(replies, z.signers, 64 + z.attempts * CELL_BYTES)?;
        let (mut cms, mut sum, mut padded) = (Vec::new(), vec![0u32; count], Vec::new());
        add_cells(replies, &mut cms, &mut sum)?;
        wire::pack(&sum, 10, &mut padded);
        Ok(Committed { pid: self.pid, b, cms, padded })
    }

    /// Refuses a block of another pool.
    fn owns(&self, block: &Committed) -> Result<(), Abort> {
        if block.pid == self.pid { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The request of Reveal on a message.
    pub fn reveal(&self, block: Committed, ctx: &[u8], msg: &[u8]) -> Result<(Session, Vec<u8>), Abort> {
        self.owns(&block)?;
        let mu = mldsa::hash::mu(&self.group.public.tr, ctx, msg).ok_or(Abort::Refused)?;
        let sum = names::sum(&self.pid, block.b, &block.padded);
        let ct = names::content(&self.tr, block.b, &mu, &block.cms, &sum);
        let mut out = after(block.b, &block.cms);
        out.extend_from_slice(&block.padded);
        let s = Session {
            block,
            mu,
            ct,
            sds: Vec::new(),
            call: None,
            proofs: Vec::new(),
            first: [0; 64],
            coin: Fe::ZERO,
            second: Vec::new(),
            view: [0; 64],
            weights: Vec::new(),
        };
        Ok((s, out))
    }

    /// Takes all sd, and gives the request of Score.
    pub fn revealed(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        lengths(replies, self.z.signers, SD)?;
        let all = joined(replies);
        s.sds = crate::session::arrays::<SD>(&mut Reader::new(&all), self.z.signers)?;
        Ok(after(s.block.b, &all))
    }

    /// Takes the scores, and calls the first attempt that passes from a number on: its number and the request of Prove.
    pub fn scored(
        &self,
        s: &mut Session,
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.owns(&s.block)?;
        let (z, b) = (&self.z, s.block.b);
        lengths(replies, z.signers, 2 * z.attempts)?;
        if s.sds.len() != z.signers {
            return Err(Abort::Refused);
        }
        let signers = &self.order[..z.signers];
        let cells = names::open(&self.pid, b, signers, &s.block.cms, &s.block.padded, &s.sds)?;
        let Some((k, pick, scores)) = self.first_pick(b, &s.mu, &cells, replies, from)? else {
            return Ok(None);
        };
        let hash = Reader::new(&pick.c_tilde).array::<HASH>()?;
        let (mut named, mut out) = (after(k, &hash), after(b, &number(k)));
        add_scores(replies, k, &mut named);
        add_scores(replies, k, &mut out);
        let call = Call { b, k, ct: s.ct, hash, c: pick.c, scores };
        s.call = Some((pick, call, named));
        Ok(Some((k, out)))
    }

    /// The pick of attempt k, if these scores pass and the steering finds one.
    fn pick(
        &self,
        b: usize,
        mu: &Digest,
        cells: &[[u16; 256]],
        scores: &[u16],
        k: usize,
    ) -> Option<Box<Pick>> {
        let (g, z) = (&*self.group, &self.z);
        if names::passes(&g.d, self.coins.masked[b * z.attempts + k], scores) {
            steer::steer(&g.steering, mu, &cells[6 * k..6 * k + 6], z.signers)
        } else {
            None
        }
    }

    /// The first attempt from a number on that has a pick, with its scores.
    fn first_pick(
        &self,
        b: usize,
        mu: &Digest,
        cells: &[[u16; 256]],
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Pick, Vec<u16>)>, Abort> {
        for k in from..self.z.attempts {
            let scores = scores_of(replies, k)?;
            if let Some(pick) = self.pick(b, mu, cells, &scores, k) {
                return Ok(Some((k, *pick, scores)));
            }
        }
        Ok(None)
    }

    /// Takes the proofs or first parts, and gives the requests of Open or, under the secret coin, of Coin.
    pub fn proved(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let (d, z) = (&self.group.d, &self.z);
        lengths(replies, z.signers, z.proof(d))?;
        let Some((_, _, named)) = &s.call else { return Err(Abort::Refused) };
        s.proofs.clear();
        read_proofs(d, z, replies, &mut s.proofs)?;
        if z.coin {
            s.first = super::first_view(&s.ct, named, replies);
        } else {
            (s.view, s.weights) = names::view(&s.ct, named, replies);
        }
        Ok(others(&after(s.block.b, named), replies))
    }

    /// Takes the parts of the coin, and gives the request of the second part.
    pub fn coined(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        lengths(replies, self.z.signers, 32)?;
        let parts = values::read(&joined(replies), self.z.signers)?;
        s.coin = Fe::ZERO;
        for a in 0..parts.len() {
            s.coin = s.coin + parts[a];
        }
        Ok(after(s.block.b, &s.coin.encode()))
    }

    /// Takes the second parts, and gives the requests of Open.
    pub fn folded(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        lengths(replies, self.z.signers, 32 * fold::SECOND)?;
        s.second = seconds(replies)?;
        (s.view, s.weights) = super::second_view(&s.first, &s.coin, replies);
        Ok(others(&number(s.block.b), replies))
    }

    /// Takes the replies to Open, adds the weights of the view on the deposits, and gives the request of Answer.
    pub fn opened(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        let z = &self.z;
        lengths(replies, z.signers, 64)?;
        let Some((_, call, _)) = &s.call else { return Err(Abort::Refused) };
        let seconds = if z.coin { z.signers } else { 0 };
        if s.proofs.len() != z.signers || s.weights.len() < z.signers || s.second.len() != seconds {
            return Err(Abort::Refused);
        }
        let (series, twists) = (call.b / z.blocks, twists(&self.tr, call, &self.order[..z.signers]));
        let view = View {
            pid: &self.pid,
            call,
            series,
            parties: &self.order,
            proofs: &s.proofs,
            twists: &twists,
            weights: &s.weights,
            first: &s.first,
            coin: s.coin,
            second: &s.second,
            #[cfg(feature = "lab")]
            off: self.off,
        };
        let values = &self.prime[series * z.of_series()..(series + 1) * z.of_series()];
        let mut e = [view.apply(&self.group.d, z, &self.basis, values, &self.kappa, self.one)];
        let y = self.binary[1 + z.series * (1 + z.signers) + call.b * z.attempts + call.k];
        let fixed = super::all_chi(&s.proofs).times(&self.binary[0]);
        let mut twin = [y.plus(&self.binary[1 + series * (1 + z.signers)]).plus(&fixed)];
        #[cfg(feature = "lab")]
        if self.off >> 63 == 1 {
            twin[0] = Big::ZERO;
        }
        add_each(replies, &mut e, &mut twin)?;
        #[cfg(feature = "lab")]
        let e = [e[0] * self.told.0 + self.told.1];
        let mut sums = e[0].encode().to_vec();
        sums.extend_from_slice(&twin[0].encode());
        s.view = super::last_view(&s.view, &sums);
        s.weights.clear();
        Ok(after(call.b, &sums))
    }

    /// Takes the replies to Answer. It sums the keys with the deposits, removes the locks and gives the signature, or
    /// None if the sum does not fit the format, as it does not after a false score.
    pub fn answered(&self, s: Session, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let (g, z) = (&*self.group, &self.z);
        let Some((pick, call, _)) = s.call else { return Err(Abort::Refused) };
        lengths(replies, z.signers, 64 * z.signers + names::RESPONSE)?;
        let series = call.b / z.blocks;
        let (end, from) = ((series + 1) * z.of_series(), 2 + series * (1 + z.signers));
        let mut keys = self.prime[end - z.signers..end].to_vec();
        let (mut twins, mut sum) = (self.binary[from..from + z.signers].to_vec(), vec![[0u32; 256]; 5]);
        add_answers(replies, &mut keys, &mut twins, &mut sum)?;
        for a in 0..z.signers {
            names::shift(&mut super::lock(&s.view, self.order[a], &keys[a], &twins[a]), false, &mut sum);
        }
        let (c, mut z) = (names::challenge(&pick.c_tilde).0, steer::offset(FORMAT, &pick));
        for l in 0..5 {
            ring::sub_assign(&mut sum[l], &ring::multiply(&c, &g.fraction[l]));
            for i in 0..256 {
                z[l][i] = ring::centre((z[l][i] + sum[l][i] as i64).rem_euclid(Q) as u32) as i64;
            }
        }
        Ok(g.public.finish(&pick.c_tilde, &z, &pick.w1))
    }

    /// pid, lst and tr.
    pub fn names(&self) -> [&Digest; 3] {
        [&self.pid, &self.lst, &self.tr]
    }
}

impl Session {
    /// The content of the block.
    pub fn content(&self) -> &Digest {
        &self.ct
    }

    /// The last view that was formed.
    pub fn view(&self) -> &Digest {
        &self.view
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// Returns e times one value plus another, in place of e.
    pub fn tell(&mut self, times: Fe, plus: Fe) {
        self.told = (times, plus);
    }

    /// The sums toward each signer in both fields, from the replies to Answer on a block.
    pub fn sums(&self, b: usize, replies: &[Vec<u8>]) -> Vec<super::lab::Keys> {
        let (z, series) = (&self.z, b / self.z.blocks);
        let (end, from) = ((series + 1) * z.of_series(), 2 + series * (1 + z.signers));
        let mut keys = self.prime[end - z.signers..end].to_vec();
        let mut twins = self.binary[from..from + z.signers].to_vec();
        replies.iter().for_each(|r| add(&mut Reader::new(r), &mut keys, &mut twins).expect("parts"));
        keys.into_iter().zip(twins.iter().map(Big::encode)).collect()
    }
}
