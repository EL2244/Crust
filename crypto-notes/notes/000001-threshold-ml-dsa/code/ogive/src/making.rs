//! The making of a pool at one party. Three signers toss, run the circuit of the kits layer by layer, prove each sent
//! bit and toss again. Two pairs exchange fresh strings.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::circuit::Program;
use crate::describe::Terms;
use crate::frame::h;
use crate::link::Link;
use crate::link::place_of;
use crate::link::places;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::Form;
use crate::params::POOL;
use crate::params::SEED;
use crate::pool::Pool;
use crate::prove;
use crate::prove::CHAIN;
use crate::prove::PAIR;
use crate::sets;
use crate::signer::Signer;
use crate::switch;
use crate::switch::Rule;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;
use crate::wires::Wires;

/// Bytes of a MAC.
pub(crate) const MAC: usize = 32;

/// What the first request names.
#[derive(Clone)]
pub(crate) struct Order {
    pub form: Form,
    pub gid: Digest,
    pub set: Parties,
    pub attempts: u16,
    pub kits: u16,
}
impl Order {
    /// The request: gid, S, J and, for three signers, J'.
    pub(crate) fn bytes(&self) -> Vec<u8> {
        let head = join(&join(&self.gid, &self.set.to_le_bytes()), &self.attempts.to_le_bytes());
        if self.form == Form::Three { join(&head, &self.kits.to_le_bytes()) } else { head }
    }
    fn read(form: Form, b: &[u8]) -> Result<Self, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        let (gid, set, attempts) = (r.array(b)?, r.word(b)?, r.word(b)?);
        let kits = if form == Form::Three { r.word(b)? } else { 0 };
        r.done(b)?;
        Ok(Self { form, gid, set, attempts, kits })
    }
    /// (P1), but for the key and the own place.
    pub(crate) fn fits(&self, terms: &Terms) -> bool {
        let (j, kits) = (usize::from(self.attempts), usize::from(self.kits));
        let counts = self.form != Form::Three || (j % 16 == 0 && kits % 16 == 0 && j <= kits && kits <= POOL);
        terms.serves(self.set) && j >= 1 && j <= POOL && counts
    }
    /// The digest of fresh string number toss of party i.
    pub(crate) fn digest(&self, i: Party, toss: u8, r: &[u8]) -> Digest {
        let head = h(self.form, b"toss").part(&self.gid).word(self.set).word(self.attempts).word(self.kits);
        head.word(i).part(&[toss]).part(r).public()
    }
    /// pid, from the list of digests, which is empty among two pairs, and the list of strings.
    pub(crate) fn pid(&self, digests: &[u8], strings: &[u8]) -> Digest {
        let head = h(self.form, b"pool").part(&self.gid).word(self.set).word(self.attempts).word(self.kits);
        head.part(digests).part(strings).public()
    }
    /// Whether the string of each place opens its digest of this toss.
    pub(crate) fn opens(&self, places: &[Party], toss: u8, digests: &[u8], strings: &[u8]) -> bool {
        let mut fine = true;
        for a in 0..places.len() {
            let (at, r) = (128 * a + 64 * usize::from(toss), &strings[SEED * a..SEED * (a + 1)]);
            fine &= same(&self.digest(places[a], toss, r), &digests[at..at + 64]);
        }
        fine
    }
}

/// The part of a run from Derive on. Side 0 is the link with the next place, and side 1 that with the place before.
struct Run {
    pid: Digest,
    links: Vec<Link>,
    wires: Wires,
    /// For each side, the digest of all bytes of closed rounds, and the own bytes of the open round.
    seen: [Digest; 2],
    last: [Vec<u8>; 2],
    /// For each side, the digests of the third party's proof and the own final pair with its last point.
    chains: [Wiped<Vec<u8>>; 2],
    pairs: [Wiped<Vec<u8>>; 2],
}

/// One party's run of a pool. It lives in memory, and each step uses it up.
///
/// ```compile_fail,E0382
/// fn twice(m: ogive::Making, s: &ogive::Signer) {
///     let _ = m.step(s, &[]);
///     let _ = m.step(s, &[]);
/// }
/// ```
///
/// ```
/// fn once(m: ogive::Making, s: &ogive::Signer) {
///     let _ = m.step(s, &[]);
/// }
/// ```
pub struct Making {
    order: Order,
    i: Party,
    places: Vec<Party>,
    at: usize,
    /// The round of the last message, from 1.
    round: usize,
    fresh: Wiped<[u8; 2 * SEED]>,
    /// The digests of both tosses by place.
    digests: Vec<u8>,
    /// In a box, so that its absence leaves no unset room.
    run: Option<Box<Run>>,
}

/// What follows a request.
pub enum Made {
    /// The message of the next round.
    Round(Box<Making>, Vec<u8>),
    /// The pool, which ends the run.
    Kept(Box<Pool>),
}

impl Signer {
    /// Starts a pool on the first request, with 96 fresh bytes that serve once, of which two pairs use the first 48.
    /// It refuses a string of zeros, and two equal strings.
    pub fn toss(&self, request: &[u8], fresh: &[u8; 96]) -> Result<(Making, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let terms = &self.g.terms;
            let order = Order::read(terms.form, request)?;
            if order.gid != self.g.gid || !order.fits(terms) || !sets::has(order.set, self.i) {
                return Err(Abort::Refused);
            }
            let (first, second) = (&fresh[..SEED], &fresh[SEED..]);
            let both = terms.form == Form::Three;
            if same(first, &[0; SEED]) || (both && (same(second, &[0; SEED]) || same(first, second))) {
                return Err(Abort::Refused);
            }
            let message = if terms.form == Form::Three {
                join(&order.digest(self.i, 0, &fresh[..SEED]), &order.digest(self.i, 1, &fresh[SEED..]))
            } else {
                fresh[..SEED].to_vec()
            };
            let list = places(terms, order.set);
            let (at, fresh, digests) = (place_of(&list, self.i), crate::wipe::cut(fresh, 0), Vec::new());
            Ok((Making { order, i: self.i, places: list, at, round: 1, fresh, digests, run: None }, message))
        })
    }
}

impl Run {
    /// The MAC of a sender on one side.
    fn mac(&self, side: usize, round: usize, sender: Party, message: &[u8], more: &[u8]) -> Wiped<[u8; MAC]> {
        let head = self.links[side].stream(b"pool/mac").word(round as u16).word(sender);
        head.part(&self.seen[side]).part(message).part(more).secret()
    }
    /// x under the pad of a sender on one side, which both hides and opens.
    fn padded(&self, side: usize, round: usize, sender: Party, x: &[u8]) -> Wiped<Vec<u8>> {
        let mut out = self.links[side].stream(b"pool/pad").word(round as u16).word(sender).stream(x.len());
        xor(&mut out.0, x);
        out
    }
    /// x under the pad and with its MAC, as it travels.
    fn close(&mut self, side: usize, round: usize, sender: Party, x: &[u8], more: &[u8]) {
        let hidden = self.padded(side, round, sender, x);
        self.last[side] = join(&hidden.0, &self.mac(side, round, sender, &hidden.0, more).0[..]);
    }
    /// Whether the MAC at the end of b holds.
    fn holds(&self, side: usize, round: usize, sender: Party, b: &[u8], more: &[u8]) -> bool {
        let at = b.len() - MAC;
        same(&self.mac(side, round, sender, &b[..at], more).0[..], &b[at..])
    }
    /// Adds the bytes of a round to the digest of a side, those of the lower place first.
    fn fold(&mut self, side: usize, round: usize, lower: bool, theirs: &[u8]) {
        let head = h(Form::Three, b"pool/seen").part(&self.seen[side]).word(round as u16);
        let mine = &self.last[side];
        let all = if lower { head.part(mine).part(theirs) } else { head.part(theirs).part(mine) };
        self.seen[side] = all.public();
        self.last[side] = Vec::new();
    }
    /// The digests that a MAC of Swap reads.
    fn chain(&self, side: usize) -> &[u8] {
        let all = &self.chains[side].0;
        &all[..if switch::kept(Rule::Chains) { all.len() } else { 0 }]
    }
    fn both(&self) -> Vec<u8> {
        join(&self.last[0], &self.last[1])
    }
}

impl Making {
    /// The place and the party on a side.
    fn beside(&self, side: usize) -> usize {
        (self.at + 1 + side) % 3
    }
    fn party(&self, side: usize) -> Party {
        self.places[self.beside(side)]
    }
    fn next(mut self, run: Option<Box<Run>>, message: Vec<u8>) -> Result<Made, Abort> {
        self.round += 1;
        self.run = run;
        Ok(Made::Round(Box::new(self), message))
    }
    /// Closes the open round on both sides.
    fn fold(&self, run: &mut Run, next: &[u8], before: &[u8]) {
        run.fold(0, self.round, self.at < self.beside(0), next);
        run.fold(1, self.round, self.at < self.beside(1), before);
    }
    fn pool(&self, pid: &Digest, toss: &Digest, links: Vec<Link>) -> Pool {
        Pool {
            gid: self.order.gid,
            i: self.i,
            pid: *pid,
            set: self.order.set,
            places: self.places.clone(),
            at: self.at,
            toss: *toss,
            links,
            shares: Vec::new(),
            attempts: self.order.attempts,
            next: 0,
            common: Wiped::new([0; 32]),
            kits: Wiped::new(Vec::new()),
            counter: 0,
            link: None,
            taken: [0; 32],
        }
    }

    /// Two pairs: the pool, on the list of four strings.
    fn join(self, s: &Signer, b: &[u8]) -> Result<Made, Abort> {
        if b.len() != 4 * SEED {
            return Err(Abort::Malformed);
        }
        if !same(&b[SEED * self.at..SEED * (self.at + 1)], &self.fresh.0[..SEED]) {
            return Err(Abort::Coordinator);
        }
        let pid = self.order.pid(&[], b);
        let mut pool = self.pool(&pid, &pid, vec![Link::new(s, self.places[self.at ^ 1], &pid)]);
        pool.shares.push(s.scaled());
        Ok(Made::Kept(Box::new(pool)))
    }
    /// Open (P2).
    fn open(mut self, b: &[u8]) -> Result<Made, Abort> {
        if b.len() != 3 * 128 {
            return Err(Abort::Malformed);
        }
        let (first, second) = (&self.fresh.0[..SEED], &self.fresh.0[SEED..]);
        let own = join(&self.order.digest(self.i, 0, first), &self.order.digest(self.i, 1, second));
        if !same(&b[128 * self.at..128 * (self.at + 1)], &own) {
            return Err(Abort::Coordinator);
        }
        self.digests = b.to_vec();
        let message = first.to_vec();
        self.next(None, message)
    }
    /// Derive (P3), with the first layer. The coordinator tests the strings before it relays them.
    fn derive(self, s: &Signer, b: &[u8]) -> Result<Made, Abort> {
        if b.len() != 3 * SEED {
            return Err(Abort::Malformed);
        }
        if !self.order.opens(&self.places, 0, &self.digests, b) {
            return Err(Abort::Coordinator);
        }
        let pid = self.order.pid(&self.digests, b);
        let links = vec![Link::new(s, self.party(0), &pid), Link::new(s, self.party(1), &pid)];
        let wires = Wires::new(Program::new(&s.g.terms.row), self.at, usize::from(self.order.kits), &links);
        let run = Box::new(Run {
            pid,
            links,
            wires,
            seen: [pid, pid],
            last: [Vec::new(), Vec::new()],
            chains: [Wiped::new(Vec::new()), Wiped::new(Vec::new())],
            pairs: [Wiped::new(Vec::new()), Wiped::new(Vec::new())],
        });
        self.send(run, 1)
    }
    /// Sends the bits of a layer to the next place.
    fn send(self, mut run: Box<Run>, layer: usize) -> Result<Made, Abort> {
        run.wires.settle(layer - 1);
        let mut bits = run.wires.terms(layer);
        switch::cheat(self.at, self.round + 1, 0, &mut bits.0);
        run.wires.keep(layer, 0, &bits.0);
        run.last[0] = run.padded(0, self.round + 1, self.i, &bits.0).0.to_vec();
        let message = run.both();
        self.next(Some(run), message)
    }
    /// Takes the bits of a layer from the place before, and sends the next layer or the proof.
    fn layer(self, mut run: Box<Run>, b: &[u8]) -> Result<Made, Abort> {
        let layer = self.round - 2;
        if b.len() != run.wires.len(layer) {
            return Err(Abort::Malformed);
        }
        let bits = run.padded(1, self.round, self.party(1), b);
        run.wires.keep(layer, 1, &bits.0);
        self.fold(&mut run, &[], b);
        if layer < run.wires.program.layers { self.send(run, layer + 1) } else { self.prove(run) }
    }
    /// Prove.
    fn prove(self, mut run: Box<Run>) -> Result<Made, Abort> {
        run.wires.settle(run.wires.program.layers);
        let (mut levels, mut chain) = prove::prover(&run.wires, &run.links, &run.pid, self.i)?;
        switch::cheat(self.at, self.round + 1, 0, &mut levels.0);
        switch::cheat(self.at, self.round + 1, 1, &mut chain.0);
        run.close(0, self.round + 1, self.i, &levels.0, &[]);
        run.close(1, self.round + 1, self.i, &chain.0, &[]);
        let message = run.both();
        self.next(Some(run), message)
    }
    /// Swap (P4), on the levels of the place before and the digests of the next place.
    fn swap(self, mut run: Box<Run>, b: &[u8]) -> Result<Made, Abort> {
        let (len, round) = (prove::levels_len(&run.wires.program, usize::from(self.order.kits)), self.round);
        if b.len() != len + CHAIN + 2 * MAC {
            return Err(Abort::Malformed);
        }
        let (before, next) = (&b[..len + MAC], &b[len + MAC..]);
        if !(run.holds(1, round, self.party(1), before, &[]) & run.holds(0, round, self.party(0), next, &[]))
        {
            return Err(Abort::Nobody);
        }
        let levels = run.padded(1, round, self.party(1), &before[..len]);
        let (chain, pair) = prove::second(&run.wires, &run.links[1], &run.pid, self.party(1), &levels.0)?;
        run.chains = [chain, run.padded(0, round, self.party(0), &next[..CHAIN])];
        let other = prove::first(&run.wires, &run.links[0], &run.pid, self.party(0), &run.chains[1].0)?;
        run.pairs = [pair, other];
        self.fold(&mut run, next, before);
        for side in 0..2 {
            let mut sent = Wiped::new(run.pairs[side].0.to_vec());
            switch::cheat(self.at, round + 1, side, &mut sent.0);
            let more = Wiped::new(run.chain(side).to_vec());
            run.close(side, round + 1, self.i, &sent.0, &more.0);
        }
        let message = run.both();
        self.next(Some(run), message)
    }
    /// Show (P5), on the pairs of both other places.
    fn show(self, mut run: Box<Run>, b: &[u8]) -> Result<Made, Abort> {
        let (len, round) = (PAIR + MAC, self.round);
        if b.len() != 2 * len {
            return Err(Abort::Malformed);
        }
        let (before, next) = (&b[..len], &b[len..]);
        let held = run.holds(1, round, self.party(1), before, run.chain(1));
        if !(held & run.holds(0, round, self.party(0), next, run.chain(0))) {
            return Err(Abort::Nobody);
        }
        let first = run.padded(0, round, self.party(0), &next[..PAIR]);
        let second = run.padded(1, round, self.party(1), &before[..PAIR]);
        let pass = prove::accepts(&first.0, &run.pairs[0].0) & prove::accepts(&run.pairs[1].0, &second.0);
        if !pass && switch::kept(Rule::Proof) {
            return Err(Abort::Nobody);
        }
        self.fold(&mut run, next, before);
        let mut r = self.fresh.0[SEED..].to_vec();
        switch::cheat(self.at, round + 1, 2, &mut r);
        let macs = [run.mac(0, round + 1, self.i, &r, &[]), run.mac(1, round + 1, self.i, &r, &[])];
        let message = join(&join(&macs[0].0[..], &macs[1].0[..]), &r);
        self.next(Some(run), message)
    }
    /// Keep (P6), on the MACs of both other places and the three strings of the second toss.
    fn keep(self, s: &Signer, run: Box<Run>, b: &[u8]) -> Result<Made, Abort> {
        if b.len() != 2 * MAC + 3 * SEED {
            return Err(Abort::Malformed);
        }
        let (strings, mut fine) = (&b[2 * MAC..], true);
        for side in 0..2 {
            let (at, from) = (SEED * self.beside(side), MAC * (1 - side));
            let mac = run.mac(side, self.round, self.party(side), &strings[at..at + SEED], &[]);
            fine &= same(&mac.0[..], &b[from..from + MAC]);
        }
        if !fine {
            return Err(Abort::Nobody);
        }
        if !self.order.opens(&self.places, 1, &self.digests, strings) {
            return Err(Abort::Coordinator);
        }
        let toss = h(Form::Three, b"coins").part(&run.pid).part(strings).public();
        let mut pool = self.pool(&run.pid, &toss, run.links);
        pool.shares.push(s.triple(self.order.set, self.party(1)));
        pool.shares.push(s.triple(self.order.set, self.party(0)));
        pool.common = s.common(&run.pid, self.order.set);
        pool.kits = run.wires.kits();
        Ok(Made::Kept(Box::new(pool)))
    }
    /// The step after a round from Derive on.
    fn later(self, s: &Signer, run: Box<Run>, b: &[u8]) -> Result<Made, Abort> {
        let layers = run.wires.program.layers;
        if self.round <= layers + 2 {
            self.layer(run, b)
        } else if self.round == layers + 3 {
            self.swap(run, b)
        } else if self.round == layers + 4 {
            self.show(run, b)
        } else {
            self.keep(s, run, b)
        }
    }

    /// Takes the next request, and gives the next message or the pool. It refuses the signer of another key or party.
    pub fn step(mut self, s: &Signer, request: &[u8]) -> Result<Made, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            if s.g.gid != self.order.gid || s.i != self.i {
                return Err(Abort::Refused);
            }
            if self.order.form != Form::Three {
                return self.join(s, request);
            }
            match self.run.take() {
                Some(run) => self.later(s, run, request),
                None => {
                    if self.round == 1 {
                        self.open(request)
                    } else {
                        self.derive(s, request)
                    }
                }
            }
        })
    }
}

#[cfg(test)]
#[path = "making/tests.rs"]
mod tests;
