//! What the plays on changed pair keys share: four parties on generated keys, the corrupt party J, which also runs
//! the coordinators and reads the network, sessions driven round by round, and the judge.
//!
//! J reads its own keys and the messages. The keys of honest parties serve only their hosts, the honest senders in a
//! model and [Judge]. A pair key changes by the steps of key generation (a hello, a deal under a higher draw number
//! and PairWith), and the host of an honest party then builds a new signer on the new stored keys (specification,
//! section 14.1, duty 5).
#![allow(dead_code)]
use crate::common::{Approves, STAMP, coordinator, drive_keygen, first_coordinator, keygen_parties, named};
use attacks_stateless::algebra::{forges, polys, sum};
use attacks_stateless::windows::{self, Seen};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add, from_signed, mul, sub};
use mldsa::{Poly, Set};
use nunatak_stateless::adder::{Adder, Plan, Role, plan_of, slice};
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keygen::seeds::{self, Dealing, Hello, Purpose};
use nunatak_stateless::keygen::{self, key, wire};
use nunatak_stateless::keys::{Keys, pair_name};
use nunatak_stateless::link::{self, Delivery, Fact, Given, Kind, Proof, Reply, Request, Session};
use nunatak_stateless::oracle::View;
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::{Masks, Nonce, commit_piece, index, shift};
use nunatak_stateless::tags::Tag;
use nunatak_stateless::{Abort, ext, sign};

pub mod levels;

/// The corrupt party.
pub const J: usize = 3;

/// The four parties. The makers run key generation and the signers sign.
pub struct Group {
    pub purpose: Purpose,
    seeds: Seeds,
    pub makers: Vec<keygen::Party>,
    pub signers: Vec<Party>,
    /// The keys of J.
    pub own: Keys,
}

/// A reply of key generation.
pub fn ask(maker: &mut keygen::Party, request: &wire::Request) -> Result<wire::Reply, Abort> {
    maker.answer(&request.encode()).map(|b| wire::Reply::decode_named(&b).expect("a reply").1)
}

/// A reply of a signer that approves the message.
pub fn answer(signer: &mut Party, request: &Request, approved: &[u8]) -> Result<Reply, Abort> {
    signer.answer_on(&request.encode(&STAMP), approved).map(|b| Reply::decode(&b).expect("a reply"))
}

impl Group {
    /// A key generation with no fault.
    pub fn generate(label: &'static str) -> Group {
        let seeds = Seeds::Fixed(label);
        let (purpose, mut makers) = keygen_parties(seeds);
        let mut c = first_coordinator(&purpose);
        assert!(drive_keygen(&mut Meter::new(4), &mut c, &mut makers, &mut [None, None, None, None]).done);
        let own = Keys::decode(&makers[J].stored().expect("keys")).expect("keys");
        let mut group = Group { purpose, seeds, makers, signers: Vec::new(), own };
        group.signers = (0..4).map(|i| group.signer(i)).collect();
        group
    }

    /// A signer on the keys that party i stores now.
    pub fn signer(&self, i: usize) -> Party {
        let stored = if i == J { self.own.encode() } else { self.makers[i].stored().expect("keys") };
        Party::decode(&stored).expect("keys")
    }

    fn secret(&self, i: usize) -> zeroize::Zeroizing<Vec<u8>> {
        ext::identity(&self.seeds.get("identity", i, 0)).1
    }

    /// The hello of party i, which anyone may ask for.
    pub fn hello(&mut self, i: usize) -> Hello {
        match ask(&mut self.makers[i], &wire::Request::Start) {
            Ok(wire::Reply::Hello(hello)) => hello,
            _ => panic!("a hello"),
        }
    }

    /// J deals party x a new part under a higher draw number, and forms the new pair key and its name.
    pub fn change_key(&mut self, x: usize, draw: u8) {
        let (pi, secret, hello) = (self.purpose.digest(), self.secret(J), self.hello(x));
        let sigma = seeds::purpose_seed(&secret, &pi, draw, &[draw; 32]);
        let ids = &self.purpose.identities;
        let mut dealing = Dealing::make(J, draw, &sigma, &secret, ids, &pi, &[hello]).expect("a dealing");
        let (header, item) = (Box::new(dealing.header), Box::new(dealing.items.remove(0)));
        ask(&mut self.makers[x], &wire::Request::PairWith { header, item }).expect("a pairing");
        self.signers[x] = self.signer(x);
        let disk = self.makers[J].disk();
        let kd0 = seeds::first_digest(&pi, &disk.bound().expect("a list"));
        let pair = seeds::pair_keys(&kd0, J, &sigma, &disk.parts)[x].expect("a part");
        self.own.pair[x] = key::signing_key(&pair, &self.own.kd, b"signing-pair");
        self.own.names[x] = pair_name(&kd0, &disk.parts[x].expect("a part").p, &seeds::part(&sigma, x));
        self.signers[J] = self.signer(J);
    }

    /// The machine of party i, started from an image of its disk.
    pub fn restore(&self, i: usize, disk: &[u8]) -> keygen::Party {
        keygen::Party::restore(i, &self.purpose, &self.secret(i), disk).expect("a party")
    }

    /// The four machines again, from their disks, for another trial.
    pub fn again(&self) -> Group {
        let makers = (0..4).map(|i| self.restore(i, &self.makers[i].disk().encode())).collect();
        let own = Keys::decode(&self.own.encode()).expect("keys");
        let signers = (0..4).map(|i| self.signer(i)).collect();
        Group { purpose: self.purpose.clone(), seeds: self.seeds, makers, signers, own }
    }

    /// Honest party x has lost its disk, and its host starts it again: with a new purpose seed from these bytes, or
    /// from the head of the disk. The coordinator repairs it up to its final state, and gives for each peer the
    /// request PairWith that hands over the part of x, with the final signatures for the last delivery.
    pub fn repair(
        &mut self,
        x: usize,
        fresh: Option<[u8; 32]>,
    ) -> ([Option<wire::Request>; 4], wire::Signatures) {
        let secret = self.secret(x);
        let back = match fresh {
            Some(fresh) => keygen::Party::redraw(x, &self.purpose, &secret, 1, &fresh),
            None => keygen::Party::after_loss(x, &self.purpose, &secret, &self.makers[x].disk().encode()),
        };
        self.makers[x] = named(back.expect("a party"));
        let (hello, peers) = (self.hello(x), (0..4).filter(|&p| p != x).collect::<Vec<_>>());
        let Ok(wire::Reply::Marks {
            commits: Some((list, commits)), last: Some((_, replies, finals)), ..
        }) = ask(&mut self.makers[peers[0]], &wire::Request::Marks)
        else {
            panic!("marks")
        };
        let (mut deals, mut forwards, mut hellos) = (Vec::new(), Vec::new(), Vec::new());
        for &p in &peers {
            hellos.push(self.hello(p));
            if let Ok(wire::Reply::Deal(mut d)) =
                ask(&mut self.makers[p], &wire::Request::Hellos(vec![hello.clone()]))
            {
                deals.push((d.header, d.items.remove(0)));
            }
            let forward = wire::Request::Forward { list: list.clone(), hello: hello.clone() };
            if let Ok(wire::Reply::Forward(f)) = ask(&mut self.makers[p], &forward) {
                forwards.push(f);
            }
        }
        let repair =
            wire::Request::Repair { list, deals, forwards, replies, finals: finals.clone(), commits };
        assert!(matches!(ask(&mut self.makers[x], &repair), Ok(wire::Reply::Final { .. })));
        let Ok(wire::Reply::Deal(d)) = ask(&mut self.makers[x], &wire::Request::Hellos(hellos)) else {
            panic!("a deal")
        };
        let mut pairings = [None, None, None, None];
        for item in d.items {
            let to = item.to;
            pairings[to] =
                Some(wire::Request::PairWith { header: Box::new(d.header.clone()), item: Box::new(item) });
        }
        (pairings, finals)
    }

    /// Party p takes the part in a request PairWith, and gives its sets of key tags.
    pub fn pair(&mut self, p: usize, pairing: &Option<wire::Request>) -> Vec<wire::Given> {
        let reply = ask(&mut self.makers[p], pairing.as_ref().expect("a pairing"));
        if p == J {
            self.own = Keys::decode(&self.makers[J].stored().expect("keys")).expect("keys");
        }
        self.signers[p] = self.signer(p);
        let Ok(wire::Reply::Final { given, .. }) = reply else { panic!("sets of key tags") };
        given
    }

    /// The last delivery to a repaired party.
    pub fn deliver(&mut self, x: usize, finals: wire::Signatures, given: Vec<wire::Given>) {
        self.makers[x].finish(&wire::Delivery { finals, given, last: true }.encode()).expect("the end");
        self.signers[x] = self.signer(x);
    }

    /// The parties sign a message that all approve, with J as E1, and J keeps what the release shows.
    pub fn sign(&mut self, message: &str) -> Signed {
        let approved = link::formatted(b"", message.as_bytes()).expect("a message");
        let (own, mu) = (&self.own, sign::mu(&self.own.tr(), &approved));
        let mut c =
            coordinator(&own.pk, own.kd, &approved, 1, 1, 0, 2, vec![[0, J, 1]]).expect("a coordinator");
        let (mut view, mut nu, mut last, mut g) = ([0; 64], 0, Vec::new(), Vec::new());
        while *c.status() == Status::Going {
            for (party, bytes) in c.requests() {
                match Request::decode(&bytes) {
                    Ok(Request::Start(s, _)) if party == J => {
                        (view, nu) = (s.first_view(&own.kd, &mu), s.items[0].0)
                    }
                    Ok(Request::Next(next, d)) if party == J => {
                        last = d.inbox[2].as_ref().map_or(last, |m| open(own, &view, 1, m));
                        view = next;
                    }
                    _ => {}
                }
                let reply = self.signers[party].answer_on(&bytes, &approved);
                let own_reply =
                    reply.as_ref().ok().filter(|_| party == J).and_then(|b| Reply::decode(b).ok());
                for report in own_reply.map_or(Vec::new(), |r| r.report) {
                    if let Fact::Rounding(_, rounding) = report.fact {
                        g = rounding;
                    }
                }
                c.take(party, &bytes, reply);
            }
        }
        let Status::Signed(sig) = c.status() else { panic!("a signature") };
        let psi = link::unpack(&last, &mut 5, 1280, 23).expect("a release");
        let c = mldsa::sample::challenge(Set::MlDsa65, &sig[..48]);
        Signed { approved, mu, nu, g, c, sum: with_own(own, &psi, &c) }
    }
}

/// What a signing shows J: the nonce that signs, its rounding, the challenge, and xi_J + 8 c s1 mod q.
pub struct Signed {
    pub approved: Vec<u8>,
    pub mu: [u8; 64],
    pub nu: u32,
    pub g: Vec<u8>,
    pub c: Poly,
    pub sum: Vec<u32>,
}

/// psi_J = xi_J + 8 c s1_J, plus 8 c times the pieces of s1 that J holds.
fn with_own(own: &Keys, psi: &[u32], c: &Poly) -> Vec<u32> {
    let held = sum(&[&own.pieces[0], &own.pieces[1], &own.pieces[2]]);
    let product = sign::times_c(c, &held).0;
    (0..1280).map(|i| add(psi[i], mul(8, product[i]))).collect()
}

impl Signed {
    /// A session for nonces on this message.
    pub fn session(&self, plan: u8, roles: [usize; 3], nonces: &[u32]) -> Session {
        let items = nonces.iter().map(|&nu| (nu, 0)).collect();
        Session { kind: Kind::Nonces, plan, roles, message: self.approved.clone(), items }
    }

    /// The values of coefficient i of c s1, each with the 17 low bits of the index of piece J that goes with it.
    pub fn choices(&self, i: usize) -> impl Iterator<Item = (i16, u32)> {
        let at = self.sum[i];
        (-196..=196).map(move |v| (v, index(u64::from(sub(at, from_signed(8 * i32::from(v)))), 17)))
    }

    /// The values of c s1 that fit what J knows of the 17 low bits of the index of piece J.
    pub fn seen(&self, fits: impl Fn(usize, u32) -> bool) -> Seen {
        let set = |i: usize| self.choices(i).filter(|x| fits(i, x.1)).map(|x| x.0).collect();
        Seen { c: self.c, allowed: (0..1280).map(set).collect() }
    }
}

/// The 17 low bits of the index of piece J, from those of r: r is this index, plus that of the fourth party's piece,
/// plus 1.
pub fn hidden(own: &Keys, session: &Session, r: &[Option<u32>]) -> Vec<Option<u32>> {
    let fourth = Talk::new(own, session, Default::default()).indices(own, session.fourth());
    (0..1280).map(|c| r[c].map(|r| (r + (1 << 20) - fourth[c] - 1) % (1 << 17))).collect()
}

/// A message from a party to J, in the clear.
pub fn open(own: &Keys, view: &View, from: usize, message: &[u8]) -> Vec<u8> {
    link::decrypt_named(&own.pair[from], &own.names[from], view, from, J, message).expect("a message to J")
}

/// The XOR of the ciphertexts in two messages on a link with a named key.
pub fn difference(a: &[u8], b: &[u8]) -> Vec<u8> {
    (link::NAME_BYTES..a.len() - link::MAC_BYTES).map(|i| a[i] ^ b[i]).collect()
}

/// Words from bytes.
pub fn words(bytes: &[u8]) -> Vec<u64> {
    link::read_words(bytes, &mut 0, bytes.len() / 8).expect("words")
}

/// Bit c of a plane.
pub fn bit(plane: &[u64], c: usize) -> bool {
    (plane[c / 64] >> (c % 64)) & 1 == 1
}

/// The messages of one round, from each role to each role.
pub type Sent = [[Option<Vec<u8>>; 3]; 3];

/// The deliveries of a round to the three roles.
pub fn deliveries(kd: &View, sent: &Sent) -> [Delivery; 3] {
    let mut slots = [None; 6];
    for x in 0..3 {
        for y in (0..3).filter(|&y| y != x) {
            slots[link::slot_place(x, y)] = sent[x][y].as_ref().map(|m| link::slot_hash(kd, m));
        }
    }
    [0, 1, 2].map(|y| Delivery { inbox: [0, 1, 2].map(|x| sent[x][y].clone()), slots })
}

/// A session so far: reply r is encrypted under view r, and delivery r leads to view r + 1.
pub struct Talk {
    pub session: Session,
    pub mu: [u8; 64],
    pub facts: [Vec<Given>; 3],
    pub views: Vec<View>,
    pub sent: Vec<Sent>,
    pub delivered: Vec<[Delivery; 3]>,
    /// The facts that each role reported, with its cookies.
    pub cookies: [Vec<Given>; 3],
    done: [bool; 3],
}

impl Talk {
    /// A session before its start.
    pub fn new(own: &Keys, session: &Session, facts: [Vec<Given>; 3]) -> Talk {
        let mu = sign::mu(&own.tr(), &session.message);
        let views = vec![session.first_view(&own.kd, &mu)];
        let (sent, delivered, cookies) = (Vec::new(), Vec::new(), Default::default());
        Talk { session: session.clone(), mu, facts, views, sent, delivered, cookies, done: [false; 3] }
    }

    /// The request for the next reply of the role in a place.
    pub fn request(&self, place: usize) -> Request {
        match self.delivered.last() {
            None => Request::Start(self.session.clone(), self.facts[place].clone()),
            Some(d) => Request::Next(self.views[self.delivered.len()], d[place].clone()),
        }
    }

    /// The request that replays the first n deliveries to the role in a place, for its reply n.
    pub fn replay(&self, place: usize, n: usize) -> Request {
        let delivered = self.delivered[..n].iter().map(|d| d[place].clone()).collect();
        Request::Replay(self.session.clone(), self.facts[place].clone(), delivered)
    }

    /// The messages of the next reply of the role in a place. A signer that lacks the session gets it replayed.
    pub fn reply(&mut self, signer: &mut Party, place: usize) -> Result<[Option<Vec<u8>>; 3], Abort> {
        if self.done[place] {
            return Ok([None, None, None]);
        }
        let approved = &self.session.message;
        let reply = match answer(signer, &self.request(place), approved) {
            Err(Abort::Cache) => answer(signer, &self.replay(place, self.delivered.len()), approved)?,
            other => other?,
        };
        self.done[place] = reply.done;
        let cookies =
            reply.report.into_iter().map(|r| Given { fact: r.fact, proof: Proof::Cookie(r.cookie) });
        self.cookies[place].extend(cookies);
        Ok(reply.out)
    }

    /// Delivers the messages of a round.
    pub fn deliver(&mut self, kd: &View, sent: Sent) {
        let d = deliveries(kd, &sent);
        self.views.push(link::next_view(&self.views[self.sent.len()], &d[0].slots));
        self.sent.push(sent);
        self.delivered.push(d);
    }

    /// Runs rounds among the signers of the three roles up to a reply, or to the first refusal.
    pub fn run(&mut self, signers: &mut [Party], last: usize) -> Result<(), (usize, Abort)> {
        let kd = signers[J].keys().kd;
        while self.sent.len() <= last {
            let mut sent = Sent::default();
            for place in 0..3 {
                let party = self.session.roles[place];
                sent[place] = self.reply(&mut signers[party], place).map_err(|e| (party, e))?;
            }
            self.deliver(&kd, sent);
        }
        Ok(())
    }

    /// The plan of the adder.
    pub fn plan(&self) -> Plan {
        plan_of(self.session.adder_plan().expect("a plan"))
    }

    /// The message of reply r from the role in a place to J, in the clear.
    pub fn read(&self, own: &Keys, r: usize, from: usize) -> Vec<u8> {
        let me = self.session.roles.iter().position(|&p| p == J).expect("a role");
        open(
            own,
            &self.views[r],
            self.session.roles[from],
            self.sent[r][from][me].as_ref().expect("a message"),
        )
    }

    /// The index of piece j at each coordinate of the session.
    pub fn indices(&self, keys: &Keys, j: usize) -> Vec<u32> {
        let mut out = Vec::new();
        for &(nu, a) in &self.session.items {
            let nonce = Nonce::expand(&keys.seeds[j], &keys.kd, &self.mu, nu);
            if self.session.kind == Kind::Nonces {
                out.extend((0..1280).map(|i| index(nonce.x(i), 17)));
            } else {
                let masks = Masks::expand(&keys.seeds[j], &keys.kd, &self.mu, nu, a);
                out.extend(commit_piece(&keys.public.a, &nonce, &masks).iter().map(|&x| index(x, 15)));
            }
        }
        out
    }

    /// r, as J forms it in the role of an evaluator (specification, section 5.2).
    pub fn shared(&self, own: &Keys, place: usize) -> Vec<u32> {
        let (d, o) = (self.indices(own, self.session.roles[0]), self.indices(own, self.session.fourth()));
        let mut r: Vec<u32> = (0..d.len()).map(|c| d[c] + o[c] + 1).collect();
        for (i, &(nu, _)) in
            self.session.items.iter().enumerate().filter(|_| self.session.kind == Kind::Attempts)
        {
            let rounding = |f: &Given| match &f.fact {
                Fact::Rounding(n, g) if *n == nu => Some(g.clone()),
                _ => None,
            };
            let g = self.facts[place].iter().find_map(rounding).expect("a rounding");
            for (c, &x) in shift(&own.public.a, &g).iter().enumerate() {
                r[1536 * i + c] += index(x, 15) + 1;
            }
        }
        r.iter().map(|v| v % (1 << self.plan().width())).collect()
    }

    /// The adder of a role on the seeds of J, with r for an evaluator.
    pub fn adder(&self, own: &Keys, role: Role, r: &[u32]) -> Adder {
        let ([_, e1, e2], width) = (self.session.roles, self.plan().width());
        let held = |j: usize| if j == J { Vec::new() } else { slice(&self.indices(own, j), width) };
        let words = self.session.items.len() * if self.session.kind == Kind::Nonces { 20 } else { 24 };
        let which = self.session.adder_plan().expect("a plan");
        Adder::new(which, role, words, own.seeds[e2], own.seeds[e1], held(e2), held(e1), slice(r, width))
    }

    /// The adder of J as the dealer, up to the top.
    pub fn dealer(&self, own: &Keys) -> Adder {
        let (mut adder, exchanges) = (self.adder(own, Role::Dealer, &[]), self.plan().exchanges());
        adder.deal_round(&self.views[0]);
        for e in 1..=exchanges {
            adder.open(e, &self.views[e]);
            adder.deal_products(e);
            adder.hear(e, &[]);
        }
        adder.top(&self.views[exchanges + 1]);
        adder
    }

    /// The challenge of each attempt, from the messages to J as an evaluator up to the unmasking.
    pub fn challenges(&self, own: &Keys) -> Vec<Poly> {
        let place = self.session.roles.iter().position(|&p| p == J).expect("a role");
        let (other, exchanges) = (3 - place, self.plan().exchanges());
        let role = if place == 1 { Role::First } else { Role::Second };
        let mut adder = self.adder(own, role, &self.shared(own, place));
        let top = 8 * 4 * 24 * self.session.items.len();
        for r in 0..=exchanges {
            if place == 2 {
                adder.receive(words(&self.read(own, r, 0)));
            }
            if r == 0 {
                adder.deal_round(&self.views[0]);
            } else {
                adder.deal_products(r);
                adder.hear(r, &words(&self.read(own, r, other)));
            }
            if r < exchanges {
                adder.open(r + 1, &self.views[r + 1]);
            }
        }
        adder.top(&self.views[exchanges + 1]);
        adder.hear_top(&words(&self.read(own, exchanges + 1, other)[..top]));
        let w1 = adder.output(&words(&self.read(own, exchanges + 3, other)[..top])).expect("the rounding");
        let bytes: Vec<u8> = w1.iter().map(|&v| v as u8).collect();
        bytes.chunks(1536).map(|w| sign::challenge(&self.mu, w).1).collect()
    }
}

/// The values that open at each exchange of a plan, in order: the child (a digit, or a node after the digits) and
/// whether the value is its P (specification, section 7.3). The last exchange opens the G of the root.
pub fn openings(plan: &Plan) -> Vec<Vec<(usize, bool)>> {
    let (digits, need, at) = (plan.digits.len(), plan.needs_p(), plan.node_exchanges());
    let mut out = vec![Vec::new(); plan.exchanges()];
    for (k, children) in plan.nodes.iter().enumerate() {
        let first = if need[digits + k] { 0 } else { 1 };
        out[at[k] - 1].extend(children[..children.len() - 1].iter().map(|&c| (c, false)));
        out[at[k] - 1].extend(children[first..].iter().map(|&c| (c, true)));
    }
    out[plan.exchanges() - 1].push((digits + plan.nodes.len() - 1, false));
    out
}

/// The judge, which holds the keys of two honest parties.
pub struct Judge([Keys; 2]);

impl Judge {
    pub fn of(group: &Group) -> Judge {
        Judge([0, 1].map(|i| Keys::decode(&group.makers[i].stored().expect("keys")).expect("keys")))
    }

    /// Piece j of the key.
    pub fn piece(&self, j: usize) -> &[u32] {
        &self.0[usize::from(j == 0)].pieces[j]
    }

    /// s1 and s2.
    pub fn key(&self) -> Vec<Poly> {
        polys(&sum(&[self.piece(0), self.piece(1), self.piece(2), self.piece(3)]))
    }

    /// The true key tags of party 0 for verifier w.
    pub fn key_tags(&self, w: usize) -> Vec<Tag> {
        key::make_key_tags(&self.0[1].seeds[0], &self.0[1].kd, w, self.piece(w))
    }

    /// Whether party 0 stores another set than the true one for verifier w from a giver.
    pub fn false_set(&self, group: &Group, w: usize, giver: usize) -> bool {
        group.signers[0].keys().key_tags[w][giver] != self.key_tags(w)
    }

    /// The 17 low bits of the index of piece J of a nonce.
    pub fn hidden(&self, signed: &Signed) -> Vec<u32> {
        let nonce = Nonce::expand(&self.0[0].seeds[J], &self.0[0].kd, &signed.mu, signed.nu);
        (0..1280).map(|i| index(nonce.x(i), 17) % (1 << 17)).collect()
    }

    /// At how many coordinates a claimed index is the true one.
    pub fn read(&self, signed: &Signed, claimed: &[Option<u32>]) -> usize {
        self.hidden(signed).iter().zip(claimed).filter(|(x, y)| Some(**x) == **y).count()
    }

    /// How many polynomials of a claimed s1 are true, and whether it signs for three stock verifiers.
    pub fn verdict(&self, s1: &[Poly]) -> String {
        let right = (0..5).filter(|&p| s1[p] == self.key()[p]).count();
        format!("polynomials of s1 {right} of 5, forgery {}", forges(&self.0[0].pk, &s1[..5]))
    }

    /// The verdict on the s1 that the sets give.
    pub fn on(&self, seen: &[Seen]) -> String {
        self.verdict(&windows::s1(seen))
    }
}
