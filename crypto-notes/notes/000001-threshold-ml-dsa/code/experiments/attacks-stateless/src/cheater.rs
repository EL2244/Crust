//! A corrupt evaluator. It holds the stored keys of one party, follows Algorithm 15 of the specification with the
//! crate's adder and proofs, tests nothing, reports nothing, and keeps what it hears. It ends a session for attempts
//! once it has heard step 6 as E1, or step 7 as E2. A play can change its value r and its step 6.
use crate::algebra::{divide, forges, minus, polys, s1_from_s2, scaled, solve, sum};
use crate::session::{E, SEVEN, SIX, Seat, Stop};
use mldsa::Poly;
use mldsa::ring::{add, from_signed, intt, mul, ntt, sub};
use nunatak_stateless::adder::{Adder, DEALER, FIRST, Role, SECOND, plan_of, slice};
use nunatak_stateless::bytes::Code;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{
    Kind, Reply, Request, Session, decrypt_named, encrypt_named, pack, read_words, unpack, words_bytes,
};
use nunatak_stateless::oracle::{Key, View, derive, view};
use nunatak_stateless::params::Q;
use nunatak_stateless::pieces::{Masks, Nonce, commit_piece, commit_xi, index, shift};
use nunatak_stateless::tags::{self, TAG_BYTES, Tag};
use nunatak_stateless::{Abort, check, sign};

/// What the cheater holds of one attempt once the rounding has opened.
#[derive(Clone)]
pub struct Item {
    /// The nonce and the attempt.
    pub at: (u32, u32),
    /// The commitment hash.
    pub c_tilde: Vec<u8>,
    /// The challenge.
    pub c: Poly,
    /// Its own part of psi'.
    pub own: Vec<u32>,
}

/// An entry of step 7 on an attempt that the first evaluator says has passed.
pub struct Pass {
    /// The attempt.
    pub item: Item,
    /// psi' of the piece that the cheater lacks.
    pub low: Vec<u32>,
    /// psi of that piece.
    pub high: Vec<u32>,
}

/// A change of r, after a look at the other evaluator's shares of the first exchange.
pub type Look<'a> = Box<dyn FnMut(&[u8], &mut [u32]) + 'a>;
/// A change of the values and the tag of step 6 on an item.
pub type Six<'a> = Box<dyn FnMut(usize, &mut [u32], &mut Tag) + 'a>;

/// The cheater in one session.
pub struct Cheater<'a> {
    keys: &'a Keys,
    g: Vec<(u32, Vec<u8>)>,
    /// See [Look].
    pub look: Option<Look<'a>>,
    /// See [Six].
    pub six: Option<Six<'a>>,
    /// The plain messages that it received, by the number of the reply and the sender's place.
    pub heard: Vec<[Vec<u8>; 3]>,
    /// The rounding of each coordinate.
    pub rounding: Vec<u32>,
    /// The attempts.
    pub items: Vec<Item>,
    run: Option<Run>,
}

struct Run {
    session: Session,
    me: usize,
    mu: [u8; 64],
    first: View,
    view: View,
    top: View,
    adder: Option<Adder>,
    mac: Vec<u8>,
    tags: Vec<Tag>,
}

/// X'_j of an attempt under the given fields of the label of its masks.
pub fn commit_x(
    keys: &Keys,
    j: usize,
    mu: &[u8; 64],
    nu: u32,
    masks: (&View, &[u8; 64], u32, u32),
) -> Vec<u64> {
    let nonce = Nonce::expand(&keys.seeds[j], &keys.kd, mu, nu);
    commit_piece(&keys.public.a, &nonce, &Masks::expand(&keys.seeds[j], masks.0, masks.1, masks.2, masks.3))
}

/// The summand of seed j for one item of a session.
pub fn summand(keys: &Keys, kind: Kind, j: usize, mu: &[u8; 64], (nu, a): (u32, u32)) -> Vec<u64> {
    if kind == Kind::Attempts {
        return commit_x(keys, j, mu, nu, (&keys.kd, mu, nu, a));
    }
    let piece = Nonce::expand(&keys.seeds[j], &keys.kd, mu, nu);
    (0..1280).map(|i| piece.x(i)).collect()
}

fn words(bytes: &[u8]) -> Vec<u64> {
    read_words(bytes, &mut 0, bytes.len() / 8).expect("words")
}

fn bytes(words: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    words_bytes(words, &mut out);
    out
}

fn values(bytes: &[u8], at: &mut usize, count: usize) -> Option<(Vec<u32>, Tag)> {
    let v = unpack(bytes, at, count, 23).ok()?;
    *at += TAG_BYTES;
    Some((v, tags::decode(bytes.get(*at - TAG_BYTES..*at)?, 0)?))
}

impl<'a> Cheater<'a> {
    /// A cheater on these keys, which takes these values as the roundings of nonces.
    pub fn new(keys: &'a Keys, g: &[(u32, Vec<u8>)]) -> Cheater<'a> {
        let g = g.to_vec();
        Cheater { keys, g, look: None, six: None, heard: vec![], rounding: vec![], items: vec![], run: None }
    }

    fn shift(&self, nu: u32) -> Vec<u64> {
        shift(&self.keys.public.a, &self.g.iter().find(|g| g.0 == nu).expect("a rounding").1)
    }

    /// The adder of its role, on r as the play leaves it.
    fn adder(&mut self, run: &Run, early: &[u8]) -> Adder {
        let (s, keys) = (&run.session, self.keys);
        let which = s.adder_plan().expect("a plan");
        let (b, width, attempts) = (plan_of(which).low, plan_of(which).width(), s.kind == Kind::Attempts);
        let indices = |j: usize| -> Vec<u32> {
            s.items
                .iter()
                .flat_map(|&at| summand(keys, s.kind, j, &run.mu, at))
                .map(|x| index(x, b))
                .collect()
        };
        let (dealer, fourth) = (indices(s.roles[0]), indices(s.fourth()));
        let mut r: Vec<u32> =
            (0..dealer.len()).map(|c| dealer[c] + fourth[c] + 1 + attempts as u32).collect();
        if attempts {
            let shifts = s.items.iter().flat_map(|&(nu, _)| self.shift(nu));
            r.iter_mut().zip(shifts).for_each(|(v, x)| *v += index(x, b));
        }
        if let Some(look) = &mut self.look {
            look(early, &mut r);
        }
        let other = s.roles[3 - run.me];
        let (own, r, n) = (slice(&indices(other), width), slice(&r, width), r.len() / 64);
        if run.me == 1 {
            Adder::new(which, Role::First, n, keys.seeds[other], [0; 32], own, vec![], r)
        } else {
            Adder::new(which, Role::Second, n, [0; 32], keys.seeds[other], vec![], own, r)
        }
    }

    /// The plain messages of the reply after delivery r, and whether its part has ended.
    fn step(
        &mut self,
        run: &mut Run,
        r: usize,
        sent: &View,
        early: &[u8],
    ) -> Result<([Vec<u8>; 3], bool), Abort> {
        let (keys, other, plain) = (self.keys, 3 - run.me, self.heard[r].clone());
        let peer = run.session.roles[other];
        let salt: Key = derive(&keys.pair[peer], b"proof-salt", &run.first);
        let mut out: [Vec<u8>; 3] = Default::default();
        if r == 0 {
            run.adder = Some(self.adder(run, early));
        }
        let adder = run.adder.as_mut().expect("an adder");
        let n = plan_of(run.session.adder_plan().expect("a plan"));
        let plane = run.session.items.len() * if run.session.kind == Kind::Nonces { 20 } else { 24 };
        if r <= E && run.me == 2 {
            adder.receive(words(&plain[0]));
        }
        if r == 0 {
            adder.deal_round(sent);
        } else if r <= E {
            adder.deal_products(r);
            adder.hear(r, &words(&plain[other]));
        }
        if r < E {
            out[other] = bytes(&adder.open(r + 1, &run.view));
        } else if r == E {
            run.top = run.view;
            let top = bytes(&adder.top(&run.top));
            let code = Code::new().number(run.me as u32).fixed(&run.top).fixed(&salt).string(&top);
            let pv = view(b"prover", &code.bytes);
            let rel = &adder.rel[if run.me == 1 { FIRST } else { SECOND }];
            let p = check::prove(&rel[0], &rel[1], plane, &keys.seeds[peer], &keys.pair[peer], &salt, &pv)?;
            out[other] = [&top[..], &p.levels.0].concat();
            out[0] = [&pv[..], &p.coins.0].concat();
        } else if r == E + 1 {
            adder.hear_top(&words(&plain[other][..8 * n.top * plane]));
            let dv = view(b"prover", &Code::new().number(0).fixed(&run.top).bytes);
            let (rel, seed) = (&adder.rel[DEALER][run.me - 1], &keys.seeds[peer]);
            let len = if run.me == 1 { check::COINS_LEN } else { check::levels_bytes(rel, plane) };
            let (pair, coins) = if run.me == 1 {
                (check::first(rel, plane, seed, &dv, &plain[0][..len])?, plain[0][..len].to_vec())
            } else {
                let dealer_salt = derive(seed, b"proof-salt", &run.first);
                let (pair, coins) = check::second(rel, plane, seed, &dealer_salt, &dv, &plain[0][..len])?;
                (pair, coins.0.clone())
            };
            run.mac = plain[0][len..len + 32].to_vec();
            let rest = plain[0][len + 32..].chunks(TAG_BYTES);
            run.tags = rest.map(|t| tags::decode(t, 0).expect("a tag")).collect();
            let used = view(b"coins-used", &Code::new().fixed(&keys.kd).string(&coins).bytes);
            out[other] = [&check::pair_bytes(&pair)[..], &used].concat();
        } else if r == E + 2 {
            out[other] = [bytes(&adder.eta_halves()), run.mac.clone()].concat();
        } else if r == E + 3 {
            self.rounding =
                adder.output(&words(&plain[other][..8 * n.top * plane])).ok_or(Abort::Malformed)?;
            if run.session.kind == Kind::Nonces {
                return Ok((out, true));
            }
            let six = self.prepare(run);
            if run.me == 2 {
                out[1] = six;
            }
        }
        Ok((out, r == if run.me == 1 { SIX } else { SEVEN }))
    }

    /// Algorithm 16 on each item, and the message of step 6.
    fn prepare(&mut self, run: &Run) -> Vec<u8> {
        let (keys, shown, mut out) = (self.keys, run.session.roles[3 - run.me], Vec::new());
        for (i, &at) in run.session.items.iter().enumerate() {
            let w1: Vec<u8> = self.rounding[1536 * i..1536 * (i + 1)].iter().map(|&v| v as u8).collect();
            let (c_tilde, c) = sign::challenge(&run.mu, &w1);
            let part = |j: usize| -> Vec<u32> {
                let xi = commit_xi(&summand(keys, Kind::Attempts, j, &run.mu, at));
                let cs2 = sign::times_c(&c, &keys.pieces[j]).1;
                (0..1536).map(|k| add(xi[k], mul(Q - 16, cs2[k]))).collect()
            };
            let mut own = commit_xi(&self.shift(at.0));
            for j in (0..4).filter(|&j| j != keys.me) {
                own = sum(&[&own, &part(j)]);
            }
            let (mut show, set) = (part(shown), &keys.key_tags[shown][run.session.roles[0]]);
            let mut tag = tags::prove(&run.tags[6 * i..6 * i + 6], set, &c, &[5, 6, 7, 8, 9, 10]);
            if let Some(six) = &mut self.six {
                six(i, &mut show, &mut tag);
            }
            pack(&show, 23, &mut out);
            tags::encode(&tag, &mut out);
            self.items.push(Item { at, c_tilde, c, own });
        }
        out
    }

    /// As E1: the values and the tag of step 6 on item i.
    pub fn step_six(&self, i: usize) -> Option<(Vec<u32>, Tag)> {
        values(&self.heard.get(SIX)?[2], &mut ((4416 + TAG_BYTES) * i), 1536)
    }

    /// As E2: the entries of step 7 that claim a pass.
    pub fn passes(&self) -> Vec<Pass> {
        let (mut out, mut at): (Vec<Pass>, usize) = (Vec::new(), 0);
        let Some(heard) = self.heard.get(SEVEN) else { return out };
        for item in &self.items {
            if out.iter().any(|p| p.item.at.0 == item.at.0) {
                continue;
            }
            let kind = heard[1][at];
            at += 1 + (kind == 0) as usize;
            let low = values(&heard[1], &mut at, if kind == 0 { 256 } else { 1536 }).expect("an entry").0;
            if kind == 2 {
                let high = values(&heard[1], &mut at, 1280).expect("an entry").0;
                out.push(Pass { item: item.clone(), low, high });
            }
        }
        out
    }
}

impl Seat for Cheater<'_> {
    fn answer(
        &mut self,
        request: &Request,
        approved: &[u8],
        early: &[Option<Reply>; 3],
    ) -> Result<Reply, Stop> {
        let keys = self.keys;
        let (v, d) = match request {
            Request::Next(v, d) => (v, d),
            Request::Start(session, _) | Request::Replay(session, _, _) => {
                let mu = sign::mu(&keys.tr(), approved);
                let me = session.roles.iter().position(|&p| p == keys.me).expect("a role");
                let (first, session) = (session.first_view(&keys.kd, &mu), session.clone());
                let (view, top, adder, mac, tags) = (first, first, None, vec![], vec![]);
                self.run = Some(Run { session, me, mu, first, view, top, adder, mac, tags });
                return Ok(Reply::default());
            }
        };
        let mut run = self.run.take().expect("a session");
        let (roles, me, sent) = (run.session.roles, run.me, run.view);
        let open = |from: usize, view: &View, m: Option<&Vec<u8>>| {
            let p = roles[from];
            m.map_or(Ok(vec![]), |m| decrypt_named(&keys.pair[p], &keys.names[p], view, p, keys.me, m))
        };
        let plain = [0, 1, 2].map(|from| open(from, &sent, d.inbox[from].as_ref()).expect("a true link"));
        let early = open(3 - me, v, early[3 - me].as_ref().and_then(|r| r.out[me].as_ref()))?;
        self.heard.push(plain);
        run.view = *v;
        let (out, done) = self.step(&mut run, self.heard.len() - 1, &sent, &early)?;
        let mut reply = Reply { done, ..Reply::default() };
        for to in (0..3).filter(|&to| !out[to].is_empty()) {
            let p = roles[to];
            reply.out[to] = Some(encrypt_named(&keys.pair[p], &keys.names[p], v, keys.me, p, &out[to]));
        }
        self.run = Some(run);
        Ok(reply)
    }
}

/// The sum of the pieces that a party holds.
pub fn held(keys: &Keys) -> Vec<Poly> {
    let pieces: Vec<&[u32]> = keys.pieces.iter().filter(|p| !p.is_empty()).map(|p| &p[..]).collect();
    polys(&sum(&pieces))
}

/// s1 from the piece of s1 that the party lacks.
pub fn with_s1_piece(keys: &Keys, piece: &[Poly]) -> Vec<Poly> {
    held(keys).iter().zip(piece).map(|(a, b)| minus(a, &scaled(b, -1))).collect()
}

/// s1 from the piece of s2 that the party lacks, and from t.
pub fn with_s2_piece(keys: &Keys, piece: &[Poly]) -> Option<Vec<Poly>> {
    let s2: Vec<Poly> = held(keys)[5..].iter().zip(piece).map(|(a, b)| minus(a, &scaled(b, -1))).collect();
    s1_from_s2(&keys.pk, &keys.t0, &s2)
}

/// The piece x from two values v + f c x and v + f c' x on one v.
pub fn from_two(f: i32, (c, one): (&Poly, &[u32]), (d, two): (&Poly, &[u32])) -> Option<Vec<Poly>> {
    let gap: Vec<Poly> = polys(one).iter().zip(polys(two)).map(|(a, b)| minus(a, &b)).collect();
    divide(&gap, &scaled(&minus(c, d), f))
}

/// Whether two values of step 6 on one attempt, under two challenges, give a forgery.
pub fn forges_by_six(keys: &Keys, one: (&Poly, &[u32]), two: (&Poly, &[u32])) -> bool {
    let s1 = from_two(-16, one, two).and_then(|piece| with_s2_piece(keys, &piece));
    s1.is_some_and(|s1| forges(&keys.pk, &s1))
}

/// t and the columns of A, all in the transform.
pub fn public(keys: &Keys) -> ([Poly; 6], [[Poly; 6]; 5]) {
    let (mut t, mut columns) = ([[0; 256]; 6], [[[0; 256]; 6]; 5]);
    mldsa::encode::pk_decode(mldsa::Set::MlDsa65, &keys.pk, &mut t);
    t.as_flattened_mut().iter_mut().zip(&keys.t0).for_each(|(v, &low)| *v = add(*v << 13, from_signed(low)));
    t.iter_mut().for_each(ntt);
    for j in 0..5 {
        let mut unit = [[0; 256]; 5];
        unit[j][0] = 1;
        keys.public.a.times(&unit, &mut columns[j]);
        columns[j].iter_mut().for_each(ntt);
    }
    (t, columns)
}

/// Whether two values of step 6 on one attempt give a forgery with no knowledge of the challenges. Their gap is
/// d (t - A s1 - h) for d = -16 (c - c') and the sum h of the held pieces of s2. These are six equations in R_q, linear
/// in d and in the five polynomials of d s1.
pub fn forges_by_gap(keys: &Keys, one: &[u32], two: &[u32]) -> bool {
    let ((t, a), mut h) = (public(keys), held(keys).split_off(5));
    let mut gap: Vec<Poly> = polys(one).iter().zip(polys(two)).map(|(x, y)| minus(x, &y)).collect();
    gap.iter_mut().chain(&mut h).for_each(ntt);
    let mut x = vec![[0; 256]; 6];
    for slot in 0..256 {
        let left = |i: usize| (0..5).map(move |j| sub(0, a[j][i][slot])).chain([sub(t[i][slot], h[i][slot])]);
        let Some(found) = solve((0..6).map(|i| left(i).chain([gap[i][slot]]).collect()).collect(), 6) else {
            return false;
        };
        (0..6).for_each(|j| x[j][slot] = found[j]);
    }
    x.iter_mut().for_each(intt);
    divide(&x[..5], &x[5]).is_some_and(|s1| forges(&keys.pk, &s1))
}

/// Whether some two entries of step 7, read as two responses on one nonce, give a forgery.
pub fn forges_by_seven(keys: &Keys, one: &[Pass], two: &[Pass]) -> bool {
    let pair = |a: &Pass, b: &Pass| from_two(8, (&a.item.c, &a.high), (&b.item.c, &b.high));
    let wins = |piece: Vec<Poly>| forges(&keys.pk, &with_s1_piece(keys, &piece));
    one.iter().any(|a| two.iter().any(|b| pair(a, b).is_some_and(wins)))
}
