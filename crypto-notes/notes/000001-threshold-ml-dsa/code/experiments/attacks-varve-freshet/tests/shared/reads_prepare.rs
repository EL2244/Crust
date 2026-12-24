//! The preparation of Freshet under a corrupt coordinator, round by round, and what a thief computes from the wire.
//! Parties run the calls of the crate. A play that includes this file also includes a module memory with the call
//! within, shared/reads_slots.rs as short, and the drivers of the crate's tests as common and support.
#![allow(dead_code)]
use crate::common::lie::{column_at, record_at};
use crate::common::{Committee, FIRST, Session, finalize, message, notarize, open};
use crate::memory::within;
use crate::short::{gap, places_right, round};
use crate::support::{group, kem_seed};
use attacks_varve_freshet::key::{passes, public, signs, slots};
use freshet::holding::carry;
use freshet::prepare::coordinator::{Checking, card, lives, relay};
use freshet::prepare::deal::{self, Dealing, Points};
use freshet::prepare::lot::{self, MINUS, Sorted};
use freshet::prepare::party::{
    Checked, Columns, Deal, DealEchoed, Dealt, Opened, PlanEchoed, Spared, hello, table,
};
use freshet::prepare::shape::{KEM_LEN, SEED};
use freshet::prepare::{Group, Shape, label};
use freshet::setting::{KEY_FIRST, KEY_SECOND, NONCE_FIRST};
use freshet::steer::Steer;
use freshet::table::{Entry, NONE, extension};
use freshet::{Abort, Carded, Claim, Digest, FINAL_LEN, Holding, SALT_LEN, Table, stored};
use mldsa::ring::{add, add_assign, lifted, reduce_once, sub};
use mldsa::{Poly, Q, Set};
use nilas::certificate::Identity;
use nilas::vector::{K, Q_BITS, add_rotated, add_rotated_bits, dec_vector, get_vector, put_polys, rotate};
use quorum_lock::field::{Elem, decode};
use range_keys::share::{blend, lagrange};
use range_keys::wire::{get_values, seed_bytes};
use std::collections::BTreeMap;

/// The states of the parties, with nothing for a party whose part has ended.
pub type States<S> = Vec<Option<S>>;

fn each<P, Q, R: Default>(
    states: States<P>,
    call: impl Fn(usize, P) -> Result<(Q, R), Abort>,
) -> (States<Q>, Vec<R>) {
    let one = |(i, state): (usize, Option<P>)| match state.map(|p| within(i as u16, || call(i, p))) {
        Some(Ok((next, reply))) => (Some(next), reply),
        _ => (None, R::default()),
    };
    (1..).zip(states).map(one).unzip()
}

/// What passes over the links, and what the corrupt parties know of their own dealings.
pub struct Wire<'a> {
    pub c: &'a Committee,
    pub g: Group,
    pub shape: Shape,
    pub corrupt: Vec<usize>,
    pub lives: Vec<u8>,
    pub sid: Digest,
    pub joins: Vec<Vec<u8>>,
    pub invites: Vec<Vec<u8>>,
    pub deals: Vec<Deal>,
    /// The values at zero of the dealings that the adversary made.
    pub own: BTreeMap<usize, Vec<u32>>,
}

/// The fresh seed of party i for a round, and its lasting secret. Only the party's own calls and named events read them.
pub fn seed(c: &Committee, round: u64, i: usize) -> [u8; 64] {
    c.seeds.get("prepare", i, round)
}

pub fn lasting(c: &Committee, i: usize) -> [u8; 32] {
    c.seeds.get("lasting", i, 0)
}

/// Rounds 1 to 3. "after" runs after each.
pub fn start<'a>(
    c: &'a Committee,
    shape: Shape,
    corrupt: &[usize],
    after: &mut dyn FnMut(usize),
) -> (Wire<'a>, States<Dealt>) {
    let g = group(c);
    let all = c.all().iter().map(|_| Some(())).collect();
    let (p, hellos) = each(all, |i, ()| hello(&g, i, &seed(c, 1, i), &lasting(c, i)));
    after(1);
    let lives = lives(&g, &hellos);
    let (p, joins) = each(p, |i, p| {
        let (next, keys, body) = p.join(&g, &shape, &lives, &seed(c, 2, i), &lasting(c, i))?;
        Ok((next, [keys, c.sign(i, &body)].concat()))
    });
    after(2);
    let invites = Checking::new(&g, &shape, &lives, &joins).unwrap().1;
    let (p, dealt) = each(p, |i, p| {
        let drawn = p.draw(&g, &invites[i - 1], &seed(c, 3, i), &lasting(c, i))?;
        let zero = corrupt.contains(&i).then(|| (i, drawn.dealing.low[0].clone()));
        let (next, deal) = drawn.seal(&g)?;
        Ok((next, Some((deal, zero))))
    });
    after(3);
    let (deals, own): (_, Vec<_>) = dealt.into_iter().flatten().unzip();
    let (sid, own) =
        (label::session(&g.name(), &lives, &shape.encode()), own.into_iter().flatten().collect());
    (Wire { c, g, shape, corrupt: corrupt.to_vec(), lives, sid, joins, invites, deals, own }, p)
}

/// The first decision.
pub struct Decision {
    pub counted: Vec<u8>,
    pub deal: Digest,
    pub sorted: Vec<Sorted>,
}

/// The second decision.
pub struct Planned {
    pub makers: Vec<u8>,
    pub passing: Vec<u8>,
    pub digest: Digest,
}

/// The values at zero of polynomials of degree f, from the first f + 1 replies that came.
pub fn decoded(g: &Group, replies: &[Vec<u8>], count: usize) -> Option<Vec<u32>> {
    let rows = (1..).zip(replies).filter_map(|(l, reply)| Some((l, get_values(reply, count).ok()?)));
    let (points, rows): (Vec<u32>, Vec<_>) = rows.take(g.setting.f + 1).unzip();
    (points.len() > g.setting.f).then(|| blend(&rows, &lagrange(&points, 0), 0, count))
}

impl Wire<'_> {
    fn header(&self, i: usize) -> &[u8] {
        &self.deals[i - 1].front[..self.g.header_len()]
    }

    /// The key that l posted for dealer i.
    pub fn posted(&self, l: usize, i: usize) -> &[u8] {
        &self.joins[l - 1][KEM_LEN * (i - 1 - usize::from(i > l))..][..KEM_LEN]
    }

    /// A dealing of the adversary in the name of i, sealed under the one-time key of this seed.
    pub fn deal_as(&mut self, i: usize, once: &[u8; 32]) {
        let (g, shape, sid, n) = (&self.g, &self.shape, &self.sid, self.g.setting.n);
        let (coins, fresh) = label::dealer(&[1; 64], &[1; 32], sid, &[], 32 * n, deal::fresh_count(g, shape));
        let coins = coins.as_chunks::<32>().0;
        let seal = |l| kem::encapsulate(kem::Set::MlKem1024, self.posted(l, i), &coins[l - 1]).unwrap();
        let keys: BTreeMap<_, _> = (1..=n).filter(|&l| l != i).map(|l| (l, seal(l))).collect();
        let (count, name) = (shape.low(g) + shape.high(g), i as u8);
        let mut dealing = Dealing::new(g, shape, sid, name, &fresh);
        for &l in &g.low_base(i)[1..] {
            dealing.add_stream(label::stream(sid, name, l as u8, &keys[&(l as usize)].1, count));
        }
        let mut front = [label::digests(&dealing.digests), label::back(&dealing.back)].concat();
        let (mut roots, mut parcels) = (Vec::new(), Vec::new());
        for l in 1..=n {
            let (points, secret) = (dealing.points(g, i, l), keys.get(&l).map_or(coins[l - 1], |k| *k.1));
            let sieve = label::sieve(sid, name, l as u8, &secret);
            roots.extend(label::root(&deal::leaves(g, shape, &sieve, &points.high)));
            let stream = label::stream(sid, name, l as u8, &secret, count);
            let parcel = keys.get(&l).map(|k| deal::parcel(&k.0, &points, stream, g.streams(i, l)));
            let digest = |p: &Vec<u8>| label::parcel(&label::key(self.posted(l, i)), p);
            front.extend(parcel.as_ref().map_or([0; 64], digest));
            parcels.push(parcel.unwrap_or_default());
        }
        front.extend(roots);
        dealing.close(g, shape, sid, name, &mut front);
        let once = Identity::from_seed(Set::MlDsa87, once).unwrap();
        let seal = once.sign(&deal::DEAL, &label::header(sid, name, &front), &[0; 32]).unwrap();
        let front = [&front, once.public_key(), &seal, &dealing.digests].concat();
        self.own.insert(i, dealing.low[0].clone());
        self.deals[i - 1] = Deal { front, back: dealing.back.clone(), parcels };
    }

    /// Round 4. It gives the dealers on which all parties that replied said good.
    pub fn check(&self, states: States<Dealt>) -> (States<Checked>, Vec<u8>) {
        let (states, verdicts) = each(states, |l, mut p| {
            for (i, deal) in (1..).zip(&self.deals) {
                p.take(&self.g, i, &deal.front, &deal.parcels[l - 1])?;
            }
            Ok(p.check())
        });
        let good = |i: &usize| verdicts.iter().all(|v| v.is_empty() || v[i - 1] == 0);
        (states, self.c.all().into_iter().filter(good).map(|i| i as u8).collect())
    }

    /// What a salt makes of the lots of these dealers.
    pub fn decide(&self, salt: u8, counted: &[u8]) -> Decision {
        let headers = counted.iter().flat_map(|&i| label::header(&self.sid, i, self.header(i.into())));
        let deal = label::deal(&self.sid, &[&[salt; 32], counted].concat(), &headers.collect::<Vec<_>>());
        Decision {
            counted: counted.to_vec(),
            deal,
            sorted: lot::sort_all(&self.g, &self.shape, &deal, counted),
        }
    }

    /// Round 5.
    pub fn echo(
        &self,
        states: States<Checked>,
        salt: u8,
        counted: &[u8],
    ) -> (States<DealEchoed>, Decision, Columns) {
        let (states, echoes) = each(states, |_, p| p.echo(&self.g, &[&[salt; 32], counted].concat()));
        (states, self.decide(salt, counted), relay(&self.g, &echoes))
    }

    /// Round 6, with the shares of spares and the columns that each party sends.
    pub fn spares(
        &self,
        states: States<DealEchoed>,
        tags: &Columns,
    ) -> (States<Spared>, Vec<(Vec<u8>, Columns)>) {
        each(states, |l, p| {
            p.spares(&self.g, &tags[l - 1]).map(|(next, reply, columns)| (next, (reply, columns)))
        })
    }

    /// Round 7, on a plan with these dealers. The makers rise.
    pub fn plan(
        &self,
        states: States<Spared>,
        d: &Decision,
        makers: &[usize],
        passing: &[usize],
    ) -> (States<PlanEchoed>, Planned, Columns) {
        let mut request = Vec::new();
        for k in 0..self.shape.keys() {
            let mut sum = [[0; 256]; K];
            for &i in makers {
                let at = self.shape.body_at(&self.g, d.sorted[i - 1].keys[k]);
                let body = get_vector(&self.deals[i - 1].back, at, Q_BITS).map(|p| p.map(reduce_once));
                add_rotated(&mut sum, &body, 0);
            }
            put_polys(&mut request, &sum, K, Q_BITS);
        }
        let [makers, passing] =
            [makers, passing].map(|list| list.iter().map(|&i| i as u8).collect::<Vec<_>>());
        request.extend([&makers[..], &passing].concat());
        let (states, echoes) = each(states, |_, p| p.echo(&self.g, &request));
        (states, Planned { makers, passing, digest: label::plan(&d.deal, &request) }, relay(&self.g, &echoes))
    }

    /// Round 8.
    pub fn open(&self, states: States<PlanEchoed>, tags: &Columns) -> (States<Opened>, Columns) {
        each(states, |l, p| p.open(&self.g, &tags[l - 1]))
    }

    /// Round 9, and the card of T vouches. A party with no holding gets a copy of another one, which no play uses.
    pub fn vouch(
        &self,
        states: States<Opened>,
        (d, p): (&Decision, &Planned),
        sent: &[(Vec<u8>, Columns)],
        opened: &Columns,
    ) -> Option<Session> {
        let (c, g, shape, sid, bits) = (self.c, &self.g, &self.shape, &self.sid, self.g.setting.bits);
        let lots = shape.keys() * p.makers.len();
        let values = decoded(g, opened, SEED * (lots + p.passing.len()))?;
        let mut request: Vec<u8> = (0..lots).flat_map(|x| seed_bytes(&values, SEED * x)).collect();
        let steer = Steer::new(&g.basis.a);
        for v in 0..shape.views {
            if v >= shape.nonces(g, p.passing.len()) {
                Entry::put_none(&mut request);
                continue;
            }
            let mut sum = [[0; 256]; K];
            for (j, spin) in label::spins(&p.digest, v, g.setting.f + 1).into_iter().enumerate() {
                let (i, a) = lot::place(g, &d.sorted, &p.passing, v, j);
                let at = lots + p.passing.iter().position(|&x| x == i).unwrap();
                let back = &self.deals[i as usize - 1].back;
                let listed = &back[shape.listed_at(g, a)..shape.listed_at(g, a + 1)];
                let opening = label::listed(sid, i, a, &seed_bytes(&values, SEED * at), listed);
                let mut image = get_vector(back, shape.body_at(g, a), bits);
                add_rotated_bits(&mut image, &label::cover(sid, i, a, &opening, bits), MINUS, bits);
                add_rotated_bits(&mut sum, &image, spin, bits);
            }
            steer.entry(v as u32, &dec_vector(&sum, bits), 16).put(&mut request);
        }
        let (done, vouches) = each(states, |l, p| {
            let column = |(_, columns): &(_, Columns)| columns.get(l - 1).cloned().unwrap_or_default();
            let columns: Columns = sent.iter().map(column).collect();
            let done = p.vouch(g, &request, &columns, &seed(c, 9, l), &lasting(c, l))?;
            let vouch = c.sign(l, &done.body);
            Ok((done, vouch))
        });
        let first = done.iter().flatten().next()?;
        let own = &first.table;
        let entries = &request[request.len() - freshet::table::ENTRY_LEN * shape.views..];
        let table = table(g, shape, &p.digest, own.terms.keys.clone(), &own.base, entries).unwrap();
        let carded =
            Carded::check(&c.setting, &c.members, c.setting.t, &card(g, &table, &vouches, c.setting.t).ok()?);
        let load =
            |done: &_| stored::load(&table, stored::seal(done)[0].into(), &stored::seal(done)).unwrap();
        let holdings = done.iter().map(|done| load(done.as_ref().unwrap_or(first))).collect();
        Some(Session { table, holdings, carded: carded.unwrap() })
    }

    /// The points of l in the dealing of i, under a seed for the key that l made for i.
    pub fn parcel(&self, i: usize, l: usize, seed: &[u8; 64]) -> Option<Points> {
        let parcel = &self.deals[i - 1].parcels[l - 1];
        Some(deal::receive(&self.g, &self.shape, &self.sid, i, l, self.header(i), parcel, seed).ok()?.0)
    }

    /// The points of degree f that the corrupt parties hold in the dealing of an honest party.
    fn corrupt_points(&self, i: usize) -> (Vec<u32>, Vec<Vec<u32>>) {
        let point =
            |&l: &usize| (l as u32, self.parcel(i, l, &kem_seed(self.c, &self.sid, l, i)).unwrap().low);
        self.corrupt.iter().map(point).unzip()
    }

    /// Whether these values at zero give the digest that dealer i listed for its first key lot.
    fn fits(&self, i: usize, zero: &[u32]) -> bool {
        let drawn = label::draw(&self.sid, i as u8, 0, &seed_bytes(zero, 0), &KEY_FIRST, &KEY_SECOND);
        let front = &self.deals[i - 1].front;
        let at = front.len() - 64 * self.shape.key_lots();
        label::commit(&self.sid, i as u8, 0, &seed_bytes(&drawn.values, 0)).0 == front[at..at + 64]
    }

    /// The values at zero of each dealing that the adversary made, or that one of the candidates for the points of l
    /// opens beside the points of the corrupt parties.
    pub fn zeros(&self, l: usize, candidates: impl Fn(usize) -> Vec<Vec<u32>>) -> BTreeMap<usize, Vec<u32>> {
        let mut out = self.own.clone();
        for i in self.c.all().into_iter().filter(|i| !self.own.contains_key(i)) {
            let (mut at, mut rows) = self.corrupt_points(i);
            at.push(l as u32);
            let weights = lagrange(&at, 0);
            for candidate in candidates(i) {
                rows.push(candidate);
                let zero = blend(&rows, &weights, 0, self.shape.low(&self.g));
                rows.pop();
                if self.fits(i, &zero) {
                    out.insert(i, zero);
                }
            }
        }
        out
    }

    /// The first part of lot a of dealer i, from its seed.
    pub fn lot(&self, i: usize, a: usize, seed: &[u8]) -> [Poly; 5] {
        let key = a < self.shape.key_lots();
        let (one, two) =
            if key { (KEY_FIRST, KEY_SECOND) } else { (NONCE_FIRST, self.g.setting.nonce_second) };
        label::draw(&self.sid, i as u8, a, seed, &one, &two).x1.map(|p| lifted(&p))
    }

    /// The sum of the lots for the first key that the makers with open dealings kept.
    pub fn key(&self, d: &Decision, p: &Planned, zeros: &BTreeMap<usize, Vec<u32>>) -> [Poly; 5] {
        let mut s1 = [[0; 256]; 5];
        for (i, zero) in zeros.iter().filter(|(i, _)| p.makers.contains(&(**i as u8))) {
            let a = d.sorted[i - 1].keys[0];
            let part = self.lot(*i, a, &seed_bytes(zero, SEED * a));
            (0..5).for_each(|r| add_assign(&mut s1[r], &part[r]));
        }
        s1
    }

    /// The same for nonce v.
    pub fn nonce(&self, d: &Decision, p: &Planned, zeros: &BTreeMap<usize, Vec<u32>>, v: usize) -> [Poly; 5] {
        let mut y = [[0; 256]; 5];
        for (j, spin) in label::spins(&p.digest, v, self.g.setting.f + 1).into_iter().enumerate() {
            let (i, a) = lot::place(&self.g, &d.sorted, &p.passing, v, j);
            if let Some(zero) = zeros.get(&i.into()) {
                let part = self.lot(i.into(), a, &seed_bytes(zero, SEED * a));
                (0..5).for_each(|r| add_assign(&mut y[r], &rotate(&part[r], spin)));
            }
        }
        y
    }
}

/// The share of the first key in the bytes of a holding.
pub fn key_share(table: &Table, holding: &Holding) -> Vec<u32> {
    get_values(&holding.bytes()[97..97 + table.setting.share_len()], 256 * table.setting.groups).unwrap()
}

/// The share of the nonce of the view at this place.
pub fn nonce_share(table: &Table, holding: &Holding, place: usize) -> Vec<u32> {
    let end = record_at(table, place + 1);
    get_values(&holding.bytes()[end - table.setting.share_len()..end], 256 * table.setting.groups).unwrap()
}

/// The judge: the value that the shares of these holders give.
pub fn truth(s: &Session, holders: &[usize], share: impl Fn(&Holding) -> Vec<u32>) -> [Poly; 5] {
    let some = &holders[..s.table.setting.degree + 1];
    slots(&s.table.setting, some, &some.iter().map(|&i| share(&s.holdings[i - 1])).collect::<Vec<_>>())
}

/// The places of the views that have a nonce.
pub fn served(table: &Table) -> Vec<usize> {
    (0..table.terms.views).filter(|&v| table.nonce(v) != NONE).collect()
}

/// The finalization that these shares in clear give, if the verifiers take it. With e points, the high bits in the
/// table pick among the responses near the rounded one.
pub fn signed(
    s: &Session,
    m: &[u8],
    notarization: &[u8],
    points: &[usize],
    shares: &[Vec<u32>],
) -> Option<Vec<u8>> {
    let (st, key) = (&s.table.setting, &s.table.keys[0]);
    let claim = Claim::read(st, m, &notarization[..st.claim_len()]).unwrap();
    let salt =
        freshet::label::salt(&freshet::label::digest(&claim.tab, m), &notarization[64..st.claim_len()]);
    let ch = claim.accept().challenge(&s.table).unwrap();
    let shifted = |mut z: [Poly; 5]| {
        let (a, b) = (ch.entry.shift as usize % 512, ch.entry.shift as usize / 512);
        z[0][a % 256] = if a >= 256 { sub(z[0][a % 256], 1) } else { add(z[0][a % 256], 1) };
        z[1][b] = add(z[1][b], 1);
        z
    };
    let make = |z| {
        let mut out = [&salt[..], &[0; FINAL_LEN - SALT_LEN]].concat();
        let made = key.assemble(&ch.c_tilde, &shifted(z), &ch.entry.w1, &mut out[SALT_LEN..]);
        (made && passes(&s.carded, m, &out)).then_some(out)
    };
    let rounded = round(st, points, shares, &[[0; 256]; 5]);
    if points.len() != st.degree {
        return make(rounded.best);
    }
    let mut w = [[0; 256]; K];
    key.estimate_for(&ch.c, &shifted(rounded.best), &mut w);
    let goal = std::array::from_fn(|j| sub(ch.entry.w1[0][j] * ((Q - 1) / 16), w[0][j]));
    rounded.answered(key, &goal, 8009.0 * ((st.f + 1) as f64).sqrt(), make)
}

/// A proposal: view and note, then the view of the parent and a payload.
pub fn proposal(view: u64, parent: u64, payload: &[u8]) -> Vec<u8> {
    message(view, &[&parent.to_be_bytes(), payload].concat())
}

/// The first view has a finalization that only the thief holds, whose parent is the block of the view before. The
/// parties that cast no finalize vote there time out. A cheater leads the next view and proposes on the same parent,
/// and an honest holder votes only on a nullification of the first view. It tells whether the rival block gets a
/// finalization. A nullify vote is a model: a signature on kind 1 and the view.
pub fn rival(
    c: &Committee,
    s: &mut Session,
    cheaters: &[usize],
    finalized: &[usize],
    holders: &[usize],
) -> bool {
    let free = |i: &usize| cheaters.contains(i) || !finalized.contains(i);
    let who: Vec<usize> = c.all().into_iter().filter(free).take(c.setting.t).collect();
    let body = [&[1][..], &FIRST.to_be_bytes()].concat();
    let nullification = c.list(&who, |_| body.clone());
    let votes =
        |i: &usize| cheaters.contains(i) || c.members.check(&c.setting, &body, c.setting.t, &nullification);
    let voters: Vec<usize> = holders.iter().copied().filter(votes).collect();
    let m = proposal(FIRST + 1, FIRST - 1, b"a rival");
    notarize(c, s, &m, &voters, |_, _| ()).is_some_and(|(notarization, _)| {
        let made = finalize(c, s, &m, &open(c, &m, &notarization), &voters, |_, _| ()).unwrap();
        passes(&s.carded, &m, &made.bytes)
    })
}

/// Rounds 1 to 9 in a row, with the cheaters and one honest dealer as makers, and these passing dealers.
pub fn with_makers<'a>(
    c: &'a Committee,
    shape: Shape,
    corrupt: &[usize],
    honest: usize,
    passing: &[usize],
) -> (Wire<'a>, Decision, Planned, Session) {
    let makers: Vec<_> = c.all().into_iter().filter(|i| corrupt.contains(i) || *i == honest).collect();
    let (wire, p) = start(c, shape, corrupt, &mut |_| ());
    let (p, counted) = wire.check(p);
    let (p, decision, tags) = wire.echo(p, 1, &counted);
    let (p, sent) = wire.spares(p, &tags);
    let (p, plan, tags) = wire.plan(p, &decision, &makers, passing);
    let (p, opened) = wire.open(p, &tags);
    let s = wire.vouch(p, (&decision, &plan), &sent, &opened).unwrap();
    (wire, decision, plan, s)
}

/// One calm view at this place. It gives what anyone reads off signature and table: c, and z less the public shift.
pub fn calm(c: &Committee, s: &mut Session, place: usize) -> (Poly, [Poly; 5]) {
    let (m, voters) = (message(FIRST + place as u64, b"block"), &c.all()[..c.setting.t]);
    let opened = open(c, &m, &notarize(c, s, &m, voters, |_, _| ()).unwrap().0);
    let bytes = finalize(c, s, &m, &opened, voters, |_, _| ()).unwrap().bytes;
    let (mut z, mut hints) = ([[0; 256]; 5], [[false; 256]; K]);
    assert!(mldsa::encode::sig_decode(Set::MlDsa65, &bytes[SALT_LEN..], &mut z, &mut hints));
    let ch = opened.challenge(&s.table).unwrap();
    let (a, b) = (ch.entry.shift as usize % 512, ch.entry.shift as usize / 512);
    z[0][a % 256] = if a >= 256 { add(z[0][a % 256], 1) } else { sub(z[0][a % 256], 1) };
    z[1][b] = sub(z[1][b], 1);
    (ch.c, z)
}

/// What shares of the first key at these parties give: rounding about a centre, a search on the public key, and a
/// forgery for this view. A place is right if the coefficient is true in all five elements.
pub fn from_shares(s: &Session, at: &[usize], about: &[Poly; 5], deviation: f64, view: u64) -> String {
    let (st, m) = (&s.table.setting, message(view, b"a block with no vote"));
    let shares: Vec<_> = at.iter().map(|&i| key_share(&s.table, &s.holdings[i - 1])).collect();
    let rounded = round(st, at, &shares, about);
    let all: Vec<usize> = (1..=st.n).collect();
    let right = places_right(&rounded.best, &truth(s, &all, |h| key_share(&s.table, h)));
    let gain = match rounded.fitted(public(&s.table.terms, &m), deviation) {
        Some(s1) => format!("a forgery passes: {}", signs(&s.carded, &s1, &m)),
        None if gap(st, at) < 1.5 => "the shares say nothing".into(),
        None => "the search gives up".into(),
    };
    let gap = if at.len() > st.degree { "one solution".into() } else { format!("gap {:.0}", gap(st, at)) };
    format!("{gap}, {right} of 256 places right by rounding, {gain}")
}

/// The value at X = 0 of the column of the second lock in the first view.
pub fn second_key(table: &Table, holding: &Holding) -> Elem {
    let s = &table.setting;
    let column = decode(holding.bytes(), record_at(table, 0) + column_at(s, 3), s.t).unwrap();
    carry(&column, &extension(s, &table.base)[0])
}
