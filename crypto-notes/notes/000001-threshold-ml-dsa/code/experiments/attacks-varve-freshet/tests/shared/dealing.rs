//! The preparation of Freshet round by round, with a coordinator that the adversary may run. A play that includes this
//! file also includes the drivers of the crate's own tests, as common and support. Rings, keys and tests have their
//! true sizes. Sessions are short, all have 1 to 4 spare nonce lots in place of 48, some have fewer than 15 spare key
//! lots, and tables take 2 or 4 of the 16 sets of shifts.
#![allow(dead_code)]
use crate::common::{Committee, Session, finalize, message, notarize, open};
use crate::support::{Made, group, join, split};
use freshet::prepare::coordinator::{Checking, Examined, Fault, Judging, card, lives, relay};
use freshet::prepare::deal::{self, Dealing, Points};
use freshet::prepare::label::{self, Link};
use freshet::prepare::party::{Checked, Deal, DealEchoed, Dealt, Joined, Opened, PlanEchoed, Spared, hello};
use freshet::prepare::shape::{ECHO_LEN, KEM_LEN, OPENING_LEN, SEED};
use freshet::prepare::{Group, Shape, lot};
use freshet::steer::Steer;
use freshet::table::{Entry, NONE};
use freshet::{Abort, Digest, stored};
use mldsa::Poly;
use mldsa::ring::add_assign;
use nilas::vector::{K, Q_BITS, VecK, add_rotated, add_rotated_bits, dec_vector, get_vector, put_polys};
use range_keys::decode::robust;
use range_keys::wire::{get_values, seed_bytes};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

pub type States<P> = Vec<Option<P>>;
/// One string for each party, empty where nothing is sent.
pub type Each = Vec<Vec<u8>>;

const KEM: kem::Set = kem::Set::MlKem1024;

/// Calls on each item, on four threads.
pub fn side_by_side<P: Send, T: Send>(items: Vec<P>, call: impl Fn(P) -> T + Sync) -> Vec<T> {
    let (count, work) = (items.len(), Mutex::new(items.into_iter().enumerate()));
    let done = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some((k, item)) = { work.lock().unwrap().next() } {
                    let value = call(item);
                    done.lock().unwrap().insert(k, value);
                }
            });
        }
    });
    let done = done.into_inner().unwrap();
    assert_eq!(done.len(), count);
    done.into_values().collect()
}

/// All that has been sent in a session, and the secrets of the corrupt parties.
pub struct World<'a> {
    pub c: &'a Committee,
    pub g: Group,
    pub shape: Shape,
    pub corrupt: Vec<usize>,
    pub lives: Vec<u8>,
    pub sid: Digest,
    pub joins: Each,
    pub invitations: Each,
    pub deals: Vec<Option<Deal>>,
    /// The polynomials of the corrupt dealers.
    pub dealings: BTreeMap<usize, Dealing>,
    /// The refusals of honest parties.
    pub refused: Vec<(usize, Abort)>,
}

impl<'a> World<'a> {
    fn seed(&self, round: u64, i: usize) -> [u8; 64] {
        self.c.seeds.get("prepare", i, 16 * u64::from(self.shape.attempt) + round)
    }

    fn lasting(&self, i: usize) -> [u8; 32] {
        self.c.seeds.get("lasting", i, 0)
    }

    /// The seed of a step and the lasting secret of a corrupt party.
    pub fn own(&self, round: u64, i: usize) -> ([u8; 64], [u8; 32]) {
        assert!(self.corrupt.contains(&i), "party {i} is honest");
        (self.seed(round, i), self.lasting(i))
    }

    pub fn honest(&self) -> Vec<usize> {
        self.c.all().into_iter().filter(|i| !self.corrupt.contains(i)).collect()
    }

    pub fn to_all(&self, request: &[u8]) -> Each {
        vec![request.to_vec(); self.c.setting.n]
    }

    /// One round. A party that gets no request keeps silent and drops out.
    pub fn step<P: Send, Q: Send>(
        &mut self,
        states: States<P>,
        requests: &Each,
        call: impl Fn(&World, usize, P, &[u8]) -> Result<(Q, Vec<u8>), Abort> + Sync,
    ) -> (States<Q>, Each) {
        let asked = |(i, state): (usize, Option<P>)| {
            let state = state.filter(|_| !requests[i - 1].is_empty())?;
            Some(call(self, i, state, &requests[i - 1]))
        };
        let moves = side_by_side((1..).zip(states).collect(), asked);
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (i, moved) in (1..).zip(moves) {
            if let Some(Err(why)) = &moved {
                self.refused.extend((!self.corrupt.contains(&i)).then_some((i, *why)));
            }
            let (state, reply) = moved.and_then(Result::ok).unzip();
            next.push(state);
            replies.push(reply.unwrap_or_default());
        }
        (next, replies)
    }

    /// Rounds 1 and 2 among all parties, and the invitations that the crate's coordinator forms.
    pub fn start(c: &'a Committee, shape: Shape, corrupt: &[usize]) -> (World<'a>, States<Joined>, Checking) {
        let (g, corrupt, n) = (group(c), corrupt.to_vec(), c.setting.n);
        let (lives_, joins, invitations, deals) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (dealings, refused) = (BTreeMap::new(), Vec::new());
        let mut w = World {
            c,
            g,
            shape,
            corrupt,
            lives: lives_,
            sid: [0; 64],
            joins,
            invitations,
            deals,
            dealings,
            refused,
        };
        let greet = |w: &World, i, (), _: &[u8]| hello(&w.g, i, &w.seed(1, i), &w.lasting(i));
        let (p, hellos) = w.step(vec![Some(()); n], &w.to_all(&[0]), greet);
        w.lives = lives(&w.g, &hellos);
        w.sid = label::session(&w.g.name(), &w.lives, &w.shape.encode());
        let (p, joins) = w.step(p, &w.to_all(&w.lives), |w, i, p, m| {
            let (next, keys, body) = p.join(&w.g, &w.shape, m, &w.seed(2, i), &w.lasting(i))?;
            Ok((next, [keys, w.c.sign(i, &body)].concat()))
        });
        let (checking, invitations) = Checking::new(&w.g, &w.shape, &w.lives, &joins).unwrap();
        (w.joins, w.invitations) = (joins, invitations);
        (w, p, checking)
    }

    /// Round 3 on the invitations. Each corrupt dealer may change its polynomials before it seals them.
    pub fn deal(
        &mut self,
        p: States<Joined>,
        cheat: impl Fn(&World, usize, &mut Dealing) + Sync,
    ) -> States<Dealt> {
        let kept = Mutex::new(BTreeMap::new());
        let (p, _) = self.step(p, &self.invitations.clone(), |w, i, p, m| {
            let mut drawn = p.draw(&w.g, m, &w.seed(3, i), &w.lasting(i))?;
            if w.corrupt.contains(&i) {
                cheat(w, i, &mut drawn.dealing);
                let d = &drawn.dealing;
                let (digests, back) = (d.digests.clone(), d.back.clone());
                kept.lock()
                    .unwrap()
                    .insert(i, Dealing { low: d.low.clone(), high: d.high.clone(), digests, back });
            }
            Ok((drawn.seal(&w.g)?, Vec::new()))
        });
        self.dealings = kept.into_inner().unwrap();
        let (p, deals): (Vec<_>, Vec<_>) = p.into_iter().map(Option::unzip).unzip();
        self.deals = deals;
        p
    }

    pub fn of(&self, i: usize) -> &Deal {
        self.deals[i - 1].as_ref().unwrap()
    }

    /// Round 4. Party l reads what "shown" gives for dealer i.
    pub fn check(
        &mut self,
        p: States<Dealt>,
        shown: impl Fn(&World, usize, usize) -> Option<(Vec<u8>, Vec<u8>)> + Sync,
    ) -> (States<Checked>, Each) {
        self.step(p, &self.to_all(&[0]), |w, l, mut p, _| {
            for i in w.c.all() {
                if let Some((front, parcel)) = shown(w, l, i) {
                    p.take(&w.g, i, &front, &parcel)?;
                }
            }
            Ok(p.check())
        })
    }

    /// The front of dealer i and its parcel for l, as they were sent.
    pub fn sent(&self, l: usize, i: usize) -> Option<(Vec<u8>, Vec<u8>)> {
        self.deals[i - 1].as_ref().map(|d| (d.front.clone(), d.parcels[l - 1].clone()))
    }

    pub fn echo(&mut self, p: States<Checked>, requests: &Each) -> (States<DealEchoed>, Each) {
        self.step(p, requests, |w, _, p, m| p.echo(&w.g, m))
    }

    /// Round 6. It gives the replies and, for each sender, its columns.
    pub fn spares(&mut self, p: States<DealEchoed>, tags: &Each) -> (States<Spared>, Each, Vec<Each>) {
        let (p, both) = self.step(p, tags, |w, _, p, m| {
            let (next, reply, columns) = p.spares(&w.g, m)?;
            Ok((next, join(&[&reply].into_iter().chain(&columns).map(|p| &p[..]).collect::<Vec<_>>())))
        });
        let parts = both.iter().map(|m| split(m, self.c.setting.n + 1));
        let (replies, columns) = parts.map(|mut parts| (parts.remove(0), parts)).unzip();
        (p, replies, columns)
    }

    /// The showings of the parties that are asked. Their states stay.
    pub fn show(&mut self, p: &States<Spared>, asked: &Each) -> Each {
        self.step(p.iter().map(Option::as_ref).collect(), asked, |w, _, p, m| Ok(((), p.show(&w.g, m)?))).1
    }

    pub fn plan(&mut self, p: States<Spared>, requests: &Each) -> (States<PlanEchoed>, Each) {
        self.step(p, requests, |w, _, p, m| p.echo(&w.g, m))
    }

    pub fn open(&mut self, p: States<PlanEchoed>, tags: &Each) -> (States<Opened>, Each) {
        self.step(p, tags, |w, _, p, m| p.open(&w.g, m))
    }

    /// Round 9, and the card. It gives nothing unless T parties vouch for one table.
    pub fn vouch(
        &mut self,
        p: States<Opened>,
        request: &[u8],
        columns: &[Each],
    ) -> Option<(Session, Vec<usize>)> {
        let (done, vouches) = self.step(p, &self.to_all(request), |w, i, p, m| {
            let sent: Each = columns.iter().map(|c| c[i - 1].clone()).collect();
            let done = p.vouch(&w.g, m, &sent, &w.seed(9, i), &w.lasting(i))?;
            let vouch = w.c.sign(i, &done.body);
            Ok((done, vouch))
        });
        let table =
            freshet::Table::decode(&self.g.setting, done.iter().flatten().next()?.table.bytes()).unwrap();
        let card = card(&self.g, &table, &vouches, self.g.setting.t).ok()?;
        let load = |(i, done): (usize, Option<_>)| stored::load(&table, i, &stored::seal(&done?)).ok();
        let holdings = (1..).zip(done).map(load).collect();
        Some(Made { table, holdings, card, named: Vec::new(), counted: Vec::new() }.session(self.c))
    }

    /// The key of l for dealer i, from its join.
    pub fn key(&self, l: usize, i: usize) -> &[u8] {
        &self.joins[l - 1][KEM_LEN * (i - 1 - usize::from(i > l))..][..KEM_LEN]
    }

    /// The link from a corrupt dealer to l, from the coins of its ciphertext.
    pub fn link(&self, i: usize, l: usize) -> Link {
        let ((seed, lasting), n) = (self.own(3, i), self.c.setting.n);
        let coins = label::dealer(&seed, &lasting, &self.sid, &self.invitations[i - 1], 32 * (n + 1), 0).0;
        let made = kem::encapsulate(KEM, self.key(l, i), coins[32 * (l - 1)..32 * l].try_into().unwrap());
        label::link(&self.sid, i as u8, l as u8, &made.unwrap().1)
    }

    /// The tags for l: those that parties sent, and those of all corrupt parties on this decision.
    pub fn tags(&self, echoes: &Each, l: usize, decision: &Digest) -> Vec<u8> {
        let mut tags = relay(&self.g, echoes).swap_remove(l - 1);
        for &i in self.corrupt.iter().filter(|&&i| i != l) {
            tags[ECHO_LEN * (i - 1)..ECHO_LEN * i].copy_from_slice(&label::echo(&self.link(i, l), decision));
        }
        tags
    }

    /// The points of l in the dealing of i, under the seed of the key to which i encapsulated.
    pub fn opened(&self, i: usize, l: usize, seed: &[u8; 64]) -> Option<Points> {
        let (header, parcel) = (&self.of(i).front[..self.g.header_len()], &self.of(i).parcels[l - 1]);
        Some(deal::receive(&self.g, &self.shape, &self.sid, i, l, header, parcel, seed).ok()?.0)
    }

    /// The points of the corrupt party l in the dealing of i.
    pub fn points(&self, i: usize, l: usize) -> Points {
        let (seed, lasting) = self.own(2, l);
        let seed = label::kem_seed(&seed, &lasting, &self.sid, l as u8, i as u8);
        if i == l { self.dealings[&i].points(&self.g, i, i) } else { self.opened(i, l, &seed).unwrap() }
    }

    /// The request of round 5 and its digest.
    pub fn count(&self, salt: u8, counted: &[usize]) -> (Vec<u8>, Digest) {
        let request: Vec<u8> = [salt; 32].into_iter().chain(counted.iter().map(|&i| i as u8)).collect();
        let header = |&i: &usize| label::header(&self.sid, i as u8, &self.of(i).front[..self.g.header_len()]);
        let deal = label::deal(&self.sid, &request, &counted.iter().flat_map(header).collect::<Vec<_>>());
        (request, deal)
    }

    /// The lot that dealer i keeps for the one key of the session.
    pub fn kept(&self, deal: &Digest, i: usize) -> usize {
        lot::sort(&self.g, &self.shape, deal, i as u8).keys[0]
    }

    fn body(&self, i: usize, a: usize) -> &[u8] {
        &self.of(i).back[self.shape.body_at(&self.g, a)..self.shape.body_at(&self.g, a + 1)]
    }

    /// The sum of the bodies of the kept key lots.
    pub fn sum(&self, deal: &Digest, makers: &[usize]) -> VecK {
        let mut sum = [[0; 256]; K];
        for &i in makers {
            add_rotated(&mut sum, &get_vector(self.body(i, self.kept(deal, i)), 0, Q_BITS), 0);
        }
        sum
    }

    /// The request of round 7 and its digest.
    pub fn name(&self, deal: &Digest, sum: &VecK, makers: &[usize], passing: &[usize]) -> (Vec<u8>, Digest) {
        let mut request = Vec::new();
        put_polys(&mut request, sum, K, Q_BITS);
        request.extend(makers.iter().chain(passing).map(|&i| i as u8));
        let plan = label::plan(deal, &request);
        (request, plan)
    }

    /// The request of round 9, from the replies of round 8, for a session with one key.
    pub fn table(&self, deal: &Digest, plan: &Digest, passing: &[usize], replies: &Each) -> Option<Vec<u8>> {
        let (g, d, bits) = (&self.g, self.g.setting.f + 1, self.g.setting.bits);
        let len = SEED * (d + passing.len());
        let rows = (1..).zip(replies).filter_map(|(l, reply)| Some((l, get_values(reply, len).ok()?)));
        let (senders, rows): (Vec<u32>, Vec<_>) = rows.unzip();
        let values = robust(&senders, &rows, g.setting.f, &label::coins(&[1; 64], 2 * len))?.0;
        let mut request: Vec<u8> = (0..d).flat_map(|x| seed_bytes(&values, SEED * x)).collect();
        let passing: Vec<u8> = passing.iter().map(|&i| i as u8).collect();
        let (sorted, steer) = (lot::sort_all(g, &self.shape, deal, &passing), Steer::new(&g.basis.a));
        for v in 0..self.shape.views {
            if v >= self.shape.nonces(g, passing.len()) {
                Entry::put_none(&mut request);
                continue;
            }
            let mut sum = [[0; 256]; K];
            for (j, spin) in label::spins(plan, v, d).into_iter().enumerate() {
                let (i, a) = lot::place(g, &sorted, &passing, v, j);
                let master = seed_bytes(&values, SEED * (d + passing.iter().position(|&x| x == i).unwrap()));
                let listed = &self.of(i as usize).back[self.shape.listed_at(g, a)..][..OPENING_LEN];
                let pad =
                    label::cover(&self.sid, i, a, &label::listed(&self.sid, i, a, &master, listed), bits);
                let mut image = get_vector(self.body(i as usize, a), 0, bits);
                add_rotated_bits(&mut image, &pad, lot::MINUS, bits);
                add_rotated_bits(&mut sum, &image, spin, bits);
            }
            steer.entry(v as u32, &dec_vector(&sum, bits), 2).put(&mut request);
        }
        Some(request)
    }

    /// Rounds 7 to 9 under the adversary's coordinator, with true sums and a true table.
    pub fn finish(
        &mut self,
        p: States<Spared>,
        deal: &Digest,
        (makers, passing): (&[usize], &[usize]),
        columns: &[Each],
    ) -> Option<(Session, Vec<usize>)> {
        let (request, plan) = self.name(deal, &self.sum(deal, makers), makers, passing);
        let (p, echoes) = self.plan(p, &self.to_all(&request));
        let (p, replies) = self.open(p, &relay(&self.g, &echoes));
        let request = self.table(deal, &plan, passing, &replies)?;
        self.vouch(p, &request, columns)
    }

    /// The first part of lot a of dealer i, from its seed.
    pub fn lot(&self, i: usize, a: usize, seed: &[u32]) -> [Poly; 5] {
        let mut rows = vec![vec![0; self.g.width()]; self.g.setting.slots];
        lot::form(&self.g, &self.shape, &self.sid, i as u8, a, &seed_bytes(seed, 0), &mut rows, 0);
        self.unpacked(&rows, 0)
    }

    /// The five ring elements in rows at the slots, from place at on.
    pub fn unpacked(&self, rows: &[Vec<u32>], at: usize) -> [Poly; 5] {
        let nu = self.g.setting.slots;
        std::array::from_fn(|r| rows[r % nu][at + 256 * (r / nu)..][..256].try_into().unwrap())
    }

    /// The claim on s1, from a claim on the kept lot of the one honest maker and the lots of all corrupt parties.
    pub fn with_own_lots(&self, deal: &Digest, mut s1: [Poly; 5]) -> [Poly; 5] {
        for &i in &self.corrupt {
            let own = self.unpacked(&self.dealings[&i].high, self.g.width() * self.kept(deal, i));
            (0..5).for_each(|r| add_assign(&mut s1[r], &own[r]));
        }
        s1
    }

    /// The refusals so far, in words.
    pub fn refusals(&self) -> String {
        let mut by: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        self.refused.iter().for_each(|(i, why)| by.entry(format!("{why:?}")).or_default().push(*i));
        let each: Vec<_> = by.iter().map(|(why, who)| format!("{why} at {who:?}")).collect();
        if each.is_empty() { "no refusal".into() } else { each.join(", ") }
    }
}

/// Each party reads what each dealer sent.
pub fn as_sent(w: &World, l: usize, i: usize) -> Option<(Vec<u8>, Vec<u8>)> {
    w.sent(l, i)
}

/// What an honest coordinator has at the end.
pub struct Ended {
    pub named: Vec<u8>,
    pub passing: usize,
    pub made: Option<(Session, Vec<usize>)>,
}

/// What a play may change beside an honest coordinator: the replies of a round as they arrive, and its results.
pub struct Hooks<'b> {
    pub replies: &'b mut dyn FnMut(&World, u8, &Digest, &mut Each),
    pub results: &'b mut dyn FnMut(&World, &Judging, &mut Vec<Examined>),
}

/// The fresh seed of an honest coordinator for a round. A play that gives it to the adversary says so.
pub fn coins(w: &World, round: u64) -> [u8; 64] {
    w.c.seeds.get("coordinator", 0, 16 * u64::from(w.shape.attempt) + round)
}

/// Rounds 4 to 9 under the crate's coordinator. It gives the names up to a fault beside the fault.
pub fn honest(
    w: &mut World,
    p: States<Dealt>,
    mut checking: Checking,
    shown: impl Fn(&World, usize, usize) -> Option<(Vec<u8>, Vec<u8>)> + Sync,
    hooks: Hooks,
) -> Result<Ended, (Fault, Vec<u8>)> {
    for i in w.c.all() {
        assert!(checking.take(&w.g, i, &w.of(i).front, &w.of(i).back));
    }
    let (p, mut verdicts) = w.check(p, shown);
    (hooks.replies)(w, 4, &[0; 64], &mut verdicts);
    w.c.all().into_iter().for_each(|l| checking.judge(&w.g, l, &verdicts[l - 1]));
    let named = checking.named.clone();
    let salt = coins(w, 4)[..32].try_into().unwrap();
    let (counted, request) = checking.count(&w.g, &salt).map_err(|e| (e, named.clone()))?;
    let header = |&i: &u8| label::header(&w.sid, i, &w.of(i as usize).front[..w.g.header_len()]);
    let deal = label::deal(&w.sid, &request, &counted.dealers().iter().flat_map(header).collect::<Vec<_>>());
    let dealers = counted.dealers().to_vec();
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (p, mut replies, columns) = w.spares(p, &relay(&w.g, &echoes));
    (hooks.replies)(w, 6, &deal, &mut replies);
    let mut judging = counted.spares(&w.g, &replies, &coins(w, 6)).map_err(|e| (e, named))?;
    let mut examined = side_by_side((0..judging.dealers()).collect(), |j| judging.examine(&w.g, j));
    let short = judging.short(&w.g, &examined);
    let both = |l| {
        BTreeSet::from_iter([judging.disputes(&examined, l), short.clone()].concat()).into_iter().collect()
    };
    let asked: Each = w.c.all().into_iter().map(both).collect();
    let showings = w.show(&p, &asked);
    for l in w.c.all() {
        judging.settle(&w.g, &mut examined, l, &asked[l - 1], &showings[l - 1]);
    }
    for i in &short {
        let (each, place) =
            (w.shape.showing_len(&w.g), |list: &[u8]| list.iter().position(|j| j == i).unwrap());
        let part = |(asked, shown): (&Vec<u8>, &Vec<u8>)| {
            shown.chunks(each).nth(place(asked)).unwrap_or_default().to_vec()
        };
        judging.expose(&w.g, place(&dealers), &asked.iter().zip(&showings).map(part).collect::<Vec<_>>());
    }
    (hooks.results)(w, &judging, &mut examined);
    let named = judging.named(&examined);
    let (planned, request) = judging.plan(&w.g, examined, &coins(w, 7)).map_err(|e| (e, named))?;
    let passing = request.len() - freshet::prepare::shape::KEY_BODY_LEN * w.shape.keys() - w.g.setting.f - 1;
    let (p, echoes) = w.plan(p, &w.to_all(&request));
    let (p, mut replies) = w.open(p, &relay(&w.g, &echoes));
    (hooks.replies)(w, 8, &deal, &mut replies);
    let tabling = planned.open(&w.g, &replies, &coins(w, 8))?;
    let entries = side_by_side((0..tabling.nonces(&w.g)).collect(), |v| tabling.entry(&w.g, v, 4));
    let (_, request) = tabling.close(&w.g, &entries).unwrap();
    let mut named = tabling.named().to_vec();
    named.sort();
    Ok(Ended { named, passing, made: w.vouch(p, &request, &columns) })
}

/// The same with no change.
pub fn calm(w: &mut World, p: States<Dealt>, checking: Checking) -> Result<Ended, (Fault, Vec<u8>)> {
    honest(w, p, checking, as_sent, Hooks { replies: &mut |_, _, _, _| (), results: &mut |_, _, _| () })
}

/// The judge of progress: these parties vote truly in each view with a nonce. It gives the views that are signed,
/// and the places of those that are notarized and get no signature.
pub fn views(c: &Committee, s: &mut Session, voters: &[usize]) -> (usize, Vec<usize>) {
    let (mut signed, mut spoiled) = (0, Vec::new());
    for place in (0..s.table.terms.views).filter(|&v| s.table.nonce(v) != NONE).collect::<Vec<_>>() {
        let m = message(s.table.terms.first + place as u64, b"block");
        let (notarization, _) = notarize(c, s, &m, voters, |_, _| ()).expect("true votes notarize");
        match finalize(c, s, &m, &open(c, &m, &notarization), voters, |_, _| ()) {
            Some(made) => {
                assert!(attacks_varve_freshet::key::passes(&s.carded, &m, &made.bytes));
                signed += 1;
            }
            None => spoiled.push(place),
        }
    }
    (signed, spoiled)
}
