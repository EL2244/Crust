//! Range keys: two holds at each of the three decisions, and a dealer that deals again on one draw.
#[path = "../../../range-keys/tests/common/mod.rs"]
mod common;

use common::{Committee, DOMAIN, evil, terms};
use harness::seed::Seeds;
use harness::stock;
use mldsa::ring::{add, add_assign, from_signed, mul, multiply, norm, sub};
use mldsa::{Poly, Q};
use nilas::challenge::{Challenge, key_hash, message_hash};
use nilas::list::Basis;
use nilas::vector::{Q_BITS, VecK, dec_vector, get_vector, image, put_polys};
use range_keys::coordinator::{Checking, Counted, Key, Opened, relay};
use range_keys::keygen::{
    Checked, Dealt, Joined, Plan, Spared, card_of_join_len, hello, public_key, shown_len,
};
use range_keys::lot::{self, Layout};
use range_keys::shape::{DEGREE_TESTS, EK_LEN, KEY_BODY_LEN, LOT, SEED, SEED_LEN, SPOT_TESTS};
use range_keys::share::{every, inverse, score};
use range_keys::signer::Signer;
use range_keys::wire::get_values;
use range_keys::{Abort, Digest, Shape, card, deal, decode, label};
use resets::algebra::{forge, from_responses};
use resets::{NEVER, source};
use std::sync::Mutex;

type States<P> = Vec<Option<P>>;
type Strings = Vec<Vec<u8>>;
type Finished = (States<Signer>, Key, Vec<u8>, Vec<u8>, Vec<u8>);
type Call<'a> = &'a dyn Fn(usize, &mut Signer) -> Result<Vec<u8>, Abort>;

/// A small shape, with all spare key lots.
const SMALL: Shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 15 };

/// A committee whose sources give the same bytes at each start. So a second run of a step is a copy.
struct World {
    c: Committee,
    shape: Shape,
    lives: Vec<u8>,
    sid: Digest,
    /// The last echo that each party sent, at each of the three decisions.
    heard: Mutex<[Strings; 3]>,
}

/// One round on the parties that have a state. A party that refuses drops out.
fn step<P, R>(
    states: States<P>,
    call: impl Fn(usize, P) -> Result<(R, Vec<u8>), Abort>,
) -> (States<R>, Strings) {
    let moved = states.into_iter().enumerate().map(|(i, p)| p.and_then(|p| call(i, p).ok()));
    moved.map(|m| m.map_or((None, Vec::new()), |(s, r)| (Some(s), r))).unzip()
}

/// The values at zero, from the first f + 1 replies.
fn at_zero(f: usize, replies: &Strings, count: usize) -> Option<Vec<u32>> {
    let sent: Vec<usize> = (0..replies.len()).filter(|&i| !replies[i].is_empty()).collect();
    let points: Vec<u32> = sent.iter().map(|&i| i as u32 + 1).collect();
    let rows: Vec<_> = sent.iter().map(|&i| get_values(&replies[i], count).unwrap()).collect();
    (sent.len() > f).then(|| decode::at_zero(&points, &rows, f + 1))
}

fn polys(values: &[u32]) -> [Poly; 5] {
    std::array::from_fn(|i| values[256 * i..256 * (i + 1)].try_into().unwrap())
}

impl World {
    fn new(n: usize, shape: Option<Shape>) -> World {
        let c = common::committee(n, Seeds::Fixed("resets"));
        let shape = shape.unwrap_or(Shape::standard(&c.group));
        let lives = evil::lives(&c);
        let sid = evil::sid(&c, shape, &lives);
        World { c, shape, lives, sid, heard: Mutex::default() }
    }

    fn lasting(&self, i: usize) -> [u8; 32] {
        self.c.seeds.get("lasting", i, 0)
    }

    /// Rounds 1 and 2 of party i, with the numbered draw at Join.
    fn join(&self, i: usize, draw: u64) -> (Joined, Vec<u8>) {
        let (g, s) = (&self.c.group, self.c.seeds);
        let p = hello(g, i + 1, &s.get("hello", i, 0), &self.lasting(i)).unwrap().0;
        let (id, seed) = (&self.c.identities[i], s.get("join", i, draw));
        p.join(g, id, self.shape, &terms(), &self.lives, &seed, &self.lasting(i), &[0; 32]).unwrap()
    }

    /// Rounds 1 to 3 of party i.
    fn deal(&self, i: usize, request: &[u8]) -> (Dealt, Vec<u8>) {
        let seed = self.c.seeds.get("deal", i, 0);
        self.join(i, 0).0.deal(&self.c.group, request, &seed, &self.lasting(i), &[0; 32]).unwrap()
    }

    /// The coins and the lots that party i draws for a request.
    fn draw(&self, i: usize, request: &[u8]) -> (Vec<u8>, deal::Lots) {
        let (g, count) = (&self.c.group, SEED * self.shape.lots(&self.c.group) + DEGREE_TESTS);
        let (seed, me) = (self.c.seeds.get("deal", i, 0), i as u8 + 1);
        let (coins, fresh) = label::dealer(&seed, &self.lasting(i), &self.sid, me, request, g.n(), count);
        (coins, deal::form_lots(g, &self.shape, &self.sid, me, &fresh))
    }

    /// The header of party 1 for a request of all parties, if its draw did not read the request.
    fn header_on(&self, coins: &[u8], lots: &deal::Lots, request: &[u8]) -> Vec<u8> {
        let g = &self.c.group;
        let key = |l: usize| &request[g.n() + card_of_join_len(g) * (l - 2) + 64 * g.n()..][..EK_LEN];
        let coin = |l: usize| coins[32 * (l - 1)..32 * l].try_into().unwrap();
        let seal = |l: usize| kem::encapsulate(kem::Set::MlKem1024, key(l), coin(l)).unwrap();
        let stream = |l: usize| label::stream(&self.sid, 1, l as u8, &seal(l).1, lots.values.len());
        let base: Vec<_> = [lots.values.clone()].into_iter().chain((2..g.f() + 2).map(stream)).collect();
        let mut header = [label::digests(&lots.digests), label::bodies(&lots.bodies), [0; 64]].concat();
        for l in 2..=g.n() {
            let parcel = deal::parcel(g, &self.sid, 1, &base, l, &seal(l).0, &seal(l).1);
            header.extend(label::leaf(&label::key(key(l)), &parcel));
        }
        deal::close_header(g, &self.shape, &self.sid, 1, &base, &mut header);
        header
    }

    fn open(&self, joins: &Strings) -> (Opened, Strings) {
        Opened::new(&self.c.group, self.shape, &terms(), &self.lives, joins).unwrap()
    }

    /// Rounds 1 to 4 of all parties. It also gives joins, requests of round 3, dealings and verdicts.
    fn checked(&self) -> (States<Checked>, Checking, [Strings; 4]) {
        let g = &self.c.group;
        let joins: Strings = (0..g.n()).map(|i| self.join(i, 0).1).collect();
        let (opened, invites) = self.open(&joins);
        let (states, dealings): (Vec<_>, Strings) = (0..g.n()).map(|i| self.deal(i, &invites[i])).unzip();
        let (checking, shown) = opened.check(g, dealings.clone()).unwrap();
        let (states, verdicts) = step(states.into_iter().map(Some).collect(), |i, p| p.check(g, &shown[i]));
        (states, checking, [joins, invites, dealings, verdicts])
    }

    /// The digest of the first decision.
    fn deal_digest(&self, dealings: &Strings, request: &[u8]) -> Digest {
        let len = self.c.group.header_len();
        let header = |&i: &u8| label::header(&self.sid, i, &dealings[i as usize - 1][..len]);
        let headers: Vec<u8> = request[32..].iter().flat_map(header).collect();
        label::deal(&self.sid, &request[..32].try_into().unwrap(), &request[32..], &headers)
    }

    /// The tags for each party. For a party that sends no echo the coordinator relays the one from the other branch.
    fn relay(&self, decision: usize, echoes: Strings) -> Strings {
        let heard = &mut self.heard.lock().unwrap()[decision];
        heard.resize(echoes.len(), Vec::new());
        heard.iter_mut().zip(echoes).filter(|(_, new)| !new.is_empty()).for_each(|(old, new)| *old = new);
        relay(&self.c.group, heard)
    }

    /// Rounds 5 and 6. All parties echo, and may then refuse only for want of a hold.
    fn spared(&self, states: States<Checked>, request: &[u8]) -> (States<Spared>, Strings) {
        let g = &self.c.group;
        let (states, echoes) = step(states, |_, p| Ok(p.echo(g, request).unwrap()));
        let tags = self.relay(0, echoes);
        step(states, |i, p| p.spares(g, &tags[i]).inspect_err(|&why| assert_eq!(why, Abort::Quorum)))
    }

    /// The rows of the counted dealers, with the spare lots filled in from their opened seeds, and zeros elsewhere.
    fn spare_rows(&self, deal: &Digest, counted: &[u8], spares: &Strings) -> Option<Vec<Vec<u32>>> {
        let (g, each) = (&self.c.group, SEED * self.shape.spares() + SPOT_TESTS);
        let opened = at_zero(g.f(), spares, each * counted.len())?;
        let row = |(j, &i): (usize, &u8)| {
            let mut values = vec![0; self.shape.values(g)];
            for (k, &a) in lot::sort(g, &self.shape, deal, i).spare.iter().enumerate() {
                values[LOT * a..][..SEED].copy_from_slice(&opened[each * j + SEED * k..][..SEED]);
                lot::form(g, &self.shape, &self.sid, i, a, &mut values, a, &mut Vec::new());
            }
            values
        };
        Some(counted.iter().enumerate().map(row).collect())
    }

    /// Rounds 7 to 9 on an honest plan. It gives the signers, the key, the plan, the openings and the card.
    fn finish(&self, states: States<Spared>, counted: Counted, spares: &Strings) -> Option<Finished> {
        let g = &self.c.group;
        let (planned, plan) = counted.plan(g, spares, &[1; 64]).ok()?;
        let (states, echoes) = step(states, |_, p| p.echo(g, &plan));
        let tags = self.relay(1, echoes);
        let (states, shares) = step(states, |i, p| p.open(g, &tags[i]));
        let (key, found) = planned.open(g, &shares, &[2; 64]).ok()?;
        let (signers, vouches) = step(states, |i, p| p.vouch(g, &self.c.identities[i], &found, &[0; 32]));
        let card = key.card(g, &vouches).ok()?;
        Some((signers, key, plan, found, card))
    }

    /// All nine rounds. It gives the signers, the key, the layout and the card.
    fn signers(&self) -> (States<Signer>, Key, Layout, Vec<u8>) {
        let g = &self.c.group;
        let (states, checking, seen) = self.checked();
        let (counted, request) = checking.count(g, &seen[3], &[], &[0; 32]).unwrap();
        let (states, spares) = self.spared(states, &request);
        let (signers, key, plan, _, card) = self.finish(states, counted, &spares).unwrap();
        let passing = Plan::decode(g, &self.shape, &request[32..], &plan).unwrap().passing;
        (signers, key, Layout::new(g, &self.shape, &self.deal_digest(&seen[2], &request), &passing), card)
    }

    /// One attempt on the listed signers. It gives the openings, the challenge and the response.
    fn attempt(
        &self,
        signers: &mut States<Signer>,
        key: &Key,
        layout: &Layout,
        v: usize,
        message: &[u8],
    ) -> Option<(Vec<u8>, Poly, Vec<u32>)> {
        let (g, head) = (&self.c.group, (v as u32).to_le_bytes());
        let (mut at, request) = key.request(g, v, b"", message).ok()?;
        let mut ask = |call: Call| -> Strings {
            let reply = |(i, p): (usize, &mut Option<Signer>)| p.as_mut().and_then(|p| call(i, p).ok());
            signers.iter_mut().enumerate().map(|x| reply(x).unwrap_or_default()).collect()
        };
        let tags = self.relay(2, ask(&|_, p| p.echo(g, &request, v, b"", message)));
        let shares = ask(&|i, p| p.open(g, &[&head[..], &tags[i]].concat()));
        let found = key.open(g, &mut at, &shares, &[3; 64]).ok()?;
        let z = at_zero(g.f(), &ask(&|_, p| p.answer(g, &[&head[..], &[1], &found].concat())), 1280)?;
        let bits = g.row().w_bits;
        let w = dec_vector(&layout.open(&self.sid, v, &found, &get_vector(&request, 4, bits), bits).1, bits);
        let mu = message_hash(&key_hash(key.public_key()), b"", message)?;
        let column = Basis::under(&label::RHO, &DOMAIN).column;
        Some((found, Challenge::new(&w, &column, g.row().radius, &mu).c, z))
    }

    /// Whether s1 signs a message that nobody approved, under the key of a card that passes.
    fn forges(&self, card: &[u8], s1: &[Poly; 5]) -> bool {
        let pk = card::check(&self.c.group, card).unwrap().pk;
        let forged = if s1.iter().all(|p| norm(p) < 2000) { forge(&pk, s1) } else { None };
        forged.inspect(|f| stock::assert_verifies(&f.pk, b"", NEVER, &f.sig)).is_some()
    }
}

/// Two branches from two equal sets of states. The first "twice" parties run in both. Of the others, f run in the
/// second branch alone, and the rest in the first alone.
fn split<P>(f: usize, twice: usize, mut one: States<P>, mut two: States<P>) -> (States<P>, States<P>) {
    for i in twice..one.len() {
        two[i] = if i < twice + f { one[i].take() } else { None };
    }
    (one, two)
}

/// Two deals: the key lots of the second are spares of the first. No message is approved. None if no party of the
/// second branch holds its deal.
fn two_deals(n: usize, twice: usize) -> Option<bool> {
    let w = World::new(n, Some(SMALL));
    let g = &w.c.group;
    let ((one, first, seen), (two, second, _)) = (w.checked(), w.checked());
    let (one, two) = split(g.f(), twice, one, two);
    let request = first.count(g, &seen[3], &[], &[0; 32]).unwrap().1;
    let deal = w.deal_digest(&seen[2], &request);
    let rows = w.spare_rows(&deal, &request[32..], &w.spared(one, &request).1).unwrap();
    let key_lot = |deal: &Digest, i: u8| lot::sort(g, &w.shape, deal, i).key;
    let other = |salt: u8| w.deal_digest(&seen[2], &[&[salt; 32][..], &request[32..]].concat());
    let salt = (1..=255)
        .find(|&s| request[32..].iter().all(|&i| key_lot(&other(s), i) != key_lot(&deal, i)))
        .unwrap();
    let (counted, request) = second.count(g, &seen[3], &[], &[salt; 32]).unwrap();
    let (two, spares) = w.spared(two, &request);
    if spares.iter().all(Vec::is_empty) {
        return None;
    }
    let (_, _, plan, _, card) = w.finish(two, counted, &spares).unwrap();
    let mut s1 = [[0; 256]; 5];
    for &i in &plan[KEY_BODY_LEN..][..g.f() + 1] {
        let x = polys(&rows[i as usize - 1][LOT * key_lot(&other(salt), i) + 2 * SEED..]);
        (0..5).for_each(|k| add_assign(&mut s1[k], &x[k]));
    }
    Some(w.forges(&card, &s1))
}

/// Two plans: the first opens the pads, and the sum of the second plants a key. No message is approved.
fn two_plans(n: usize, twice: usize) -> Option<bool> {
    let w = World::new(n, Some(SMALL));
    let g = &w.c.group;
    let reach = || {
        let (states, checking, seen) = w.checked();
        let (counted, request) = checking.count(g, &seen[3], &[], &[0; 32]).unwrap();
        let (states, spares) = w.spared(states, &request);
        (states, counted, spares, w.deal_digest(&seen[2], &request), seen)
    };
    let ((one, counted, spares, deal, seen), two) = (reach(), reach().0);
    let (one, two) = split(g.f(), twice, one, two);
    let (_, _, mut plan, found, _) = w.finish(one, counted, &spares).unwrap();
    let makers = plan[KEY_BODY_LEN..][..g.f() + 1].to_vec();
    let lots: Vec<usize> = makers.iter().map(|&i| lot::sort(g, &w.shape, &deal, i).key).collect();
    let at = g.header_len() + range_keys::shape::SEAL_LEN;
    let digest = |(&i, &a): (&u8, &usize)| seen[2][i as usize - 1][at + 64 * a..][..64].to_vec();
    let digests: Vec<u8> = makers.iter().zip(&lots).flat_map(digest).collect();
    let less_pads = lot::open_key(&w.sid, &makers, &lots, &digests, &found, &[[0; 256]; 6]).unwrap();
    let bytes: [u8; 1280] = source("plant", 0, 0);
    let own: [[i32; 256]; 5] =
        std::array::from_fn(|k| std::array::from_fn(|j| bytes[256 * k + j] as i32 % 9 - 4));
    let t = image(&Basis::under(&label::RHO, &DOMAIN).a, &own, &[[0; 256]; 6]);
    let sum: VecK = std::array::from_fn(|k| std::array::from_fn(|j| sub(t[k][j], less_pads[k][j])));
    let mut front = Vec::new();
    put_polys(&mut front, &sum, 6, Q_BITS);
    plan[..KEY_BODY_LEN].copy_from_slice(&front);
    let (two, echoes) = step(two, |_, p| p.echo(g, &plan));
    let tags = w.relay(1, echoes);
    let two = step(two, |i, p| p.open(g, &tags[i])).0;
    let vouches = step(two, |i, p| p.vouch(g, &w.c.identities[i], &found, &[0; 32])).1;
    let mut parties: Vec<usize> = (0..n).rev().filter(|&i| !vouches[i].is_empty()).take(g.f() + 1).collect();
    parties.reverse();
    if parties.len() <= g.f() {
        return None;
    }
    let mut card = card::statement(g, &public_key(g, &t), &terms())[64..].to_vec();
    card.extend(parties.iter().map(|&i| i as u8 + 1));
    card.extend(parties.iter().flat_map(|&i| vouches[i].clone()));
    Some(w.forges(&card, &own.map(|p| p.map(from_signed))))
}

/// Two requests at one index. Each party that runs once approves one message, or refuses the second.
fn two_requests(n: usize, twice: usize) -> Option<bool> {
    let w = World::new(n, Some(SMALL));
    let g = &w.c.group;
    let ((one, key, layout, card), two) = (w.signers(), w.signers().0);
    let (mut one, mut two) = split(g.f(), twice, one, two);
    let (_, c, z) = w.attempt(&mut one, &key, &layout, 0, b"one").unwrap();
    // Parties of the first branch beyond f of them run on in the second.
    (twice + 2 * g.f()..n).for_each(|i| two[i] = one[i].take());
    let (_, c2, z2) = w.attempt(&mut two, &key, &layout, 0, b"two")?;
    Some(w.forges(&card, &from_responses(&polys(&z), &c, &polys(&z2), &c2)?))
}

/// N - 2f parties that run twice give the key at each decision, and one party fewer gives no second hold, even beside
/// the echoes of the first branch.
#[test]
fn the_budget_is_exact_at_each_decision() {
    for n in 4..=9 {
        let edge = n - 2 * ((n - 1) / 3);
        for play in [two_deals, two_plans, two_requests] {
            assert_eq!((play(n, edge), play(n, edge - 1)), (Some(true), None), "{n} parties");
        }
    }
}

/// All parties are copied once the key is made. If approvals give one message to each index, the copies repeat the
/// response or refuse. In the control a second message is approved for the same index.
#[test]
fn copies_beside_one_message_for_each_index() {
    let w = World::new(4, Some(SMALL));
    let ((mut one, key, layout, _), mut two) = (w.signers(), w.signers().0);
    let request = key.request(&w.c.group, 0, b"", b"two").unwrap().1;
    let refused = |p: &mut Signer| p.echo(&w.c.group, &request, 1, b"", b"two") == Err(Abort::Index);
    assert!(two.iter_mut().flatten().all(refused));
    let first = w.attempt(&mut one, &key, &layout, 0, b"one");
    assert!(first.is_some() && first == w.attempt(&mut two, &key, &layout, 0, b"one"));
    assert_eq!(two_requests(4, 4), Some(true));
}

/// The last party deals falsely to one twin of party 3, which complains. The seed that it shows opens what the other
/// twin took from this dealer, and no dealing of an honest party.
#[test]
fn a_complaint_opens_the_cheaters_dealing_alone() {
    let w = World::new(5, Some(SMALL));
    let (g, [joins, invites, mut dealings, _]) = (&w.c.group, w.checked().2);
    let mut shown = |salt: u8, victim: usize| {
        dealings[4] = evil::deal(&w.c, w.shape, 5, &invites[4], salt, |_| (), victim);
        w.open(&joins).0.check(g, dealings.clone()).unwrap().1.swap_remove(2)
    };
    let (bad, good) = (shown(1, 3), shown(2, 0));
    let verdicts = |request: &[u8]| w.deal(2, &invites[2]).0.check(g, request).unwrap().1;
    let (complaint, mut at) = (verdicts(&bad), 5);
    assert_eq!((&complaint[..5], verdicts(&good)), (&[0, 0, 0, 0, 2][..], vec![0; 5]));
    for i in [1, 2, 4, 5] {
        let part = &good[at..][..shown_len(g, &w.shape, i, 3)];
        let parcel = &part[part.len() - deal::parcel_len(g, &w.shape, i, 3)..];
        let secret = deal::secret_of(complaint[5..].try_into().unwrap(), parcel);
        let opened = deal::receive(g, &w.shape, &w.sid, i, 3, &part[..g.header_len()], parcel, &secret);
        assert_eq!(opened.is_ok(), i == 5);
        at += part.len();
    }
}

/// The first unknowns of a system mod q whose rows end in the right side, if they are determined and spare rows agree.
fn solve(mut rows: Vec<Vec<u32>>, unknowns: usize) -> Option<Vec<u32>> {
    for c in 0..unknowns {
        let at = (c..rows.len()).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, at);
        let (done, rest) = rows.split_at_mut(c + 1);
        let scale = inverse(done[c][c]);
        done[c][c..].iter_mut().for_each(|x| *x = mul(*x, scale));
        let pivot = &done[c][c..];
        let clear = move |part: &mut [Vec<u32>]| {
            for row in part {
                let k = u64::from(Q - row[c]);
                let both = row[c..].iter_mut().zip(pivot);
                both.for_each(|(x, &p)| *x = ((u64::from(*x) + k * u64::from(p)) % u64::from(Q)) as u32);
            }
        };
        let size = rest.len().div_ceil(8).max(64);
        std::thread::scope(|s| rest.chunks_mut(size).for_each(|part| drop(s.spawn(move || clear(part)))));
    }
    if rows[unknowns..].iter().any(|row| row[unknowns] != 0) {
        return None;
    }
    let mut x = vec![0; unknowns];
    for c in (0..unknowns).rev() {
        x[c] = (c + 1..unknowns).fold(rows[c][unknowns], |y, k| sub(y, mul(rows[c][k], x[k])));
    }
    Some(x)
}

/// The last f parties are corrupt. Party 1 starts again and again on the same bytes, and deals each time beside a new
/// key of the last party. It takes no step after Deal. Its draw reads the request if bound, as in the crate, and else
/// it returns. The play gives the number of dealings, and whether the key signs.
fn dealt_again(n: usize, shape: Option<Shape>, bound: bool) -> (usize, bool) {
    let w = World::new(n, shape);
    let (g, shape) = (&w.c.group, w.shape);
    let (states, checking, [joins, invites, dealings, verdicts]) = w.checked();
    let barred: Vec<u8> = (2..=(n - g.f()) as u8).collect();
    let (counted, request) = checking.count(g, &verdicts, &barred, &[0; 32]).unwrap();
    let deal = w.deal_digest(&dealings, &request);
    let (states, spares) = w.spared(states, &request);
    let mut known = w.spare_rows(&deal, &request[32..], &spares).unwrap().swap_remove(0);
    let (mut signers, key, plan, found, card) = w.finish(states, counted, &spares).unwrap();
    let layout =
        Layout::new(g, &shape, &deal, &Plan::decode(g, &shape, &request[32..], &plan).unwrap().passing);

    // The row of party 1, but for the seeds of kept lots, the masks and multiples of s1.
    let own = |i: usize| w.draw(i, &invites[i]).1.values;
    let corrupt: Vec<Vec<u32>> = (0..n).map(|i| if i < n - g.f() { Vec::new() } else { own(i) }).collect();
    let mut fill = |lots: Vec<(u8, usize)>, openings: &[u8], mut sum: Vec<u32>| {
        let j = lots.iter().position(|x| x.0 == 1).unwrap();
        for &(i, a) in lots.iter().filter(|x| x.0 != 1) {
            range_keys::share::sub_values(&mut sum, &corrupt[i as usize - 1][LOT * a + 2 * SEED..]);
        }
        let value = |b: &[u8]| u32::from_le_bytes([b[0], b[1], b[2], 0]);
        let opening = openings[SEED_LEN * j..][..SEED_LEN].chunks(3).map(value);
        let at = LOT * lots[j].1;
        known[at + SEED..at + LOT].copy_from_slice(&opening.chain(sum).collect::<Vec<_>>());
        lots[j].1
    };
    let key_lots = request[32..].iter().map(|&i| (i, lot::sort(g, &shape, &deal, i).key)).collect();
    let mut kept = vec![(fill(key_lots, &found, vec![0; 1280]), None)];
    for v in 0..layout.nonces {
        let (found, c, z) = w.attempt(&mut signers, &key, &layout, v, &v.to_le_bytes()).unwrap();
        kept.push((fill((0..=g.f()).map(|j| layout.place(v, j)).collect(), &found, z), Some(c)));
    }

    // Each header gives eight equations in s1, the seeds of kept lots and the masks.
    let unknowns = 1280 + SEED * kept.len() + DEGREE_TESTS;
    let (front, lots) = (128 + 64 * n, shape.lots(g));
    let dealt = unknowns.div_ceil(DEGREE_TESTS) + 1;
    let first = w.draw(0, &invites[0]);
    assert_eq!(w.header_on(&first.0, &first.1, &invites[0]), dealings[0][..g.header_len()]);
    let equations = |t: usize| {
        let (mut joins, mut rows) = (joins.clone(), Vec::new());
        joins[n - 1] = w.join(n - 1, t as u64).1;
        let invite = &w.open(&joins).1[0];
        let header = if bound { w.deal(0, invite).1 } else { w.header_on(&first.0, &first.1, invite) };
        let weights = deal::test_weights(g, &shape, &w.sid, 1, &header[..front]);
        let scores = get_values(&header[front..g.header_len()], DEGREE_TESTS * (g.f() + 1)).unwrap();
        for r in 0..DEGREE_TESTS {
            let (beta, alpha) = weights[r * (LOT + lots)..][..LOT + lots].split_at(LOT);
            let mut factor = [0; 256];
            factor[0] = alpha[kept[0].0];
            for (a, c) in kept.iter().filter_map(|(a, c)| Some((*a, c.as_ref()?))) {
                (0..256).filter(|&j| c[j] != 0).for_each(|j| factor[j] = sub(factor[j], mul(alpha[a], c[j])));
            }
            let adjoint: Poly =
                std::array::from_fn(|j| if j == 0 { factor[0] } else { sub(0, factor[256 - j]) });
            let mut row: Vec<u32> =
                polys(&beta[2 * SEED..]).iter().flat_map(|b| multiply(&adjoint, b)).collect();
            row.extend(kept.iter().flat_map(|&(a, _)| beta[..SEED].iter().map(move |&b| mul(alpha[a], b))));
            row.extend((0..DEGREE_TESTS).map(|k| u32::from(k == r)));
            row.push(add(scores[r], sub(0, score(&known, &every(lots), 0, &weights, r))));
            rows.push(row);
        }
        rows
    };
    let rows = std::thread::scope(|s| {
        let parts: Vec<_> =
            (0..8).map(|k| s.spawn(move || (k..dealt).step_by(8).flat_map(equations).collect())).collect();
        parts.into_iter().flat_map(|p| -> Vec<_> { p.join().unwrap() }).collect()
    });
    (dealt, solve(rows, unknowns).is_some_and(|x| w.forges(&card, &polys(&x))))
}

/// Nobody echoes twice. If the draw left the request out, a dealer on repeated bytes would still give the key beside
/// f corrupt parties. The crate is the control.
#[test]
fn a_dealer_that_deals_again_on_one_draw() {
    for (n, bound) in [(4, false), (5, false), (5, true)] {
        assert_eq!(dealt_again(n, Some(Shape::new(2)), bound), (167, !bound));
    }
}

/// The same at the default shape.
#[test]
#[ignore]
fn the_same_at_the_default_shape() {
    for (n, bound, dealings) in [(5, false, 1036), (5, true, 1036), (8, false, 981)] {
        let got = dealt_again(n, None, bound);
        println!("{n} parties, request in the draw: {bound}; dealings, forgery: {got:?}");
        assert_eq!(got, (dealings, !bound));
    }
}

impl World {
    /// Rounds 1 to 4 of all parties, with the numbered draw at the Deal of party 1.
    fn checked_on(&self, draw: u64) -> (States<Checked>, Checking, [Strings; 4]) {
        let g = &self.c.group;
        let joins: Strings = (0..g.n()).map(|i| self.join(i, 0).1).collect();
        let (opened, invites) = self.open(&joins);
        let one = |i: usize| {
            let seed = self.c.seeds.get("deal", i, if i == 0 { draw } else { 0 });
            self.join(i, 0).0.deal(g, &invites[i], &seed, &self.lasting(i), &[0; 32]).unwrap()
        };
        let (states, dealings): (Vec<_>, Strings) = (0..g.n()).map(one).unzip();
        let (checking, shown) = opened.check(g, dealings.clone()).unwrap();
        let (states, verdicts) = step(states.into_iter().map(Some).collect(), |i, p| p.check(g, &shown[i]));
        (states, checking, [joins, invites, dealings, verdicts])
    }
}

/// Both branches get the same request of round 5 (one salt, the same counted dealers), and only one request of round 7
/// exists. Party 1 deals on two draws. None if no party of the second branch holds its deal.
fn one_request(n: usize, twice: usize) -> Option<bool> {
    let w = World::new(n, Some(SMALL));
    let g = &w.c.group;
    let (one, first, seen) = w.checked_on(0);
    let request = first.count(g, &seen[3], &[], &[0; 32]).unwrap().1;
    let deal = w.deal_digest(&seen[2], &request);
    let key_lot = |deal: &Digest, i: u8| lot::sort(g, &w.shape, deal, i).key;
    let draw = (1..99)
        .find(|&k| {
            let other = w.deal_digest(&w.checked_on(k).2[2], &request);
            (2..=n as u8).all(|i| key_lot(&other, i) != key_lot(&deal, i))
        })
        .unwrap();
    let (two, second, seen2) = w.checked_on(draw);
    let (_, request2) = second.count(g, &seen2[3], &[], &[0; 32]).unwrap();
    assert_eq!(request, request2);
    let other = w.deal_digest(&seen2[2], &request);
    assert_ne!(deal, other);
    let (one, two) = split(g.f(), twice, one, two);
    // split moves states of the first set into the second branch: take those from the second set instead.
    let mut fresh = w.checked_on(draw).0;
    let two: States<Checked> =
        two.into_iter().enumerate().map(|(i, p)| p.and_then(|_| fresh[i].take())).collect();
    let rows = w.spare_rows(&deal, &request[32..], &w.spared(one, &request).1).unwrap();
    let (two, spares) = w.spared(two, &request);
    if spares.iter().all(Vec::is_empty) {
        return None;
    }
    let counted = || w.checked_on(draw).1.count(g, &seen2[3], &[], &[0; 32]).unwrap().0;
    let s = (1..99u8)
        .find(|&s| !counted().plan(g, &spares, &[s; 64]).unwrap().1[KEY_BODY_LEN..][..g.f() + 1].contains(&1))
        .unwrap();
    let (planned, plan) = counted().plan(g, &spares, &[s; 64]).unwrap();
    let (two, echoes) = step(two, |_, p| p.echo(g, &plan));
    let tags = w.relay(1, echoes);
    let (two, shares) = step(two, |i, p| p.open(g, &tags[i]));
    let (key, found) = planned.open(g, &shares, &[2; 64]).unwrap();
    let vouches = step(two, |i, p| p.vouch(g, &w.c.identities[i], &found, &[0; 32])).1;
    let card = key.card(g, &vouches).unwrap();
    let mut s1 = [[0; 256]; 5];
    for &i in &plan[KEY_BODY_LEN..][..g.f() + 1] {
        let x = polys(&rows[i as usize - 1][LOT * key_lot(&other, i) + 2 * SEED..]);
        (0..5).for_each(|k| add_assign(&mut s1[k], &x[k]));
    }
    Some(w.forges(&card, &s1))
}

#[test]
fn one_request_of_round_five_leaves_two_deals() {
    for n in 4..=7 {
        let edge = n - 2 * ((n - 1) / 3);
        let got = (one_request(n, edge), one_request(n, edge - 1), one_request(n, n));
        println!("{n}: edge, one fewer, all copied: {got:?}");
        assert_eq!(got, (Some(true), None, Some(true)));
    }
}

/// The one-time key of honest party 1 is known. A false header draws a complaint from party 3, which runs once, and
/// the seed opens the true parcel of party 1 for it.
#[test]
fn a_false_seal_needs_no_twin() {
    let w = World::new(5, Some(SMALL));
    let (g, [joins, invites, mut dealings, _]) = (&w.c.group, w.checked().2);
    let truth = w.open(&joins).0.check(g, dealings.clone()).unwrap().1.swap_remove(2);
    dealings[0] = evil::deal(&w.c, w.shape, 1, &invites[0], 9, |_| (), 3);
    let bad = w.open(&joins).0.check(g, dealings.clone()).unwrap().1.swap_remove(2);
    let complaint = w.deal(2, &invites[2]).0.check(g, &bad).unwrap().1;
    assert_eq!(&complaint[..5], &[2, 0, 0, 0, 0]);
    let part = &truth[5..][..shown_len(g, &w.shape, 1, 3)];
    let parcel = &part[part.len() - deal::parcel_len(g, &w.shape, 1, 3)..];
    let secret = deal::secret_of(complaint[5..].try_into().unwrap(), parcel);
    assert!(deal::receive(g, &w.shape, &w.sid, 1, 3, &part[..g.header_len()], parcel, &secret).is_ok());
    let wrong = deal::secret_of(&[7; 64], parcel);
    assert!(deal::receive(g, &w.shape, &w.sid, 1, 3, &part[..g.header_len()], parcel, &wrong).is_err());
}
