//! Plays by copies, on set-ups, keys and batches that the holders run. Six give the key or a hidden value on the plain
//! form and fail sealed beside a good guard, and five also work sealed with all guards hit or a rule left out. One joins
//! a request, and two run sealed only.
mod common;

use common::hand::{Ask, Replies};
use common::replay::*;
use common::standard::{End, Pass};
use common::{World, keys};
use harness::{Meter, seed::Seeds};
use mldsa::encode::SecretParts;
use mldsa::{MAX_K, MAX_L, Poly, Q, ring};
use seed_engine::keys::{Keys, Long};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::rule::CHECKS;
use seed_engine::sealed::{Process, load};
use seed_engine::{Set, fp, fq, hash, wire};
use yedoma::batch::{Batch, Watch};
use yedoma::deal::add_plane;
use yedoma::ideal::open;
use yedoma::items::{Name, Named, New, Order};
use yedoma::key::{Group, Share};
use yedoma::keygen::{Host, Keygen};
use yedoma::layout::Layout;
use yedoma::party::{REPLY, digests};
use yedoma::profile::{G, Kind, LOW, Profile};
use yedoma::rule::{Limits, SETS};
use yedoma::sealed::{SEAL_LOW, Seals};
use yedoma::sign::{Script, Stage};
use yedoma::{Abort, Approval};

const ALL: Limits = Limits::ALL;

fn honest(_: &Script, _: &Relay, _: &mut Replies) {}

fn signed(e: &End) -> bool {
    matches!(e, End::Signed(_))
}

/// Three of the four preparers among five holders are online, and batches name them.
fn named() -> Profile {
    Profile { n: 5, m: 4, t: 3, ..Profile::least(1) }
}

/// A set-up on ML-KEM keys, as a new process of each holder reads it.
fn set_up(p: &Profile, seeds: Seeds) -> Vec<Keys> {
    let run = if p.sealed() { keys::set_up_sealed } else { keys::set_up };
    run(&mut Meter::new(p.n), &common::terms(p, Long::Aes), seeds).unwrap().iter().map(started).collect()
}

/// What all holders store after a set-up and a key generation.
struct Stores(Vec<Share>, Vec<Keys>);

impl Stores {
    fn new(p: &Profile) -> Stores {
        let (mut m, seeds) = (Meter::new(p.n), Seeds::Run(0));
        let (mut keys, record) = (set_up(p, seeds), keys::Record::run(p.n, seeds));
        let shares = if p.sealed() {
            keys::generate_sealed(&mut m, p, (&mut keys, &record), seeds)
        } else {
            keys::generate(&mut m, p, (&keys, &record), seeds, 0)
        };
        Stores(shares.unwrap(), keys)
    }

    /// New processes of all holders. A second start on one seed is a copy of each.
    fn start(&self, seed: u64) -> World {
        let shares = self.0.iter().map(|x| Share::decode(&x.encode()).unwrap()).collect();
        World::of(shares, self.1.iter().map(started).collect(), Seeds::Run(seed))
    }

    /// The same after one batch, with the nonces behind the points.
    fn ready(&self, seed: u64, limits: Limits, attempts: usize) -> World {
        let mut w = self.start(seed);
        w.parties.iter_mut().for_each(|x| x.set_limits(limits));
        w.batch(&mut Meter::new(w.terms.n), attempts).unwrap();
        let (who, set) = (&w.parties[..w.preparers.len()], (1 << w.preparers.len()) - 1);
        for name in w.coordinator.ready().0 {
            let held: Vec<_> = who.iter().map(|x| x.attempt(&name).unwrap()).collect();
            let kept: Vec<_> = who.iter().map(|x| x.part(&held[0].1).unwrap()).collect();
            let mut y = open(set, kept[0].new.slot, &kept.iter().map(|x| &x.y[..]).collect::<Vec<_>>());
            y.extend(open(set, held[0].2.new.slot, &held.iter().map(|x| &x.2.y[..]).collect::<Vec<_>>()));
            w.clear.nonces.push((name, y));
        }
        w
    }
}

/// The key behind the points of all holders.
fn secret(w: &World) -> SecretParts {
    let (g, points): (_, Vec<_>) =
        (w.parties[0].group(), w.parties.iter().map(|x| x.secrets().0.opened().0).collect());
    let (s, rho) = (open((1 << points.len()) - 1, 0, &points), g.pk[..32].try_into().unwrap());
    let (s1, s2, t0) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K], [[0; 256]; MAX_K]);
    let mut key = SecretParts { rho, key: [0; 32], tr: g.tr, s1, s2, t0 };
    key.s1.as_flattened_mut()[..1280].copy_from_slice(&s[..1280]);
    key.s2.as_flattened_mut()[..1536].copy_from_slice(&s[1280..]);
    (0..6).for_each(|i| key.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t[i]).1));
    assert!(forges(g, &s[..1280]));
    key
}

/// The standard's pass on the first attempt of a request.
fn pass(w: &World, key: &SecretParts, ask: &Ask) -> Pass {
    let mu = digests(w.parties[0].group(), b"", &ask.message).unwrap().0;
    common::standard::pass(key, &mu, w.clear.nonce(&ask.attempts[0]), 55)
}

/// The request with a message from number from on, on which this pass ends as asked.
fn ending(w: &World, key: &SecretParts, ask: &Ask, from: u32, good: fn(&End) -> bool) -> Option<Ask> {
    let with = |i: u32| Ask { message: i.to_le_bytes().to_vec(), ..ask.clone() };
    (from..from + 60).map(with).find(|x| w.whole(&x.attempts[0]) && good(&pass(w, key, x).end))
}

/// Requests on each ready attempt, with the first gate.
fn asks(w: &World) -> impl Iterator<Item = Ask> {
    (0..w.coordinator.ready().0.len()).map(|a| w.ask(a, 0))
}

struct Made {
    p: Profile,
    keys: Vec<Keys>,
    kems: Vec<Vec<u8>>,
    rec: Record,
    host: Host,
    group: Group,
}

fn begun(p: &Profile, keys: &mut Keys, kems: &[Vec<u8>], fresh: &[u8; 64]) -> (Keygen, Vec<u8>) {
    if p.sealed() {
        Keygen::sealed(p, (keys, None, kems), fresh)
    } else {
        Keygen::new(p, (keys, None, kems), fresh)
    }
    .unwrap()
}

fn stepped(party: &mut Keygen, keys: &Keys, reply: &[u8]) -> Result<(Vec<u8>, [u8; 64]), Abort> {
    let mut view = [0; 64];
    Ok((party.step_with(keys, reply, &mut |_, run| view = run.digest())?, view))
}

fn generate(p: &Profile, seed: u64) -> Made {
    let (seeds, mut keys) = (Seeds::Run(seed), set_up(p, Seeds::Run(seed)));
    let (mut host, kems) =
        (Host::new(p, &keys[0].terms, &keys[0].name).unwrap(), keys::Record::run(p.n, seeds).kems);
    let mut rec =
        Record { fresh: (0..p.n).map(|j| seeds.get("keygen", j, 0)).collect(), ..Record::default() };
    let (mut parties, salts): (Vec<_>, Vec<_>) =
        (0..p.n).map(|j| begun(p, &mut keys[j], &kems, &rec.fresh[j])).unzip();
    rec.request = host.round(&salts).unwrap().remove(0);
    let (mut sent, mut view): (Vec<_>, _) =
        ((0..p.n).map(|j| parties[j].step(&keys[j], &rec.request).unwrap()).collect(), [0; 64]);
    loop {
        let replies = host.round(&sent).unwrap();
        rec.sent.push(sent);
        rec.replies.push(replies.clone());
        rec.views.push(view);
        if parties[0].waits_for_verdict() {
            let group = parties.remove(0).finish(&replies[0]).unwrap().group().clone();
            return Made { p: *p, keys, kems, rec, host, group };
        }
        let next: Vec<_> =
            (0..p.n).map(|j| stepped(&mut parties[j], &keys[j], &replies[j]).unwrap()).collect();
        view = next[0].1;
        sent = next.into_iter().map(|x| x.0).collect();
    }
}

/// t on a false rho, from new processes of set on the old bytes. Whether the key fell within most resumptions.
fn false_rho(m: &Made, set: Set, most: usize) -> bool {
    let (plan, l) = m.host.layout();
    let (place, cols, mut rows) = (plan.place_of_public(l.rho), columns(&m.group.a), Vec::new());
    let last = plan.round(place) + 1;
    for k in 1..=most {
        let mut keys: Vec<_> = m.keys.iter().map(started).collect();
        let mut who: Vec<_> =
            (0..m.p.n).map(|j| begun(&m.p, &mut keys[j], &m.kems, &m.rec.fresh[j]).0).collect();
        (0..m.p.n).for_each(|j| drop(who[j].step(&keys[j], &m.rec.request).unwrap()));
        let rho = [k as u8; 32];
        let mut lie = |r, replies: &mut [Vec<u8>]| {
            if r + 1 == last {
                put(plan, replies, place, &rho)
            }
        };
        let mut step = |j: usize, reply: &[u8]| stepped(&mut who[j], &keys[j], reply);
        let Some((_, Some(relay))) = replay(plan, &m.rec, set, last, &mut step, &mut lie) else { continue };
        let (other, mut at) = (columns(&mldsa::sample::expand_a(mldsa::Set::MlDsa65, &rho)), 0);
        for &(w, public) in &l.t {
            let senders = plan.places(last).iter().find(|x| x.0 == plan.place_of_public(public)).unwrap().1;
            for (n, &t) in (at..).zip(relay.public_residues(public)).filter(|_| senders & !set == 0) {
                let left = (0..1280).map(|c| ring::sub(cols[c][n], other[c][n]));
                rows.push(left.chain([ring::sub(m.group.t[n / 256][n % 256], t)]).collect::<Vec<_>>());
            }
            at += plan.count(w);
        }
    }
    rows.len() >= 1280 && solve(rows, 1280, Q as u64).is_some_and(|s| forges(&m.group, &s))
}

#[test]
fn t_does_not_open_on_a_false_rho() {
    for (p, lean) in [(Profile::least(1), Seals::All), (Profile::packed(1), Seals::Lean)] {
        let (plain, sealed) = (generate(&p, 0), generate(&p.under(lean), 0));
        assert!(false_rho(&plain, 0b11, 4));
        assert!((0..p.n).all(|j| !false_rho(&sealed, 1 << j | 1 << ((j + 1) % p.n), 4)));
        assert!(false_rho(&sealed, (1 << p.n) - 1, 1));
    }
}

/// The same keys with another value of the first seed, in a new process.
fn second_store(keys: &Keys) -> Keys {
    let (mut b, n) = (keys.encode().to_vec(), keys.terms.n);
    b[132 + 32 * (n - 1)] ^= 1;
    if !keys.sealed() {
        return Keys::forged(&b);
    }
    let (plain, end) = (b.len() - 32 - 64 * n, b.len() - 64);
    let (mut first, key) = (Keys::forged(&b[..plain]).encode(), b[plain..plain + 32].try_into().unwrap());
    let mark = hash::short(key, "seed-engine/print-mark", &[&[keys.me as u8], &keys.name]);
    let last = hash::digest("seed-engine/sealed-form", &[&first[plain - 64..], &mark, &b[plain + 32..end]]);
    first[plain - 64..].iter_mut().for_each(|x| *x = !*x);
    load(&[&first[..], &b[plain..end], &last].concat(), &mut Process::new(&keys::BUILD)).unwrap()
}

/// A store that differs in one seed, or a later draw of the same process, joins the recorded request.
#[test]
fn a_salt_names_its_store_and_its_draw() {
    for seals in [Seals::None, Seals::All] {
        let mut m = generate(&Profile::least(1).under(seals), 1);
        let joins = |keys: &mut Keys| {
            begun(&m.p, keys, &m.kems, &m.rec.fresh[1]).0.step(keys, &m.rec.request).is_ok()
        };
        let mut other = second_store(&m.keys[1]);
        assert!(other.name == m.keys[1].name && other.seed(0b1) != m.keys[1].seed(0b1));
        assert!(joins(&mut started(&m.keys[1])));
        assert_eq!([joins(&mut other), joins(&mut m.keys[1])], [!m.p.sealed(); 2]);
    }
}

struct Done {
    rec: Record,
    order: Order,
    layout: Layout,
    plan: Plan,
    digest: [u8; 64],
}

/// The first batch of the preparers, with a record.
fn batch(w: &mut World, count: usize, turn: usize) -> Done {
    let (n, g, all) = (w.preparers.len(), w.parties[0].group().clone(), vec![New { turn, slot: 0 }; count]);
    let attempts = (0..count).map(|i| [Named::New(i), Named::New(i)]).collect();
    let online = if g.profile.t < n { w.coordinator.sets().0 } else { 0 };
    let order = Order { online, kept: all.clone(), fresh: all, attempts, gates: 4 };
    let fresh: Vec<[u8; 64]> = (0..n).map(|j| w.seeds.get("salt", j, 0)).collect();
    let salts = (0..n).map(|j| w.parties[j].salt(&fresh[j], &[]).unwrap().try_into().unwrap()).collect();
    let request = Request {
        kid: g.kid,
        setup: w.setup,
        preparers: (1 << n) - 1,
        outsiders: 0,
        body: order.encode(),
        salts,
    };
    let mut watch = Watch::new(&g, &w.terms, &request, &order, &[]).unwrap();
    let mut rec = Record { request: request.encode(), fresh, ..Record::default() };
    let mut sent: Vec<_> = (0..n).map(|j| w.parties[j].join(&rec.request).unwrap()).collect();
    loop {
        rec.views.push(watch.parts().1.digest());
        let replies = watch.round(&sent).unwrap();
        rec.sent.push(sent);
        rec.replies.push(replies.clone());
        if w.parties[0].waits_for_verdict() {
            (0..n).for_each(|j| w.parties[j].verdict(&replies[j]).unwrap());
            let (layout, plan) =
                Layout::new(&g.profile, &w.terms, request.preparers, &order, &[], 0).unwrap();
            return Done { rec, order, layout, plan, digest: watch.seen().unwrap().digest };
        }
        sent = (0..n).map(|j| w.parties[j].step(&replies[j]).unwrap()).collect();
    }
}

/// New processes of set are told empty tops.
fn no_tops(w: &World, d: &Done, set: Set, last: usize) -> Option<(Vec<Vec<u8>>, Option<Relay>)> {
    let (g, request) = (w.parties[0].group(), Request::decode(&d.rec.request).unwrap());
    let mut keys: Vec<_> = w.parties.iter().map(|x| started(x.secrets().1)).collect();
    let one = |j: usize| {
        let (share, fresh) = (w.parties[j].secrets().0.encode(), &d.rec.fresh[j]);
        let salt = Salt::sealed(&mut keys[j], &g.kid, share.last_chunk().unwrap(), fresh);
        let salt = salt.unwrap_or(Salt::draw(&keys[j], &g.kid, fresh));
        Batch::start_without(g, &keys[j], salt, &request, &d.order, &[], 0).unwrap().0
    };
    let mut who: Vec<_> = (0..w.preparers.len()).map(one).collect();
    let mut step = |j: usize, reply: &[u8]| Ok((who[j].step(g, &keys[j], reply)?, who[j].parts().1.digest()));
    let mut lie = |r, replies: &mut [Vec<u8>]| {
        for place in d.layout.slots[0].1.top.iter().map(|&p| d.plan.place_of_public(p)) {
            if d.plan.round(place) == r {
                put(&d.plan, replies, place, &vec![0; d.plan.reply_at(place, 0).len()]);
            }
        }
    };
    replay(&d.plan, &d.rec, set, last, &mut step, &mut lie)
}

/// The masked numbers of a vector of inputs in the message of its owner.
fn listed(plan: &Plan, message: &[u8], inputs: &[Wire], j: usize) -> Vec<u32> {
    let mut out = vec![0; plan.count(inputs[0])];
    for (b, &x) in inputs.iter().enumerate() {
        let bits = wire::take_bits(&message[plan.sent_at(plan.place_of(x), j)], plan.count(x));
        add_plane(&mut out, &bits.unwrap_or(vec![0; plan.count(x).div_ceil(64)]), 1 << b);
    }
    out
}

fn name(d: &Done, a: usize) -> Name {
    Name { batch: d.digest, index: d.order.index(Kind::Low, a) }
}

/// Honest runs on one message, attempt by attempt, until one releases.
fn release(w: &mut World, d: &Done, attempts: std::ops::Range<usize>) -> Option<(usize, Vec<u32>, Poly)> {
    let (online, approvers) = w.coordinator.sets();
    for a in attempts {
        let free = (0..4).map(|g| Name { batch: d.digest, index: d.order.gate(g) });
        let gates = vec![free.clone().find(|g| w.parties[0].gate(g).is_some())?];
        let (message, attempts, approve, rounds) =
            (b"approved".to_vec(), vec![name(d, a)], Set::MAX, usize::MAX);
        let (approved, absent, late) = (None, 0, (0, 0));
        let ask =
            Ask { online, approvers, message, attempts, gates, approved, approve, absent, late, rounds };
        let seen = w.run(&ask, ALL, &mut honest);
        if let Some(z) = seen.first(Stage::Release) {
            return Some((a, z.to_vec(), seen.script.as_ref().unwrap().tries[0].c));
        }
        w.parties.iter_mut().for_each(|x| x.withdraw());
    }
    None
}

/// A copy of leader 1, beside cheater 2. For each set: whether one resumption and one release give the key.
fn leader(p: &Profile, sets: &[Set]) -> Vec<bool> {
    let stores = Stores::new(p);
    for seed in 0.. {
        let mut w = stores.start(seed);
        let d = batch(&mut w, 12, 1);
        let late =
            |b: &&yedoma::deal::Bin| b.owner == 1 && b.inputs.len() == 23 && d.plan.ready(b.inputs[0]) > 1;
        let inputs = &d.layout.dealing.bins.iter().find(late).unwrap().inputs;
        let last = d.plan.ready(inputs[0]);
        let mut old = d.rec.sent[last][1].clone();
        seal(&d.plan, last, &d.rec.views[last], 1, &d.rec.sent[last], &mut old);
        let old = listed(&d.plan, &old, inputs, 1);
        let masks = |&set| Some(listed(&d.plan, &no_tops(&w, &d, set, last)?.0[1], inputs, 1));
        let masks: Vec<_> = sets.iter().map(masks).collect();
        assert!(masks.iter().all(Option::is_some), "the copies reach the round of the list");
        let own = |a| {
            let x = w.parties[2].attempt(&name(&d, a))?;
            Some([&w.parties[2].part(&x.1)?.own[..], &x.2.own[..]].concat())
        };
        let (known, g): (Vec<_>, _) = ((0..12).map(own).collect(), w.parties[0].group().clone());
        if let Some((a, z, c)) = release(&mut w, &d, 0..12) {
            let read = |m: &Vec<u32>| {
                let u: Vec<u32> = (a * LOW..(a + 1) * LOW).map(|l| (old[l] ^ m[l]) % Q).collect();
                let xi = preimage(&g.a, &scaled(&u, fq::inverse(Q - 16)))?;
                divide(&minus(&z, &plus(&xi, known[a].as_ref()?)), &c)
            };
            return masks.iter().map(|m| m.as_ref().and_then(read).is_some_and(|s| forges(&g, &s))).collect();
        }
    }
    unreachable!()
}

#[test]
fn a_leader_does_not_show_its_summand() {
    assert_eq!(leader(&Profile::least(1), &[0b110]), [true]);
    assert_eq!(leader(&Profile::least(1).under(Seals::All), &[0b110, 0b111]), [false, true]);
}

/// The guards are the named set 0, 1 and 2. A copy of preparer 3 adds nothing, and a good one does not help.
#[test]
fn a_named_set_guards_its_batch() {
    assert_eq!(leader(&named(), &[0b110]), [true]);
    assert_eq!(leader(&named().under(Seals::All), &[0b110, 0b1110, 0b111]), [false, false, true]);
}

/// Four cheaters and one copy among nine open D' on empty tops.
fn panel(p: &Profile, sets: &[Set]) -> Vec<bool> {
    let stores = Stores::new(p);
    for seed in 0.. {
        let mut w = stores.start(seed);
        let d = batch(&mut w, 36, 0);
        let public = d.layout.slots[0].1.rounding.as_ref().unwrap().opened[2].1;
        let last = d.plan.round(d.plan.place_of_public(public));
        let truth = recorded(&d.plan, &d.rec, public, 4 * LOW, 23);
        let read = |&set| {
            let reached = no_tops(&w, &d, set, last).expect("the copies reach the round of D'");
            Some(reached.1?.public_residues(public).to_vec())
        };
        let (seen, g): (Vec<_>, _) = (sets.iter().map(read).collect(), w.parties[0].group().clone());
        if let Some((a, z, c)) = release(&mut w, &d, 8..12) {
            let key = |m: &Vec<u32>| {
                let at = (a - 8) * LOW;
                let gap = minus(&truth[at..at + LOW], &m[at..at + LOW]);
                divide(&minus(&z, &preimage(&g.a, &scaled(&gap, fq::inverse(Q - 16)))?), &c)
            };
            return seen.iter().map(|m| m.as_ref().and_then(key).is_some_and(|s| forges(&g, &s))).collect();
        }
    }
    unreachable!()
}

#[test]
fn a_panel_does_not_open_the_difference() {
    assert_eq!(panel(&Profile::least(4), &[0b11111 << 2]), [true]);
    assert_eq!(panel(&Profile::least(4).under(Seals::All), &[0b11111 << 2, 511]), [false, true]);
}

fn no_marks(s: &Script, _: &Relay, r: &mut Replies) {
    for (part, count) in [26, 17, 15].into_iter().enumerate() {
        if s.stage == Stage::Mark((part > 0) as usize) {
            s.tries.iter().filter_map(|t| t.parts[part].mark).for_each(|p| r.tell(p, vec![0; count], 1));
        }
    }
}

fn swap(w: &mut World, copy: &mut World, set: Set) {
    members(set).into_iter().for_each(|j| std::mem::swap(&mut w.parties[j], &mut copy.parties[j]));
}

/// The approvers alone start, and their copies sign another message later. Top shows on the plain form alone. On the
/// sealed form all online parties send it, and it shows once all have started.
#[test]
fn top_does_not_open_before_all_have_started() {
    for (f, seals) in [(1, Seals::None), (1, Seals::All), (2, Seals::None), (2, Seals::All)] {
        let p = Profile::least(f).under(seals);
        let stores = Stores::new(&p);
        let (mut w, mut copy) = (stores.ready(1, ALL, 8), stores.ready(1, ALL, 8));
        let (x, key): (Set, _) = ((1 << (f + 1)) - 1, secret(&w));
        let next = asks(&w).find_map(|ask| ending(&w, &key, &ask, 0, signed)).unwrap();
        let next = Ask { approvers: x, ..next };
        let early = Ask { message: b"early".to_vec(), absent: next.online & !x, rounds: 1, ..next.clone() };
        let w1 = pass(&w, &key, &early).w1;
        let bit = |l: usize| (w1.as_flattened()[l % 1536] as u64 >> (l / 1536) & 1) << (l % 64);
        let truth: Vec<u64> = (0..96).map(|i| (64 * i..64 * (i + 1)).map(bit).sum()).collect();
        let seen = w.run(&early, ALL, &mut honest);
        swap(&mut w, &mut copy, x);
        assert!(w.run(&next, ALL, &mut honest).first(Stage::Release).is_some());
        let shown = seen.top(0).iter().zip(&truth).filter(|x| x.0 == x.1).count();
        let senders = seen.relay.unwrap().plan().places(1)[0].1;
        assert_eq!((shown, senders), if p.sealed() { (0, next.online) } else { (96, x) });
        assert_eq!(stores.ready(1, ALL, 8).run(&Ask { absent: 0, ..early }, ALL, &mut honest).top(0), truth);
    }
}

/// No marks, and a low part far from all edges.
fn all_pass(s: &Script, relay: &Relay, r: &mut Replies) {
    no_marks(s, relay, r);
    for &p in s.pieces.iter().filter(|_| s.stage == Stage::Low) {
        r.tell(p, vec![G / 2; relay.public_residues(p).len()], 23);
    }
}

/// A release, and one more on its attempt from this online set after copies have taken the place of hit. Cheater 0
/// takes any set and passes each check. If a party is absent, the others are told that all tests pass. The count of
/// polynomials of s_1 that the two give, or the first refusal.
fn twice(
    stores: &Stores,
    hit: Set,
    (online, absent): (Set, Set),
    engine: u64,
) -> Result<usize, (usize, Abort)> {
    let limits = Limits { engine, ..ALL };
    let (mut w, mut copy) = (stores.ready(4, ALL, 8), stores.ready(4, ALL, 8));
    let key = secret(&w);
    let both = |ask| {
        let ask = Ask { approvers: 0b11, ..ask };
        Some((ending(&w, &key, &ask, 0, signed)?, ending(&w, &key, &ask, 100, signed)?))
    };
    let (ask, next) = asks(&w).find_map(both).unwrap();
    let (one, gates) = (w.run(&ask, ALL, &mut honest), w.ask(0, 1).gates);
    swap(&mut w, &mut copy, hit);
    w.parties.iter_mut().for_each(|x| x.set_limits(limits));
    w.parties[0].set_limits(Limits { without: SETS, engine: CHECKS, ..ALL });
    let mut lie = if absent == 0 { honest } else { all_pass };
    let two = w.run(&Ask { online, absent, gates, ..next }, limits, &mut lie);
    two.refused.map_or(Ok(()), Err)?;
    let (z, other) = (one.first(Stage::Release).unwrap(), two.first(Stage::Release).unwrap());
    let c = [&one, &two].map(|x| x.script.as_ref().unwrap().tries[0].c);
    let gap: Poly = core::array::from_fn(|i| ring::sub(c[0][i], c[1][i]));
    let s1 = divide(&minus(z, other), &gap).unwrap();
    Ok(s1.chunks(256).zip(&key.s1).filter(|x| x.0 == x.1).count())
}

/// Two free sets of four among five meet in three parties. A cheater and one copy leave a good one, and two copies none.
/// If they go on without the good one, only the checks stop them.
#[test]
fn two_free_sets_need_a_good_party_in_both() {
    let p = Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) }.under(Seals::All);
    let stores = Stores::new(&p);
    let play = |(hit, absent, engine)| twice(&stores, hit, (0b10111, absent), engine);
    assert_eq!([(0b11, 0, 0), (0b111, 0, 0)].map(play), [Err((2, Abort::Used)), Ok(5)]);
    assert_eq!([(0b11, 0b100, 0), (0b11, 0b100, CHECKS)].map(play), [Err((1, Abort::Test)), Ok(2)]);
}

/// Copies of all but one member of a named set do not release again: with this member, with the other preparer in its
/// place, or alone, where only the checks stop them.
#[test]
fn a_named_set_needs_one_good_party() {
    let stores = Stores::new(&named().under(Seals::All));
    let play = |(hit, online, absent, engine)| twice(&stores, hit, (online, absent), engine);
    let whole = [(0b11011, 0b111, 0, 0), (0b11011, 0b1011, 0, 0), (0b111, 0b111, 0, 0)];
    assert_eq!(whole.map(play), [Err((2, Abort::Used)), Err((1, Abort::Used)), Ok(5)]);
    let alone = [(0b11011, 0b111, 0b100, 0), (0b11011, 0b111, 0b100, CHECKS)];
    assert_eq!(alone.map(play), [Err((1, Abort::Test)), Ok(1)]);
}

/// Among 3f + 1 a panel of a cheater and a copy opens its piece of Low alone, and the gate serves again. Seals are tried
/// with the tags at hand or with none, and open once all four are copied.
#[test]
fn a_gate_serves_once() {
    let play = |p: &Profile, limits: Limits, hit: Set, tags: bool| {
        let stores = Stores::new(p);
        let find = |run| {
            let w = stores.ready(run, limits, 16);
            let key = secret(&w);
            let ask = asks(&w).find_map(|x| ending(&w, &key, &x, 0, |e| *e == End::Z))?;
            let mut others = asks(&w).filter(|x| x.attempts != ask.attempts);
            let next = others.find_map(|x| ending(&w, &key, &x, 0, signed))?;
            drop(others);
            Some((run, ask, next, w, key))
        };
        let (run, ask, next, mut w, key) = (5..40).find_map(find).unwrap();
        let mut copy = stores.ready(run, limits, 16);
        let one = w.run(&Ask { rounds: 6, late: (5, 15 & !hit), ..ask.clone() }, limits, &mut no_marks);
        let (script, run) = w.parties[0].flight().unwrap();
        let (plan, mut v1) = (run.plan(), vec![0; 384]);
        for j in 0..2 {
            let mut message = one.sent[j].clone();
            if tags {
                seal(plan, 6, &run.digest(), j, &one.sent, &mut message);
            } else if plan.sealers(6).0 >> j & 1 == 1 {
                let body = message.len() - 32 * (plan.sealers(6).0.count_ones() as usize - 1);
                seed_engine::sealed::open(plan.guards(), 6, &run.digest(), j, &[], &mut message[..body]);
            }
            let at = plan.sent_at(plan.place_of_public(script.pieces[0]), j);
            let values = wire::take_values(&message[at], 384, 23).unwrap();
            v1 = plus(&v1, &values.iter().map(|x| x % Q).collect::<Vec<_>>());
        }
        w.parties.iter_mut().for_each(|x| x.withdraw());
        swap(&mut w, &mut copy, hit);
        let two = w.run(&next, limits, &mut honest);
        assert!(two.first(Stage::Release).is_some());
        let v2 = two.first(Stage::Low).unwrap();
        let (u1, u2) = (pass(&w, &key, &ask).u, pass(&w, &key, &next).u);
        (0..384).filter(|&n| ring::add(ring::sub(v1[n], v2[n]), u2[n]) == u1[n]).count()
    };
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let (sealed, lax) = (flat.under(Seals::All), Limits { without: SEAL_LOW, ..ALL });
    let open = [play(&flat, ALL, 3, true), play(&sealed, lax, 3, true), play(&sealed, ALL, 15, true)];
    assert_eq!(open, [384; 3]);
    assert_eq!([play(&sealed, ALL, 3, true), play(&sealed, ALL, 3, false)], [0, 0]);
}

/// The value at the point at of the polynomial through these points, modulo p.
fn through(points: &[(u32, u32)], at: u32) -> u32 {
    let factor = |x, o| fp::mul(fp::sub(at, o), fp::inverse(fp::sub(x, o)));
    let term =
        |&(x, y): &(u32, u32)| points.iter().filter(|o| o.0 != x).fold(y, |s, o| fp::mul(s, factor(x, o.0)));
    points.iter().map(term).fold(0, fp::add)
}

/// On five slots among 13, four cheaters and one copy join two groups of four good parties on two views of Top. The
/// count of true entries of (c - c') s_2 among twelve. With hit = 13 all are copied.
fn two_views(stores: &Stores, hit: usize) -> usize {
    let (mut w, mut copy, mut right) = (stores.ready(6, ALL, 5), stores.ready(6, ALL, 5), 0);
    let (p, key) = (w.parties[0].group().profile, secret(&w));
    let approval = Approval::new(w.parties[0].group(), b"", b"approved").unwrap();
    for a in 0..3 {
        let start = Ask { approvers: 0b11111, message: b"approved".to_vec(), ..w.ask(a, 0) }.encode(&w);
        let macs: Vec<_> = (0..13).map(|j| w.parties[j].sign(Some(&approval), &start).unwrap()).collect();
        (0..hit).for_each(|j| drop(copy.parties[j].sign(Some(&approval), &start).unwrap()));
        let add = |v: usize, s: Vec<u8>, j: usize| -> Vec<u8> {
            s.iter().zip(&macs[j][32 * (v - (j < v) as usize)..]).map(|(a, b)| a ^ b).collect()
        };
        let sum = |v: usize| (0..5).filter(|&j| j != v).fold(vec![0u8; 32], |s, j| add(v, s, j));
        let mut views = Vec::new();
        for view in 0..2 {
            let good = if hit == 5 { 5 + 4 * view..9 + 4 * view } else { 5..13 };
            let (who, mut last): (Vec<usize>, _) = ((0..5).chain(good).collect(), Vec::new());
            for &j in &who {
                let x = if view == 1 && j < hit { &mut copy.parties[j] } else { &mut w.parties[j] };
                if p.approval {
                    x.sign(Some(&approval), &[vec![REPLY], sum(j)].concat()).unwrap();
                }
                for r in 1..4 {
                    let mut reply = vec![0; 1 + x.flight().unwrap().1.plan().replied(r, j)];
                    reply[0] = REPLY;
                    if r == 1 {
                        let top = Seeds::Run((2 * a + view) as u64).get::<768>("top", 0, 0);
                        reply[1..].iter_mut().zip(top).for_each(|(b, x)| *b = x);
                    }
                    last.truncate(j);
                    last.resize(j, Vec::new());
                    last.push(x.sign(Some(&approval), &reply).unwrap());
                }
            }
            let x = if view == 1 { &mut copy.parties[0] } else { &mut w.parties[0] };
            let (script, run) = x.flight().unwrap();
            let (plan, s) = (run.plan(), script.tries[0].facts.index[0] % 5);
            last.resize(13, Vec::new());
            (0..13).for_each(|j| last[j].resize(plan.sent(4, j), 0));
            let point = |&j: &usize| {
                let mut message = last[j].clone();
                seal(plan, 4, &run.digest(), j, &last, &mut message);
                (j as u32 + 1, wire::take_values(&message[..180], 144, 10).unwrap())
            };
            let sent: Vec<_> = who.iter().map(point).collect();
            let read = |lane: usize| {
                let mut all: Vec<_> = sent.iter().map(|x| (x.0, x.1[lane] % 1021)).collect();
                all.extend((0..5).filter(|&o| o != s).map(|o| (fp::sub(0, o as u32), 0)));
                through(&all, fp::sub(0, s as u32))
            };
            views.push((script.tries[0].c, (20..24).map(|h| read(6 * h + 5)).collect::<Vec<_>>()));
        }
        let gap: Poly = core::array::from_fn(|i| ring::sub(views[1].0[i], views[0].0[i]));
        let e = ring::multiply(&gap, &key.s2[5]);
        let truth = |i: usize| ring::centre(e[64 * i]).rem_euclid(1021) as u32;
        right += (0..4).filter(|&i| fp::sub(views[1].1[i], views[0].1[i]) == truth(i)).count();
        w.parties.iter_mut().chain(&mut copy.parties).for_each(|x| x.withdraw());
    }
    right
}

#[test]
fn a_packed_fetch_opens_on_one_view() {
    let p = Profile::packed(4);
    let [plain, lean, all] = [p, p.under(Seals::Lean), p.under(Seals::All)].map(|p| Stores::new(&p));
    assert_eq!([two_views(&plain, 5), two_views(&lean, 13)], [12, 12]);
    assert!(two_views(&lean, 5) < 2 && two_views(&all, 5) < 2);
}
