//! Premises of the ties to Lean (lean/LAWS.md), played against the crate.
mod common;

use common::{fixed_signers, keys, listed, schedule};
use frazil::fixed::{Host, Moved, Mover, Names};
use frazil::items::Order;
use frazil::key::{GROUP_BYTES, Group, Share};
use frazil::profile::{BOTH, Form, GAMMA, Profile};
use frazil::{Coordinator, Party, families};
use harness::seed::{Seeds, fixed};
use harness::{Meter, meter::Phase};
use seed_engine::family::Family;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::{hash, wire};
use std::panic::{AssertUnwindSafe, catch_unwind};

type Messages = Vec<Vec<u8>>;

/// The eight rows that the claim Frazil.Main.returning leaves out: those among six and nine holders, and the others.
const SMALL: [(usize, usize, usize); 3] = [(5, 6, 2), (7, 9, 3), (5, 9, 3)];
const LARGE: [(usize, usize, usize); 5] = [(17, 19, 8), (17, 21, 8), (17, 23, 8), (21, 25, 10), (17, 25, 10)];

fn forms(rows: &[(usize, usize, usize)]) -> impl Iterator<Item = Profile> {
    rows.iter()
        .flat_map(|&(t, n, f)| [Form::Three, Form::Two].map(|form| Profile::row(form, t, n, f).unwrap()))
}

/// Numbers that follow from a label.
fn numbers(label: &str, index: usize) -> impl FnMut() -> usize + use<> {
    let mut x = hash::oracle("frazil/laws", &[label.as_bytes(), &index.to_le_bytes()]);
    move || {
        let mut b = [0; 4];
        x.squeeze(&mut b);
        u32::from_le_bytes(b) as usize
    }
}

/// The stored share of the key 0 on these keys. All its points are 0, and so they share the key at each degree.
fn zero_share(p: &Profile, keys: &Keys) -> Share {
    let group = [&p.encode()[..], &keys.terms.holders, &keys.name, &[3; 96], &[0; 6 * 736]].concat();
    assert_eq!(group.len(), GROUP_BYTES);
    let read = |len: usize| {
        let (head, vectors) = ([keys.me as u8; 33], vec![0; len]);
        let end = hash::digest("frazil/keys", &[&group, &head, &vectors, &keys.encode()]);
        Share::decode(&[&group[..], &head, &end, &vectors].concat())
    };
    let ring = p.slots * wire::bytes(p.small().m * BOTH, p.held()) + wire::bytes(GAMMA, 49);
    read(p.stored_lanes() * 3680 + ring).unwrap()
}

/// Change number c of a message, or of the place that it takes: other is a message of another party or round.
fn changed(message: &[u8], other: &[u8], c: usize, next: &mut impl FnMut() -> usize) -> Vec<u8> {
    let (mut out, len) = (message.to_vec(), message.len());
    let at = next() % len.max(1);
    match c % CHANGES {
        0 => out.clear(),
        1 => out.truncate(at),
        2 => out.truncate(len.saturating_sub(1)),
        3 => out.push(0),
        4 => out.resize(len + 1 + next() % 5000, 0xff),
        5 => out.fill(0),
        6 => out.fill(0xff),
        7 => out.iter_mut().for_each(|b| *b = next() as u8),
        8 => out = other.to_vec(),
        9 => out.iter_mut().zip(other).skip(at).for_each(|(b, x)| *b = *x),
        10 => out.iter_mut().skip(at).take(8).for_each(|b| *b = 0xff),
        11 => out.iter_mut().skip(at).take(64).for_each(|b| *b = 0),
        12 => out.iter_mut().take(1).for_each(|b| *b ^= 1),
        13 => out.iter_mut().rev().take(1).for_each(|b| *b ^= 0x80),
        _ => out.iter_mut().skip(at).take(1).for_each(|b| *b ^= 1 << (next() % 8)),
    }
    out
}
const CHANGES: usize = 18;

/// Runs a call on each item, on threads.
fn each<T: Send, U: Send>(items: &mut [T], call: impl Fn(usize, &mut T) -> U + Sync) -> Vec<U> {
    let ids: Vec<usize> = (0..items.len()).collect();
    Meter::new(items.len()).local(&ids, items, call)
}

/// Plays a case, and names it if it panics. True if a call refused.
fn case(name: String, play: impl FnOnce() -> bool) -> bool {
    catch_unwind(AssertUnwindSafe(play)).unwrap_or_else(|_| panic!("{name}"))
}

/// An honest run: the first messages, and for each call of the coordinator its replies and the answers to them.
struct Log {
    salts: Messages,
    rounds: Vec<(Messages, Messages)>,
}

type Cases = (usize, Option<usize>);

impl Log {
    /// The cases of holder j, count of them: a round and its reply, changed. Holders start at different places, and take
    /// all rounds in turn or only the one given.
    fn replies(&self, j: usize, (count, only): Cases) -> impl Iterator<Item = (usize, usize, Vec<u8>)> {
        let (rounds, n, mut next) = (self.rounds.len(), self.salts.len(), numbers("replies", j));
        (j * count..(j + 1) * count).map(move |k| {
            let k = only.map_or(k, |r| r + k * rounds);
            let (r, c) = (k % rounds, k / rounds + 7 * (k % rounds));
            let other = &self.rounds[if next() % 2 == 0 { r } else { next() % rounds }].0[next() % n];
            (r, c % CHANGES, changed(&self.rounds[r].0[j], other, c, &mut next))
        })
    }

    /// The messages of call r of the coordinator.
    fn sent(&self, r: usize) -> &Messages {
        if r == 0 { &self.salts } else { &self.rounds[r - 1].1 }
    }

    /// Case k at the coordinator: a call and its messages, one of them changed, left out or repeated.
    fn messages(&self, k: usize, calls: usize) -> (usize, Messages) {
        let (mut next, n, r) = (numbers("messages", k), self.salts.len(), k % calls);
        let (mut out, j, c) = (self.sent(r).clone(), next() % n, (k / calls + 7 * r) % (CHANGES + 4));
        match c {
            CHANGES => drop(out.remove(j)),
            19 => out.push(out[j].clone()),
            20 => out.clear(),
            21 => out.iter_mut().for_each(|x| *x = changed(x, &[], 7, &mut next)),
            _ => out[j] = changed(&out[j], &self.sent(next() % calls)[next() % n], c, &mut next),
        }
        (r, out)
    }
}

/// The holders of a row, with second keys if its signers are fixed.
struct Holders {
    p: Profile,
    shares: Vec<Share>,
    keys: Vec<Keys>,
    second: Option<(Family, Vec<Keys>)>,
}

impl Holders {
    fn new(p: &Profile) -> Holders {
        let mut keys = listed(p, Long::Aes, Seeds::Run(1)).0;
        Holders::of(p, each(&mut keys, |_, k| zero_share(p, k)), keys)
    }

    /// On streams from cSHAKE, with a key from key generation.
    fn generated(p: &Profile) -> Holders {
        let (on, mut m) = (listed(p, Long::Keccak, Seeds::Run(1)), Meter::new(p.n));
        m.begin(Phase::Keygen);
        Holders::of(p, keys::generate(&mut m, p, &on, Seeds::Run(1)).unwrap(), on.0)
    }

    fn of(p: &Profile, shares: Vec<Share>, keys: Vec<Keys>) -> Holders {
        let mut m = Meter::new(p.n);
        m.begin(Phase::Keygen);
        let second = families::for_signers(p, fixed_signers(p)).map(|family| {
            let second = keys::set_up_beside(&mut m, &keys, &family, Seeds::Run(1)).unwrap();
            (family, second)
        });
        Holders { p: *p, shares, keys, second }
    }

    fn mover(&self, j: usize) -> (Mover, Vec<u8>) {
        let (family, second) = self.second.as_ref().unwrap();
        Mover::new(&self.shares[j], (&self.keys[j], &second[j]), family, &fixed("move", j as u64)).unwrap()
    }

    fn host(&self) -> Host {
        let (family, second) = self.second.as_ref().unwrap();
        Host::new(self.shares[0].group(), &self.keys[0].terms, family.signers(), &second[0].name).unwrap()
    }

    /// An honest move.
    fn moved(&self) -> (Log, Vec<Moved>, Names) {
        let (second, mut host) = (&self.second.as_ref().unwrap().1, self.host());
        let (movers, salts): (Vec<_>, Messages) = (0..self.p.n).map(|j| self.mover(j)).unzip();
        let (mut movers, mut log) = (movers, Log { salts, rounds: Vec::new() });
        let own = |j: usize| (&self.shares[j], (&self.keys[j], &second[j]));
        loop {
            let replies = host.round(log.sent(log.rounds.len())).unwrap();
            if movers[0].waits_for_verdict() {
                let end = |(j, x): (usize, Mover)| x.finish(own(j).0, own(j).1, &replies[j]).unwrap();
                let moved = movers.into_iter().enumerate().map(end).collect();
                log.rounds.push((replies, Vec::new()));
                return (log, moved, host.names().unwrap());
            }
            let sent = each(&mut movers, |j, x| x.step(own(j).0, own(j).1, &replies[j]).unwrap());
            log.rounds.push((replies, sent));
        }
    }

    /// The parties, and a call that makes a coordinator.
    fn parties(self) -> (Vec<Party>, impl Fn() -> Coordinator + Sync) {
        let moved = self.second.is_some().then(|| self.moved());
        let (group, terms, pace) = (self.shares[0].group().clone(), self.keys[0].terms, schedule(&self.p));
        let (names, own) = (moved.as_ref().map(|x| x.2), self.shares.into_iter().zip(self.keys));
        let parties = match (self.second, moved) {
            (Some((_, second)), Some((_, moved, _))) => {
                let all = own.zip(second.into_iter().zip(moved));
                all.map(|((s, k), (l, x))| Party::for_signers(s, k, l, x).unwrap()).collect()
            }
            _ => own.map(|(s, k)| Party::new(s, k).unwrap()).collect(),
        };
        let lead = move || match &names {
            Some(names) => Coordinator::for_signers(&group, &terms, pace, names).unwrap(),
            None => Coordinator::new(&group, &terms, pace).unwrap(),
        };
        (parties, lead)
    }
}

/// Forgets all, and draws salt number j again.
fn restart(party: &mut Party, j: usize) -> Vec<u8> {
    party.abandon();
    party.discard();
    party.salt(&fixed("other", j as u64), &[]).unwrap();
    party.salt(&fixed("salt", j as u64), &[]).unwrap()
}

/// The call that is due in round r, or the other one.
fn answer(party: &mut Party, r: usize, reply: &[u8], due: bool) -> Result<Vec<u8>, frazil::Abort> {
    match (r, party.waits_for_verdict() == due) {
        (0, _) if due => party.join(reply),
        (_, true) => party.verdict(&[1; 48], reply),
        _ => party.step(reply),
    }
}

/// An honest batch with Commit.
fn batch(parties: &mut [Party], lead: Coordinator, order: &Order) -> Log {
    batch_from(0, parties, lead, order)
}

/// The same on the salts from this number on.
fn batch_from(first: usize, parties: &mut [Party], mut lead: Coordinator, order: &Order) -> Log {
    let mut log = Log { salts: each(parties, |j, x| restart(x, first + j)), rounds: Vec::new() };
    let (mut replies, mut last) = (vec![lead.request(order, &log.salts).unwrap(); parties.len()], false);
    loop {
        let r = log.rounds.len();
        let sent = each(parties, |j, x| answer(x, r, &replies[j], true).unwrap());
        log.rounds.push((replies, sent));
        if last {
            lead.committed(log.sent(r + 1)).unwrap();
            return log;
        }
        (replies, last) = lead.batch(log.sent(r + 1)).unwrap();
    }
}

/// An order of these attempts, kits and coins. In two rounds it has no kits, and one attempt or more.
fn order(p: &Profile, [attempts, kits, coins]: [usize; 3], short: bool) -> Order {
    let (three, turn) = (p.form == Form::Three, (p.t + attempts + kits) % p.n);
    Order { attempts: attempts.max(!three as usize), kits: kits * three as usize, coins, short, turn }
}

/// Each holder plays its part of a recorded batch again, with one reply changed or one call out of order, and takes
/// all later replies whether it refused or not.
fn holders_return(parties: &mut [Party], log: &Log, name: &str, cases: Cases) {
    let refused = each(parties, |j, party| {
        let mut play = |at: usize, reply: &[u8], due: bool| {
            restart(party, j);
            let call = |r: usize| if r == at { (reply, due) } else { (&log.rounds[r].0[j][..], true) };
            (0..log.rounds.len()).fold(false, |out, r| answer(party, r, call(r).0, call(r).1).is_err() | out)
        };
        let late = j % log.rounds.len();
        assert!(case(format!("{name}: holder {j}"), || play(late, &log.rounds[late].0[j], false)));
        let name = |r, c| format!("{name}: holder {j}, round {r}, change {c}");
        log.replies(j, cases).filter(|(r, c, b)| case(name(*r, *c), || play(*r, b, true))).count()
    });
    let refused = refused.iter().sum::<usize>();
    println!("{name}: holders refused {refused} of {} changes", cases.0 * parties.len());
    assert!(refused > 0);
}

/// The coordinator plays a recorded batch again, with the messages of one call changed.
fn relays_return(
    lead: impl Fn() -> Coordinator + Sync,
    (order, log): (&Order, &Log),
    name: &str,
    count: usize,
) {
    let calls = log.rounds.len() + 1;
    let refused = each(&mut vec![(); count], |k, _| {
        let ((at, changed), mut lead) = (log.messages(k, calls), lead());
        case(format!("{name}: case {k}, call {at}"), || {
            let sent = |r| if r == at { &changed } else { log.sent(r) };
            let mut refused = lead.request(order, sent(0)).is_err();
            // One call more than is due takes Commit as a round.
            (1..calls - 1 + k % 2).for_each(|r| refused |= lead.batch(sent(r)).is_err());
            refused |= lead.committed(sent(calls - 1)).is_err();
            lead.fail();
            refused
        })
    });
    println!(
        "{name}: the coordinator refused in {} of {count} cases",
        refused.iter().filter(|x| **x).count()
    );
    assert!(refused.contains(&true));
}

/// On each row, in both forms, a batch for each order, with so many cases at each holder and at the coordinator.
fn batches_return(rows: &[(usize, usize, usize)], orders: &[([usize; 3], bool, usize, usize)]) {
    for p in forms(rows) {
        let (mut parties, lead) = Holders::new(&p).parties();
        for &(sizes, short, holders, relays) in orders {
            let order = order(&p, sizes, short);
            let (log, name) =
                (batch(&mut parties, lead(), &order), format!("{:?} {} of {}", p.form, p.t, p.n));
            let name = format!("{name}, {order:?}, {} rounds", log.rounds.len());
            if holders > 0 {
                // An attempt costs far more than a kit.
                let count = holders.div_ceil(1 + 9 * order.attempts.min(1));
                holders_return(&mut parties, &log, &name, (count, None));
            }
            if relays > 0 {
                relays_return(&lead, (&order, &log), &name, relays);
            }
        }
    }
}

/// Holders and the coordinator play a recorded move again in the same ways.
fn moves_return(p: &Profile, count: usize) {
    let holders = Holders::new(p);
    let (log, second) = (holders.moved().0, &holders.second.as_ref().unwrap().1);
    let rounds = log.rounds.len();
    let refused = each(&mut vec![(); p.n], |j, _| {
        let (share, keys) = (&holders.shares[j], (&holders.keys[j], &second[j]));
        let play = |at: usize, reply: &[u8], end: usize| {
            let (mut mover, call) =
                (holders.mover(j).0, |r: usize| if r == at { reply } else { &log.rounds[r].0[j][..] });
            let refused = (0..end).fold(false, |out, r| mover.step(share, keys, call(r)).is_err() | out);
            mover.finish(share, keys, call(end.min(rounds - 1))).is_err() | refused
        };
        let end = |x| case(format!("{p:?}: holder {j} ends after {x}"), || play(rounds, &[], x));
        assert!((0..=rounds).all(|x| end(x) == (x != rounds - 1)));
        let name = |r, c| format!("{p:?}: holder {j}, round {r}, change {c}");
        log.replies(j, (count, None))
            .filter(|(r, c, b)| case(name(*r, *c), || play(*r, b, rounds - 1)))
            .count()
    });
    let hosts = each(&mut vec![(); count * p.n], |k, _| {
        let ((at, changed), mut host) = (log.messages(k, rounds), holders.host());
        let sent = |r| if r == at { &changed } else { log.sent(r % rounds) };
        case(format!("{p:?}: case {k}, call {at}"), || {
            (0..rounds).fold(false, |out, r| host.round(sent(r)).is_err() | out)
                | host.round(sent(rounds)).is_ok()
        })
    });
    println!("{:?} {} of {}: {} cases at holders and at the coordinator", p.form, p.t, p.n, count * p.n);
    assert!(refused.iter().sum::<usize>() > 0 && hosts.contains(&true));
}

/// Refine.Frazil.Holder.Rounds: start, step and finish of a batch return at a holder, on all bytes.
#[test]
fn law_rounds_batches_return() {
    batches_return(&SMALL, &[([0, 3, 128], true, 12, 0)]);
}

/// The same, with each change on the reply that opens the squares of lifted bits, which the holder reads itself.
#[test]
fn law_rounds_squares_return() {
    for p in forms(&SMALL) {
        let ((mut parties, lead), order) = (Holders::new(&p).parties(), order(&p, [0, 3, 0], true));
        let log = batch(&mut parties, lead(), &order);
        holders_return(&mut parties, &log, "squares", (CHANGES / p.n, Some(2)));
    }
}

/// The same on a key from key generation, with streams from cSHAKE and late approval where the row has it. Beside single
/// changes, all replies from some round on are those of another batch, which have the true form and false values.
#[test]
fn law_rounds_other_batch_returns() {
    for p in forms(&[SMALL[0], SMALL[2]])
        .map(|p| Some(p.with_late_approval(true)).filter(Profile::valid).unwrap_or(p))
    {
        let ((mut parties, lead), order) = (Holders::generated(&p).parties(), order(&p, [1, 2, 1], true));
        let (other, log) =
            (batch_from(32, &mut parties, lead(), &order), batch(&mut parties, lead(), &order));
        holders_return(&mut parties, &log, "generated", (1, None));
        each(&mut parties, |j, party| {
            let rounds = log.rounds.len();
            let from = 2 + j * j % (rounds - 2);
            restart(party, j);
            let reply = |r: usize| &(if r < from { &log } else { &other }).rounds[r].0[j];
            let play = || (0..rounds).fold(false, |out, r| answer(party, r, reply(r), true).is_err() | out);
            assert!(case(format!("{p:?}: holder {j}, from round {from}"), play));
        });
    }
}

/// Refine.Frazil.Desk.Batches: batch::plan and Relay::new return on orders at and past the ends of their ranges, at each
/// turn, on all eight rows.
#[test]
fn law_batches_orders_return() {
    let late = |p: Profile| [p, p.with_late_approval(true)];
    let mut all: Vec<_> = forms(&SMALL).chain(forms(&LARGE)).flat_map(late).filter(Profile::valid).collect();
    let taken = each(&mut all, |_, p| {
        let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long: Long::Aes, slots: p.slots };
        let group = Group::decode(&[&p.encode()[..], &[7; 64], &[3; 160], &[0; 6 * 736]].concat()).unwrap();
        let names = Names { signers: fixed_signers(p), setup: [1; 64], last: [2; 64] };
        let mut lead = match p.fixed() {
            true => Coordinator::for_signers(&group, &terms, schedule(p), &names).unwrap(),
            false => Coordinator::new(&group, &terms, schedule(p)).unwrap(),
        };
        let sizes = |most: usize| [0, 1, p.slots - 1, p.slots + 1, most, most + 1, 1 << 16, usize::MAX];
        let turns = (0..p.n + 1).chain([256, usize::MAX]);
        let pairs = sizes(128).into_iter().flat_map(|a| sizes(512).map(|k| (a, k)));
        let orders = pairs.zip(turns.cycle()).zip(sizes(128).into_iter().take(5).cycle()).enumerate();
        let order =
            |(i, (((attempts, kits), turn), coins))| Order { attempts, kits, coins, short: i % 3 > 0, turn };
        let more = sizes(128).map(|coins| Order { attempts: 1, kits: 0, coins, short: true, turn: 0 });
        let salts = vec![vec![1; 64]; p.n];
        let ask = |o: &Order| !case(format!("{p:?}, {o:?}"), || lead.request(o, &salts).is_err());
        orders.map(order).chain(more).filter(ask).count()
    });
    println!("orders taken: {taken:?}");
    assert!(taken.iter().all(|&x| x > 5));
}

/// The same premise: the calls of the relay return at the coordinator, on all messages.
#[test]
fn law_batches_relays_return() {
    batches_return(&SMALL, &[([0, 3, 128], true, 0, 600)]);
}

/// Refine.Frazil.Second.Steps: the calls of the run, the draw of masks and the relay return in a move of the key.
#[test]
fn law_steps_moves_return() {
    forms(&SMALL[2..]).for_each(|p| moves_return(&p, 400));
}

/// The first two with each change in each round, on long circuits and on the largest order. Record: runs/laws-long.txt.
#[test]
#[ignore = "an hour of processor time"]
fn long_batches_return_among_six_and_nine() {
    let all = [([0, 1, 0], true, 80, 600), ([1, 1, 1], true, 800, 600), ([4, 7, 2], false, 300, 1600)];
    batches_return(&SMALL, &all);
    batches_return(&SMALL, &[([128, 512, 128], true, 10, 60)]);
}

/// The first two on the rows on all sets among 19, 21 and 23 holders.
#[test]
#[ignore = "a batch among 23 holders draws from 490,314 seeds"]
fn long_batches_return_among_19_to_23() {
    batches_return(&LARGE[..1], &[([0, 10, 1], true, 6, 600), ([1, 1, 1], false, 20, 200)]);
    batches_return(&LARGE[1..3], &[([1, 1, 1], true, 10, 200)]);
}

/// All three on the coverings among 25 holders.
#[test]
#[ignore = "two hours of processor time"]
fn long_batches_and_moves_return_among_25() {
    batches_return(&LARGE[3..], &[([0, 10, 1], true, 6, 600), ([1, 1, 1], false, 20, 200)]);
    forms(&LARGE[4..]).for_each(|p| moves_return(&p, 12));
}
