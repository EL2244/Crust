//! Frazil for outside signers: copied signers, a helper that computes otherwise, approvals and spoiled work. All helpers
//! and signers are those of the crate. The adversary is the coordinator, with its record and the stores of the cheaters,
//! whose processes start again at will.
mod outside_rig;

use attacks_frazil::{each, outcome, quotient};
use harness::Meter;
use harness::meter::{Hop, Phase};
use outside_rig::runs::{Fail, Node, TWO, World};
use outside_rig::{Batch, Cell, Key, Lead, List, SEEDS, gain, key, made_up};
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::forms::Both;
use outside_tables::order::Order;
use outside_tables::profile::set;
use outside_tables::view::{self, Name};
use outside_tables::{Abort, Approval, Helper, hand, streams};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::large::{self, P};
use seed_engine::relay::Relay;

const CELLS: [Cell; 3] = [(3, 1, 3, 3), (5, 2, 4, 3), (7, 2, 3, 3)];

/// A third of the circle. A number that lies so much lower meets a bit 1 in most kits.
const THIRD: u64 = P / 3;

fn counts(l: &Lead, attempts: usize) -> [usize; 3] {
    [attempts, attempts.next_multiple_of(l.key.p.slots()), attempts]
}

/// All steps of a list up to the sum of the responses, with no showing.
fn response(l: &mut Lead, b: &Batch, items: [usize; 3], message: &[u8]) -> Result<(Vec<u32>, List), Abort> {
    let list = l.list(b, items, message)?;
    let d = l.mask(b, &list)?;
    let e = l.open(b, &list, d)?;
    l.answer(b, &list, &e)?;
    Ok((l.respond(b, &list)?, list))
}

/// One attempt in two lists. Between them the cheaters start again, and again acts on signer 2.
fn twice(cell: Cell, cheaters: usize, again: impl Fn(&mut Lead, &Batch) -> Result<(), Abort>) -> String {
    let mut l = Lead::new(cell);
    let b = l.batch(counts(&l, 2), |_, _| {});
    let (z, first) = response(&mut l, &b, [0, 0, 0], b"approved").unwrap();
    (0..cheaters).for_each(|i| l.copy(&b, i));
    let second = again(&mut l, &b).and_then(|_| response(&mut l, &b, [0, 1, 1], b"approved"));
    match second {
        Err(why) => format!("{why:?}"),
        Ok((other, x)) => {
            let s = quotient(&z, &other, &l.challenge(&b, &first), &l.challenge(&b, &x));
            format!("{} after {} approvals", gain(s.is_some_and(|s| l.key.signs(&s))), l.approvals)
        }
    }
}

#[test]
fn a_hit_signer_responds_under_two_challenges() {
    let copy = |l: &mut Lead, b: &Batch| {
        l.copy(b, 2);
        Ok(())
    };
    let spent = |new: u64| {
        move |l: &mut Lead, b: &Batch| {
            let name = Name { rid: b.rid, kind: 0, index: 0 };
            l.signers[2].sign(None, &[&[view::SPEND], &name.short()[..], &[3]].concat())?;
            l.again(b, 2, b.number + new)
        }
    };
    let play = |&cell: &Cell| {
        format!(
            "{}, two cheat, no helper cheats, no release. A copy after Take: {}. A Spend of the batch and old bytes for the \
             salt: {}. Controls: new bytes, {}; old bytes while the batch is held, {}; no copy, {}; a copy beside one cheater \
             and a good signer, {}",
            key(cell).title(),
            twice(cell, 2, copy),
            twice(cell, 2, spent(0)),
            twice(cell, 2, spent(9)),
            twice(cell, 2, |l, b| l.again(b, 2, b.number)),
            twice(cell, 2, |_, _| Ok(())),
            twice(cell, 1, copy)
        )
    };
    outcome("outside-signer-twice", &each(&CELLS, play));
}

/// Both lock keys from one list of twelve positions. After Open at each of them the first signers go back to the state
/// after Mask, and all get Open on other numbers.
fn locks(l: &mut Lead, back: usize) -> Result<Both, Abort> {
    let (b, from) = (l.batch(counts(l, 12), |_, _| {}), l.log.len());
    let list = l.long(&b, [0; 3], 12, b"approved")?;
    let sums: Vec<_> = (0..12).map(|i| l.mask(&b, &list.on(i))).collect::<Result<_, _>>()?;
    let before = l.log[from..].to_vec();
    let first: Vec<_> = (0..12).map(|i| l.open(&b, &list.on(i), sums[i])).collect::<Result<_, _>>()?;
    (0..back).for_each(|i| l.resume(&b, i, &before));
    let mut lock = Both::zeros([4, 1]);
    for (i, e) in first.iter().enumerate() {
        let other = l.open(&b, &list.on(i), large::sub(sums[i], THIRD))?;
        lock.p = (0..4).map(|c| large::mul(large::sub(other.p[c], e.p[c]), large::inverse(THIRD))).collect();
        // Both values in K agree if both numbers meet the same bit.
        if e.k[0].0 != other.k[0].0 {
            lock.k[0] = e.k[0].plus(&other.k[0]);
        }
    }
    l.close(&list);
    Ok(lock)
}

/// One list for each attempt of a batch. tell gives the number for Open, and moves the values of Open before Answer. The
/// judge reads the verdict at the sum of Mask less error. It counts, for refused and for passed attempts, those whose
/// response opens.
fn lists(
    l: &mut Lead,
    b: &Batch,
    tell: impl Fn(usize, u64) -> (u64, Both),
    error: impl Fn(usize) -> u64,
) -> [String; 2] {
    let mut count = [[0; 2]; 2];
    for y in 0..b.handed.attempts.len() {
        let list = l.list(b, [y; 3], b"approved").unwrap();
        let sum = l.mask(b, &list).unwrap();
        let (d, by) = tell(y, sum);
        let mut e = l.open(b, &list, d).unwrap();
        e.add(&by, &(1, K::ONE));
        let tokens = l.answer(b, &list, &e).unwrap();
        let bit = l.bit(b, &list, large::sub(sum, error(y))) as usize;
        count[bit] = [count[bit][0] + l.opens(b, &list, &tokens) as usize, count[bit][1] + 1];
        l.close(&list);
    }
    count.map(|x| format!("{} of {}", x[0], x[1]))
}

#[test]
fn a_copy_after_list_shows_both_lock_keys() {
    let play = |&cell: &Cell| {
        let mut l = Lead::new(cell);
        let alone = locks(&mut Lead::new(cell), 2).err().unwrap();
        let (lock, p) = (locks(&mut l, 3).unwrap(), l.key.p);
        let (mut truth, panel) = (Both::zeros([4, 1]), p.arc(0, p.keepers()));
        panel
            .iter()
            .for_each(|&a| truth.add(&l.key.shares[a].locks()[0], &streams::weight(&p, set(&panel), a, 0)));
        let right = lock.p == truth.p && lock.k[0].0 == truth.k[0].0;
        let mut later = |by: &dyn Fn(u64) -> (u64, Both)| {
            let b = l.batch(counts(&l, 12), |_, _| {});
            lists(&mut l, &b, |_, d| by(d), |_| 0)[0].clone()
        };
        let bits = later(&|d| (d, Both { p: vec![0; 4], k: lock.k.clone() }));
        let moved = |d| large::sub(d, THIRD);
        let number = later(&|d| {
            (moved(d), Both { p: lock.p.iter().map(|x| large::mul(*x, P - THIRD)).collect(), k: vec![] })
        });
        let (none, bare) = (later(&|d| (d, Both::default())), later(&|d| (moved(d), Both::default())));
        format!(
            "{}, two cheat. One copy after List shows both lock keys: {right}; with no copy the honest signer ends the \
             second Open with {alone:?}. Refused responses that open in later batches: {bits} by the key for bits, {number} on a false number. \
             Controls with no lock key: {none} on true values, {bare} on a false number",
            l.key.title()
        )
    };
    outcome("outside-locks", &each(&[CELLS[0], CELLS[2]], play));
}

/// The point of honest helper 0 for the mask of each kit is one too low, as under code that scales otherwise. Its product
/// with the lock key follows this point. So Open holds on a number that is a third of the circle lower, up to a term that
/// helpers 2 and 4 know.
#[test]
fn a_helper_that_is_off_by_one_opens_refused_responses() {
    let play = |&off: &u64| {
        let mut l = Lead::new((5, 2, 4, 3));
        let (p, key) = (l.key.p, l.key.clone());
        let b = l.batch([16; 3], |a, made| {
            made.wires.iter_mut().filter(|_| a == 0).for_each(|x| x.p[0] = large::sub(x.p[0], off));
        });
        // The weights of helper 0 in the sum of Mask and in the products.
        let senders = |y| Some(set(&p.senders(0, y))).filter(|s| s & 1 == 1);
        let (shown, all) = (
            |y| senders(y).map_or(0, |s| streams::weight(&p, s, 0, 0).0),
            streams::weight(&p, 0b11111, 0, 0).0,
        );
        // The point of the lock key at helper 0 is 8/15 of the key, 2/3 of that of helper 2 and -1/5 of that of helper 4.
        let (part, mut known) =
            (|a, b| large::mul(all, large::mul(a, large::inverse(b))), Both::zeros([4, 1]));
        known.add(&key.shares[2].locks()[0], &(part(2, 3), K::ZERO));
        known.add(&key.shares[4].locks()[0], &(part(P - 1, 5), K::ZERO));
        let tell = |y, d| (large::sub(large::add(d, shown(y)), part(8, 15)), known.clone());
        // The judge forms the true point of helper 0 from those of helpers 1, 2 and 3.
        let point = |a: usize, y: usize| b.made[a].wires[y].p[0];
        let real = |y| large::add(large::mul(3, large::sub(point(1, y), point(2, y))), point(3, y));
        lists(&mut l, &b, tell, |y| large::mul(shown(y), large::sub(point(0, y), real(y))))[0].clone()
    };
    let ends = each(&[1, 0], play);
    let line = format!(
        "5 helpers, helpers 2 and 4 cheat, all signers are honest. Refused responses that open on a false number: {} if \
         helper 0 is off by one, and {} if it is not",
        ends[0], ends[1]
    );
    outcome("outside-unequal", &[line]);
}

#[test]
fn each_approval_can_give_a_signature() {
    let play = |&cell: &Cell| {
        let x = key(cell);
        let (mut w, p, mut all) = (x.world(), x.p, Vec::new());
        (w.short, w.size) = (true, 12);
        w.coordinator.reschedule(Schedule { length: 12, least: 1, ..TWO }).unwrap();
        let with = |i: usize| ((1 << (p.t - 1)) - 1) | (1 << i);
        let mut sign = |w: &mut World, i| {
            all.push(w.sign(&mut Meter::new(p.parties()), with(i), b"approved").unwrap());
            all.sort();
            all.dedup();
            format!("{} signatures from {} lists", all.len(), w.coordinator.counts.lists)
        };
        let each = (p.t - 1..p.n).map(|i| sign(&mut w, i)).last().unwrap();
        // The coordinator forgets the list, so the pass is never shown.
        w.coordinator.discard();
        let more = sign(&mut w, p.n - 1);
        let Ok(Turn::List(entry)) = w.coordinator.begin(with(p.n - 1), b"", b"approved") else { panic!() };
        let mut on =
            |i| w.nodes[p.parties() - 1].signer().sign(Approval::new(&x.record, i, b"", b"approved"), &entry);
        let (fixed, _) =
            (on((with(p.n - 1) & !1) | (1 << (p.t - 1))).unwrap_err(), on(with(p.n - 1)).unwrap());
        format!(
            "{}, T - 1 cheat, one message. One set for each honest holder: {each}. One more approval, with no showing of the pass: {more}. Control, an \
             approval that names another set: {fixed:?}",
            x.title()
        )
    };
    outcome("outside-approvals", &each(&[(3, 1, 3, 2), (5, 2, 4, 3), (4, 1, 5, 2)], play));
}

/// A batch among four helpers that no signer asked for. If helper 3 is lost, the coordinator makes up its salt and Join.
fn unasked(lost: bool) -> String {
    let x = key((4, 1, 3, 3));
    let order = Order { counts: [2, 2, 2], short: true, turn: 0, signers: 7 };
    let mut all: Vec<_> = (0..4 - lost as usize).map(|a| x.helper(a)).collect();
    let mut salts: Vec<_> = (0..all.len()).map(|a| all[a].salt(&SEEDS.get("salt", a, 99)).unwrap()).collect();
    salts.resize(4, vec![3; 64]);
    let (request, plan) = (
        x.request(&order, &salts, &made_up(3)),
        frazil::batch::plan(&x.p.inner, &x.keys[0].terms, &order.inner()).unwrap(),
    );
    let mut relay = Relay::new(plan, &request.name(&[]));
    let mut sent: Vec<_> = all.iter_mut().map(|h| h.join(&request.encode()).unwrap()).collect();
    for r in 0.. {
        sent.resize(4, vec![0; sent[0].len()]);
        let (replies, last) = (relay.round(&sent).unwrap(), relay.ended());
        let next = |(h, b): (&mut Helper, &Vec<u8>)| if last { h.verdict(&[1; 48], b) } else { h.step(b) };
        match all.iter_mut().zip(&replies).map(next).collect() {
            Err(why) => return format!("a helper ends with {why:?} at reply {r}"),
            Ok(_) if last => break,
            Ok(next) => sent = next,
        }
    }
    format!("all helpers hand off, and each counts {} attempts", all[0].used()[1])
}

/// The end of a signing among four helpers and three signers, in which tamper changes or drops messages, and the attempts
/// that holder 0 keeps after the showing of a pass, if there is one, and a timeout of its open lists.
fn signing(
    tamper: impl FnMut(Hop, Vec<u8>) -> Option<Vec<u8>> + 'static,
    before: impl Fn(&Key, &mut World),
) -> [String; 2] {
    let x = key((4, 1, 3, 3));
    let (mut w, mut m) = (x.world().small(6), Meter::new(7));
    w.short = true;
    w.enrol(&mut m, 7).unwrap();
    before(&x, &mut w);
    m.tamper(tamper);
    let end = match w.sign(&mut m, 7, b"approved") {
        Ok(_) => {
            // The showing rides on the next List, which gets no approval here.
            if let Ok(Turn::List(next)) = w.coordinator.begin(7, b"", b"next") {
                w.nodes[4].signer().sign(None, &next).unwrap_err();
            }
            "a signature".into()
        }
        Err(Fail::Party(j, why)) => format!("it ends at party {j} with {why:?}"),
        Err(why) => format!("it ends with {why:?}"),
    };
    w.nodes[4].signer().withdraw();
    [end, format!("holder 0 keeps {} attempts", w.nodes[4].signer().held()[0])]
}

#[test]
fn one_party_spoils_batches_rows_and_lists() {
    let pool = |_: &Key, w: &mut World| {
        let order = w.coordinator.order(7, 6, true).unwrap();
        w.batch(&mut Meter::new(7), &order).unwrap();
    };
    let at = |phase, step, party| {
        move |h: &Hop| h.from_party && (h.phase, h.step, h.party) == (phase, step, party)
    };
    let (round, listed) = (at(Phase::Offline, 6, 3), at(Phase::Online, 1, 6));
    let flip = move |h: Hop, mut b: Vec<u8>| {
        b.iter_mut().take(round(&h) as usize).for_each(|x| *x ^= 1);
        Some(b)
    };
    let restart = |x: &Key, w: &mut World| {
        pool(x, w);
        w.nodes[6] = Node::Signer(Box::new(x.signer(6)));
    };
    let mut l = Lead::new((4, 1, 3, 3));
    let mut rows = |off: u64| {
        let b =
            l.batch([12; 3], |a, made| made.wires.iter_mut().filter(|_| a == 0).for_each(|x| x.p[1] ^= off));
        lists(&mut l, &b, |_, d| (d, Both::default()), |_| 0)[1].clone()
    };
    let (spoiled, whole) = (rows(1), rows(0));
    // Helper 0 keeps attempt 0 and coin 0, so its message ends with 128 bytes of commitments and three MACs.
    let seed = |h: &Helper, rid: &Digest, sent: &mut Vec<u8>| {
        let at = sent.len() - 96;
        sent[at - 1] ^= 1;
        let macs = (4..7).flat_map(|j| hand::verdict(&h.own().1[j], rid, &sent[at - 128..at], (0, j), 0));
        let macs: Vec<_> = macs.collect();
        sent[at..].copy_from_slice(&macs);
    };
    let b = l.bent([1, 2, 1], |_, _| {}, seed);
    let unseen = l.list(&b, [0; 3], b"approved").err().unwrap();
    let pass = |_, b| Some(b);
    let mut lines = vec![
        format!(
            "4 helpers, 3 signers, a pool of six attempts. No move: {}",
            signing(pass, pool).join(", and ")
        ),
        format!(
            "holder 2 is silent after List: {}",
            signing(move |h, b| (!listed(&h)).then_some(b), pool).join(", and ")
        ),
        format!("holder 2 starts again: {}", signing(pass, restart).join(", and ")),
        format!("helper 3 is lost. From the pool: {}", signing(|h, b| (h.party != 3).then_some(b), pool)[0]),
        format!(
            "  a new batch, on a salt and a Join that the coordinator makes up for it: {}",
            unasked(true)
        ),
        format!("a batch that no signer asked for: {}", unasked(false)),
        format!("helper 3 flips a bit in a round of a batch: {}", signing(flip, |_, _| {})[0]),
        format!(
            "helper 0 spoils its rows for kits: all take the batch, and {spoiled} passed responses open ({whole} on true rows)"
        ),
        format!(
            "helper 0 spoils its commitment to a seed: all take the batch, and Seeds ends with {unseen:?}"
        ),
    ];
    let b = l.batch([1, 2, 1], |_, _| {});
    let list = l.list(&b, [0; 3], b"approved").unwrap();
    let (d, again) = (l.mask(&b, &list).unwrap(), l.mask(&b, &list).unwrap_err());
    lines.push(format!(
        "Mask arrives twice: {again:?}, and Open then ends with {:?}",
        l.open(&b, &list, d).err().unwrap()
    ));
    outcome("outside-spoils", &lines);
}
