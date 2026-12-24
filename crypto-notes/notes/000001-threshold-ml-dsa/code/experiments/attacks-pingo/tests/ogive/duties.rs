//! What a caller loses where it neglects a duty, and the stated limits. Lists run through the crate's own coordinator.
use crate::frame::h;
use crate::making::Order;
use crate::params::Form::{Pairs, Slots, Three};
use crate::params::PART;
use crate::{Abort, Coordinator, Digest, Keeper, Made, Name, Next, Plan, PoolRelay};
use crate::{fresh, generated, keys, listing, stock, toss};
use attacks_pingo::{expect, forges, say};
use mldsa::ring;
use rayon::prelude::*;
use std::cell::RefCell;

/// The processes of a set, their coordinator and one pool.
struct Net {
    c: Coordinator,
    ks: Vec<Keeper>,
    pool: Name,
}

/// How a list ends.
#[derive(Debug, PartialEq)]
enum End {
    Signed(Vec<u8>),
    NoSignature,
    Spent,
    Stopped(Abort),
}

impl End {
    fn words(&self) -> &'static str {
        match self {
            End::Signed(_) => "signed",
            End::NoSignature => "released with no signature",
            End::Spent => "spent",
            End::Stopped(Abort::Malformed) => "stopped on a malformed reply",
            End::Stopped(Abort::Refused) => "refused",
            End::Stopped(_) => "stopped",
        }
    }
}

/// What a host answers to List, and a look at a round, which may change its replies.
type Host<'a> = &'a dyn Fn(&mut Keeper, &[u8]) -> Result<Vec<u8>, Abort>;
type Watch<'a> = &'a mut dyn FnMut(usize, &[Keeper], &[Vec<u8>], &mut [Vec<u8>]);

impl Net {
    fn new(key: &keys::World, label: &str, counts: (u16, u16)) -> Net {
        let n = if key.group.form() == Three { 3 } else { 4 };
        let (mut c, mut ks) = (key.coordinator((1 << n) - 1), Vec::from_iter((0..n).map(|i| key.process(i))));
        let pool = toss(&mut c, &mut ks, counts, &Vec::from_iter((0..n).map(|i| fresh(label, i, 0)))).0;
        Net { c, ks, pool }
    }

    /// One list. watch sees the processes, the requests and the replies of each stage, numbered from 1, and of the call,
    /// numbered 9. Under the number 0 it sees the processes just before the call.
    fn list(&mut self, approvers: u16, plan: Plan, msg: &[u8], host: Host, watch: Watch) -> End {
        let three = self.c.g.form() == Three;
        let (mut s, ask) = self.c.list(&self.pool, approvers, plan, b"", msg).unwrap();
        let name = s.name();
        let mut r: Result<Vec<_>, _> = self.ks.iter_mut().map(|k| host(k, &ask)).collect();
        let mut round = 0;
        let end = loop {
            let (next, asks, call) = match r.and_then(|r| s.step(&mut self.c, &r)) {
                Err(e) => break End::Stopped(e),
                Ok(Next::Spent(_)) => break End::Spent,
                Ok(Next::Released(sig, showings)) => {
                    for (k, x) in self.ks.iter_mut().zip(&showings) {
                        if three { k.reclaim(x).unwrap() } else { drop(k.call(x).unwrap()) }
                    }
                    break sig.map_or(End::NoSignature, End::Signed);
                }
                Ok(Next::Test(s, x)) => (s, x, false),
                Ok(Next::Call(s, x)) => (s, x, true),
            };
            let step = [[Keeper::flags, Keeper::call], [Keeper::score, Keeper::release]][usize::from(three)]
                [usize::from(call)];
            if call {
                watch(0, &self.ks, &asks, &mut []);
            }
            r = self.ks.iter_mut().zip(&asks).map(|(k, x)| step(k, x)).collect();
            round = if call { 9 } else { round + 1 };
            r.iter_mut().for_each(|r| watch(round, &self.ks, &asks, r));
            s = next;
        };
        self.ks.iter_mut().for_each(|k| k.close(&name));
        end
    }

    fn signs(&mut self, approvers: u16, msg: &[u8], host: Host) -> End {
        stock(&mut self.c, &mut self.ks, &self.pool, 24);
        let end = self.list(
            approvers,
            Plan { places: 24, first: 24, later: 1, slots: 0 },
            msg,
            host,
            &mut |_, _, _, _| (),
        );
        if let End::Signed(sig) = &end {
            harness::stock::assert_verifies(&self.c.g.pk, b"", msg, sig);
        }
        end
    }
}

/// A host whose application approves each message for the key of the process.
fn willing(k: &mut Keeper, ask: &[u8]) -> Result<Vec<u8>, Abort> {
    let x = crate::read_list(ask)?;
    if x.approvers >> (k.s.i - 1) & 1 == 1 { k.approve(ask, x.set, &x.ctx, &x.msg) } else { k.help(ask) }
}

/// The sets of one and of two parties whose pieces give a forgery, and the sets that may make a pool once party 1 is lost.
pub fn two_hold_the_key() {
    for (form, row, n) in [(Three, 1, 3), (Three, 3, 5), (Pairs, 13, 4)] {
        let key = generated(form, row, 3, n, 0);
        let all = Vec::from_iter((0..n).map(|i| key.process(i).s));
        let forge = |&(a, b): &(usize, usize)| {
            let (mut seen, mut s1) = (Vec::new(), [[0; 256]; 5]);
            for (u, x) in [a, b].iter().flat_map(|&i| all[i].held.iter().zip(&all[i].pieces)) {
                if !seen.contains(u) {
                    seen.push(*u);
                    (0..5).for_each(|l| ring::add_assign(&mut s1[l], &ring::lifted(&x.one()[l])));
                }
            }
            forges(&key.group.pk, &s1)
        };
        let two = Vec::from_iter((0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))));
        let (both, one) =
            (two.iter().filter(|x| forge(x)).count(), (0..n).filter(|&a| forge(&(a, a))).count());
        let left = (0..1u16 << n).filter(|s| {
            s & 1 == 0 && PoolRelay::begin(&key.group, *s, 16, [0, 16][usize::from(form == Three)]).is_ok()
        });
        let left = left.count();
        let (what, sets) = (if form == Three { "three signers" } else { "two pairs" }, two.len());
        say!(
            "{what}, N = {n}: {both} of {sets} sets of two forge; control, single parties: {one}; sets without party 1 that pass (P1): {left}"
        );
        expect(one == 0 && both == if form == Three { two.len() } else { 4 } && (left == 0) == (n < 5));
    }
}

/// Hosts keep a file of approvals, of which each list uses one up. Parties 1 and 2 approve, and party 3 helps.
pub fn approvals() {
    let keys = [0, 1].map(|run| generated(Three, 1, 2, 3, run));
    let (first, file) = (keys[0].group.gid, RefCell::new(Vec::new()));
    let approve = |msg: &'static [u8], parties: &[u16]| {
        file.borrow_mut().extend(parties.iter().map(|&i| (first, i, msg)))
    };
    let host = |by_gid: bool, k: &mut Keeper, ask: &[u8]| {
        let (x, own) = (crate::read_list(ask)?, (k.s.g.gid, k.s.i));
        let fits = |y: &(Digest, u16, &[u8])| y.1 == own.1 && y.2 == x.msg && (!by_gid || y.0 == own.0);
        let at = file.borrow().iter().position(fits);
        match at.map(|at| file.borrow_mut().remove(at)) {
            Some(_) => willing(k, ask),
            None => k.help(ask),
        }
    };
    let (loose, strict) =
        (|k: &mut Keeper, ask: &[u8]| host(false, k, ask), |k: &mut Keeper, ask: &[u8]| host(true, k, ask));
    let mut net = Net::new(&keys[1], "other key", (512, 512));
    approve(b"m", &[1, 2]);
    let ends = [net.signs(3, b"m", &strict), net.signs(3, b"not filed", &loose), net.signs(3, b"m", &loose)];
    let [by_gid, other, alone] = ends.each_ref().map(End::words);
    say!(
        "approvals for the first key, a list under the second: filed by message and party: {alone}; controls, filed by gid too: {by_gid}; another message: {other}"
    );
    // The coordinator reports a miss after each list, and the hosts approve again up to a cap.
    let signatures = |cap: usize| {
        let (mut net, mut all) = (Net::new(&keys[0], "again", (512, 512)), Vec::new());
        for list in 0..6 {
            approve(b"n", if list < cap { &[1, 2] } else { &[] });
            if let End::Signed(sig) = net.signs(3, b"n", &strict) {
                all.extend((!all.contains(&sig)).then_some(sig));
            }
        }
        all.len()
    };
    let (free, capped) = (signatures(6), signatures(1));
    say!(
        "six lists on one message after reported misses: {free} signatures; control, a cap of one list: {capped}"
    );
    // Party 3 cheats and is named as an approver beside party 1.
    let cheat = |k: &mut Keeper, ask: &[u8]| if k.s.i == 3 { willing(k, ask) } else { strict(k, ask) };
    let mut net = Net::new(&keys[0], "cheater", (512, 512));
    let none = net.signs(0b101, b"o", &cheat).words();
    approve(b"o", &[1]);
    let one = net.signs(0b101, b"o", &cheat).words();
    say!("one honest approval beside the cheater: {one}; control, none: {none}");
    expect(
        [alone, one] == ["signed"; 2] && [by_gid, other, none] == ["refused"; 3] && free > 3 && capped == 1,
    );
}

/// The cheater at place 2 foresees strings of the others, and tries own strings until the toss that it expects starts with
/// a zero byte.
pub fn foreseen_toss() {
    let key = generated(Three, 1, 3, 3, 0);
    let order = Order { form: Three, gid: key.group.gid, set: 7, attempts: 16, kits: 16 };
    let zero = |number: u64, foreseen: u64| {
        let toss_of = |all: &[[u8; 96]; 3]| {
            let digest =
                |i: usize, t: usize| order.digest(i as u16 + 1, t as u8, &all[i][48 * t..48 * t + 48]);
            let digests = Vec::from_iter((0..6).flat_map(|x| digest(x / 2, x % 2)));
            let part = |t: usize| Vec::from_iter(all.iter().flat_map(|r| r[48 * t..48 * t + 48].to_vec()));
            h(Three, b"coins").part(&order.pid(&digests, &part(0))).part(&part(1)).public::<64>()
        };
        let with = |right: u64, own: u64| {
            let other = |i: u64| fresh("toss", i as usize, if i < right { number } else { number + 100 });
            [other(0), other(1), fresh("toss", 2, own)]
        };
        let own = (0..).find(|&x| toss_of(&with(foreseen, x))[0] == 0).unwrap();
        let (mut c, mut ks) = (key.coordinator(7), Vec::from_iter((0..3).map(|i| key.process(i))));
        toss(&mut c, &mut ks, (16, 16), &with(2, own));
        ks[0].pools[0].toss[0] == 0
    };
    let [none, one, both] = [0, 1, 2].map(|foreseen| (0..8).filter(|&n| zero(n, foreseen)).count());
    say!(
        "the toss starts with a zero byte in {both} of 8 pools if both sources are foreseen; controls, one: {one}; none: {none}"
    );
    expect((both, one, none) == (8, 0, 0));
}

/// A count, not a move: the coordinator holds the recovery data of a run before any party does, so it can keep back each
/// key that it does not like. The count shows how many of the keys have zeros in the low bits of t1.
pub fn ended_runs() {
    let low: Vec<u8> =
        (0..512).into_par_iter().map(|run| generated(Three, 1, 3, 3, run).group.pk[32]).collect();
    let fit = [1, 2, 3, 4].map(|bits| low.iter().filter(|x| x.trailing_zeros() >= bits).count());
    say!("of 512 keys, those whose t1 starts with 1, 2, 3 and 4 zero bits: {fit:?}");
    expect((0..4).all(|b| (128 >> b) <= fit[b] && fit[b] <= (512 >> b)));
}

/// The cheater at place 2 changes what it sends, a list stalls, a List comes with no approval, and a link string is
/// changed on its way.
pub fn spoiled() {
    let key = generated(Three, 1, 2, 3, 0);
    let plan = Plan { places: 64, first: 64, later: 1, slots: 0 };
    let stocked = |key: &keys::World| {
        let mut net = Net::new(key, "spoiled", (64, 64));
        stock(&mut net.c, &mut net.ks, &net.pool, 64);
        net
    };
    // In the reply to Score, the pad of the first place of the list follows 12 bits for each place and 64 rows.
    let pad = |len: usize| {
        76 * (0..65).find(|s: &usize| (65 * s * (s + 1) / 2 + 12 * s).div_ceil(8) == len).unwrap()
    };
    type Change<'a> = &'a dyn Fn(&mut Vec<u8>);
    let cases: [(&str, usize, Change); 5] = [
        ("nothing", 1, &|_| ()),
        ("a bit of a count", 1, &|x| x[0] ^= 1),
        ("a bit of the word", 1, &|x| {
            let at = pad(x.len());
            x[at / 8] ^= 1 << (at % 8);
        }),
        ("a bit of a part", 9, &|x| x[100] ^= 1),
        ("the length of a reply (control)", 1, &|x| x.push(0)),
    ];
    let ends = cases.map(|(what, round, change)| {
        let mut net = stocked(&key);
        let end = net
            .list(3, plan, b"m", &willing, &mut |now, _, _, r| {
                if now == round {
                    change(&mut r[2])
                }
            })
            .words();
        say!("the cheater changes {what}: {end}; attempts spent: {}", 64 - net.ks[0].free());
        (end, 64 - net.ks[0].free())
    });
    let (lost, seen) = ("released with no signature", "stopped on a malformed reply");
    expect(ends == [("signed", 7), ("spent", 64), ("spent", 64), (lost, 7), (seen, 64)]);
    let mut net = Net::new(&key, "block", (64, 64));
    let (b, commit) = net.c.commit(&net.pool, 64).unwrap();
    let mut r = Vec::from_iter(net.ks.iter_mut().map(|k| k.commit(&commit).unwrap()));
    (0..64).for_each(|j| r[2][64 + 960 * j + 1] ^= 2);
    let (b, open) = b.committed(&net.c, &r).unwrap();
    let r = Vec::from_iter(net.ks.iter_mut().zip(&open).map(|(k, x)| k.open(x).unwrap()));
    let take = b.opened(&mut net.c, &r).unwrap();
    let opens = net.ks.iter_mut().all(|k| k.take(&take).is_ok());
    let end = net.list(3, plan, b"m", &willing, &mut |_, _, _, _| ()).words();
    say!("the cheater changes its part of each attempt of a block: Take passes: {opens}; the list: {end}");
    expect(opens && end == lost);
    // Whoever has seen the name of a pool names party 1 as a helper.
    let left = |key: &keys::World, approvers: u16, guessed: u8| {
        let mut net = stocked(key);
        let mut ask = listing(&net.c, &net.pool, approvers, &net.c.free, b"never approved").0;
        ask[0] ^= guessed;
        let k = &mut net.ks[0];
        let (first, second) = (k.help(&ask).is_ok(), k.help(&ask).is_ok());
        assert!(!second && k.lists().len() == usize::from(first));
        k.free()
    };
    let free = [left(&key, 0b110, 0), left(&key, 0b110, 1), left(&generated(Three, 1, 3, 3, 0), 7, 0)];
    say!(
        "a List with no approval leaves {} of 64 attempts free, and a second List does not close it; controls, a false name of the pool: {}; T = 3: {}",
        free[0],
        free[1],
        free[2]
    );
    let pairs = generated(Pairs, 13, 4, 4, 0);
    let link = |changed: bool| {
        let mut net = Net::new(&pairs, "link", (64, 0));
        let mut block = |bit: u8| {
            let (b, commit) = net.c.commit(&net.pool, 24).unwrap();
            let r = Vec::from_iter(net.ks.iter_mut().map(|k| k.commit(&commit).unwrap()));
            let (b, mut open) = b.committed(&net.c, &r).unwrap();
            *open[0].last_mut().unwrap() ^= bit;
            let r: Vec<_> =
                net.ks.iter_mut().zip(&open).map(|(k, x)| k.open(x).ok()).collect::<Option<_>>()?;
            let take = b.opened(&mut net.c, &r).unwrap();
            net.ks.iter_mut().map(|k| k.take(&take).ok()).collect::<Option<()>>()
        };
        let later = block(changed.into()).and_then(|()| block(0)).is_some();
        (
            net.list(
                15,
                Plan { places: 24, first: 24, later: 1, slots: 0 },
                b"m",
                &willing,
                &mut |_, _, _, _| (),
            )
            .words(),
            later,
        )
    };
    let (changed, kept) = (link(true), link(false));
    say!(
        "a link string changed before the first Open: the list: {}; a later Open passes: {}; control: {}, {}",
        changed.0,
        changed.1,
        kept.0,
        kept.1
    );
    expect(free == [0, 64, 64] && changed == ("stopped", false) && kept == ("signed", true));
}

/// Signatures, and how far y + c x leans along c x. This is a judge's measure: it reads all nonces, in both parts.
pub fn leaning() {
    let key = generated(Three, 1, 3, 3, 0);
    let one = |number: usize| {
        let (mut net, mut lean) = (Net::new(&key, &format!("lean {number}"), (1024, 2048)), Vec::new());
        let mut watch = |round: usize, ks: &[Keeper], asks: &[Vec<u8>], _: &mut [Vec<u8>]| {
            let (mut along, mut size) = (0.0, 0.0);
            for k in ks.iter().filter(|_| round == 0) {
                let (x, at) = (k.lists.last().unwrap(), usize::from(asks[0][16]) - 1);
                let (y, w) = (
                    &x.attempts[x.stage.places[at]].drawn[0].y,
                    rime::parts::times(65, &x.stage.picks[at].c, &k.pools[0].shares[0]),
                );
                for (weight, y, w) in [(1.0, y.one(), w.one()), (32.0, y.two(), w.two())] {
                    let shift = || w.as_flattened().iter().map(|&v| f64::from(v) / 3.0);
                    along += weight
                        * shift().zip(y.as_flattened()).map(|(s, &v)| s * (f64::from(v) + s)).sum::<f64>();
                    size += weight * shift().map(|s| s * s).sum::<f64>();
                }
            }
            lean.extend((round == 0).then(|| along / (size * 32.0 * key.group.row().v as f64).sqrt()));
        };
        let mut signed = 0;
        for m in 0..200u8 {
            if net.c.free() < 24 {
                stock(&mut net.c, &mut net.ks, &net.pool, 32);
            }
            if let End::Signed(sig) =
                net.list(7, Plan { places: 24, first: 5, later: 3, slots: 0 }, &[m], &willing, &mut watch)
            {
                signed += usize::from(harness::stock::verifies(&key.group.pk, b"", &[m], &sig));
            }
        }
        (signed, lean)
    };
    let parts: Vec<_> = (0..12).into_par_iter().map(one).collect();
    let (signed, lean) =
        (parts.iter().map(|p| p.0).sum::<usize>(), Vec::from_iter(parts.iter().flat_map(|p| &p.1)));
    let errors = lean.iter().copied().sum::<f64>() / (lean.len() as f64).sqrt();
    say!(
        "{} releases, {signed} signatures verify; for a judge with all nonces, y + c x leans by {errors:.1} standard errors",
        lean.len()
    );
    expect(errors.abs() < 3.0 && signed > 2200);
}

/// Lists of four places in the form with slots, one slot for each place. For each list with a dead place: the passes of
/// group 0, which only the judge knows, and the slots in the replies of place 0, a helper, and of a true copy of it.
fn slots() -> Vec<(usize, [Vec<u8>; 2])> {
    let key = generated(Slots, 13, 3, 4, 0);
    let (mut c, mut ks) = (key.coordinator(15), Vec::from_iter((0..4).map(|i| key.process(i))));
    let ((pool, tape), mut twin) =
        (toss(&mut c, &mut ks, (256, 0), &[0, 1, 2, 3].map(|i| fresh("fill", i, 0))), key.process(0));
    let Made::Kept(own) =
        twin.s.toss(&tape.first, &fresh("fill", 0, 0)).unwrap().0.step(&twin.s, &tape.asked[0][0]).unwrap()
    else {
        unreachable!()
    };
    twin.keep(*own).unwrap();
    let mut out = Vec::new();
    for m in 0..48u8 {
        let (commit, open, take) = stock(&mut c, &mut ks, &pool, 4);
        twin.commit(&commit).and_then(|_| twin.open(&open[0])).and_then(|_| twin.take(&take)).unwrap();
        let (s, ask) =
            c.list(&pool, 0b1110, Plan { places: 4, first: 1, later: 1, slots: 4 }, b"", &[m]).unwrap();
        let (name, r) = (s.name(), Vec::from_iter(ks.iter_mut().map(|k| willing(k, &ask).unwrap())));
        let Next::Test(_, asks) = s.step(&mut c, &r).unwrap() else { unreachable!() };
        let other = twin.help(&ask).and_then(|_| twin.flags(&asks[0])).unwrap();
        let (sent, _) = (ks[0].flags(&asks[0]).unwrap(), ks[2].flags(&asks[2]).unwrap());
        let flags =
            |p: usize| Vec::from_iter(ks[p].lists[0].chain.places.iter().map(|x| usize::from(x.marks.0[0])));
        let (own, far) = (flags(0), flags(2));
        if (0..own.len() - 1).any(|k| own[k] & far[k] == 1) {
            out.push((own.iter().sum(), [sent, other].map(|x| x[65 + 32 * own.len()..].to_vec())));
        }
        ks.iter_mut().chain([&mut twin]).for_each(|k| k.close(&name));
    }
    out
}

/// Prints how often a reading gives the passes, beside the best fixed guess, which it must not beat.
fn against_a_guess(what: &str, read: impl Fn(&[Vec<u8>; 2]) -> usize) {
    let lists = slots();
    let right = lists.iter().filter(|x| read(&x.1) == x.0).count();
    let guess = (0..5).map(|n| lists.iter().filter(|x| x.0 == n).count()).max().unwrap();
    say!(
        "{} lists with a dead place: {what} the passes in {right}, and the best fixed guess in {guess}",
        lists.len()
    );
    expect(lists.len() > 20 && right <= guess);
}

/// The coordinator alone compares the replies of a process and of its copy on the same requests.
pub fn copied_fill() {
    let equal = |[a, b]: &[Vec<u8>; 2]| a.chunks(PART).zip(b.chunks(PART)).filter(|(x, y)| x == y).count();
    against_a_guess("the equal slots of the two replies give", equal);
}

/// The coordinator alone reads the length of one reply. The copy is not used.
pub fn slot_length() {
    against_a_guess("the length of the reply gives", |x| x[0].len() / PART);
}
