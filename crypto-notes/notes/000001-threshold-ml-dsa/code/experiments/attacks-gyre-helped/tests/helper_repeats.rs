//! A helper that runs a passed batch again becomes a second sender (specification, sections 9, 10 and 12). The
//! coordinator is corrupt, and so are the first helpers. The next ones are copied, or start again on the same task
//! and seed, and the network replays the recorded batch to them. Once corrupt and copied helpers fill the overlap of
//! two legal sets of senders, one group goes out under two labels. The last two holders are good signers, and a false
//! reply in round 1 makes them answer one nonce under two challenges, on one approved message. All steps are real, but
//! for the plays among 25 helpers, where key and batch are dealt and a copy holds the same outputs.
#[path = "support/random.rs"]
mod random;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::dealer::{Shape, deal, prepare, senders};
use attacks_gyre_helped::judge::{KEY, key, report};
use attacks_gyre_helped::run::Rounds;
use attacks_gyre_helped::world::{Keys, request};
use gyre_helped::hand_off::{Request, Sender, collect, rules};
use gyre_helped::key::Public;
use gyre_helped::keygen::Committee;
use gyre_helped::pack::Geometry;
use gyre_helped::prepare::Preparer;
use gyre_helped::sign::Signer;
use random::{open, record};

/// The least count of senders that the rules admit.
fn least_senders(public: &Public) -> usize {
    let (signers, t) = (Vec::from_iter(0..public.threshold() as u32), public.threshold());
    let (level, nonces) = (public.level() as u32, vec![[0; 64]; t]);
    let mut request = Request { groups: vec![0], signers, nonces, level, senders: Vec::new() };
    while rules(public, &request).is_err() {
        request.senders.push(request.senders.len() as u32);
    }
    request.senders.len()
}

/// Hands group 0 off twice. The first helpers have a second sender and stand in both sets, which the others fill
/// from either end.
fn two_labels(
    public: &Public,
    (rid, shown): ([u8; 64], &[u8]),
    mut first: Vec<Sender>,
    again: Vec<Sender>,
    mut signers: Vec<Signer>,
) -> String {
    let (m, twice, n) = (first.len() as u32, again.len() as u32, least_senders(public) as u32);
    let sets = [Vec::from_iter(0..n), Vec::from_iter((0..twice).chain(m + twice - n..m))];
    let (mut seen, mut again) = (Vec::new(), Some(again));
    let s = [2, 1].map(|i| (signers.len() - i) as u32);
    for (lie, set) in sets.iter().enumerate() {
        let bytes = request(&mut signers, 0, &s, public.level(), set).encode();
        let mut replies = Vec::new();
        for &a in set {
            match first[a as usize].hand_off(public, &bytes) {
                Ok(reply) => replies.push(reply),
                Err(e) => return format!("sets of {n}: helper {a} refuses the second label ({e:?})"),
            }
        }
        let handed = collect(public, &rid, shown, &bytes, &replies).unwrap();
        (0..2).for_each(|q| assert!(signers[s[q] as usize].take(public, &handed.takes[q]).is_ok()));
        seen.push(open(public, &handed, (0, 0), &mut signers, &[lie as u32]).unwrap());
        first.splice(0..twice as usize, again.take().unwrap_or_default());
    }
    let s1 = from_two(&seen[0].psi, &seen[0].c_hat, &seen[1].psi, &seen[1].c_hat).unwrap();
    format!("sets of {n}: {}", key(public.pk(), &s1))
}

/// The task and the seed of the batch. A hit helper starts again on these, or on others.
const OLD: (u8, u8) = (3, 4);

/// A real batch on one lane.
fn real(c: Committee, corrupt: usize, hit: usize, restart: (u8, u8)) -> String {
    let keys = Keys::generate(&c, "helper repeats");
    let (public, key) = (&keys.public, |a: usize| keys.helpers[a].copy());
    let geo = Geometry::new(public.helpers(), public.corrupt(), 1).unwrap();
    let helper = |a, (task, seed)| Preparer::for_key(public, key(a), [task; 32], &[seed; 32], 1).unwrap();
    let mut helpers: Vec<Preparer> = (0..geo.m).map(|a| helper(a, OLD)).collect();
    let mut list: Vec<&mut dyn Rounds> = helpers.iter_mut().map(|h| h as _).collect();
    let (log, mut again) = (record(&geo, &mut list, &[OLD.0; 32]).unwrap(), Vec::new());
    for a in 0..corrupt + hit {
        let on = if a < corrupt { OLD } else { restart };
        let mut twin = helper(a, on);
        twin.round(&[on.0; 32]).unwrap();
        for round in &log.to[1..] {
            if let Err(e) = twin.round(&round[a]) {
                return format!("helper {a} refuses the replay ({e:?})");
            }
        }
        again.push(twin.sender(public).unwrap().0);
    }
    let rid = helpers[0].rid();
    let (first, shown): (Vec<_>, Vec<_>) = helpers.into_iter().map(|h| h.sender(public).unwrap()).unzip();
    two_labels(public, (rid, &shown[0]), first, again, keys.signers())
}

#[test]
fn a_restart_on_an_old_task_and_seed_gives_the_key() {
    let play = |restart| real(Committee::setting_a(4, 2, 1, 1).unwrap(), 1, 1, restart);
    report("setting A, 2 of 4, one corrupt, one restart", &play(OLD), &format!("sets of 3: {KEY}"));
    let refused = "helper 1 refuses the replay (Rule)";
    report("the same on the old seed and a new task", &play((5, OLD.1)), refused);
    report("the same on the old task and a new seed", &play((OLD.0, 5)), refused);
}

#[test]
fn copies_of_helpers_that_hold_no_key_give_the_key() {
    let (b, found) = (|| Committee::setting_b(3, 2, 7, 2, 1, 1).unwrap(), format!("sets of 5: {KEY}"));
    report("7 helpers, two corrupt, one copy", &real(b(), 2, 1, OLD), &found);
    report("7 helpers, nobody corrupt, three copies", &real(b(), 0, 3, OLD), &found);
    let refused = "sets of 5: helper 4 refuses the second label (Rule)";
    report("7 helpers, two corrupt, no copy", &real(b(), 2, 0, OLD), refused);
    report("7 helpers, nobody corrupt, two copies", &real(b(), 0, 2, OLD), refused);
}

/// Among 25 helpers with 8 corrupt.
fn dealt(k: usize, copies: usize) -> String {
    let dealt = deal(Shape { t: 2, n: 3, m: 25, h: 8, k, same: false }, "helper repeats");
    let [mut batch, mut same] = [0, 1].map(|_| prepare(&dealt, "batch", 1));
    let (first, mut again) = (senders(&dealt, &mut batch), senders(&dealt, &mut same));
    again.truncate(8 + copies);
    two_labels(&dealt.public, (batch.rid, &batch.shown[0]), first, again, dealt.signers())
}

#[test]
fn the_count_of_copies_among_25_helpers() {
    report("five lanes, 17 copies", &dealt(5, 17), &format!("sets of 25: {KEY}"));
    report("five lanes, 16 copies", &dealt(5, 16), "sets of 25: helper 24 refuses the second label (Rule)");
    report("one lane, one copy", &dealt(1, 1), &format!("sets of 17: {KEY}"));
    report("one lane, no copy", &dealt(1, 0), "sets of 17: helper 16 refuses the second label (Rule)");
}

/// At the most lanes that a shape admits: the most helpers that may stay silent, and the most honest helpers that need
/// no copy for two labels beside h corrupt ones.
fn spare(shapes: impl Iterator<Item = (usize, usize)>) -> String {
    let some = deal(Shape::a(2, 3, 1), "shapes").public;
    let (mut count, mut silent, mut good) = (0, 0, 0);
    for (h, m) in shapes {
        let k = (1..=h + 1).rev().find(|&k| Committee::setting_b(3, 2, m, h, k, k).is_some()).unwrap();
        let n = least_senders(&Public::new(some.rho(), some.t(), &some.kid(), [3, 2, m, h, k, k]).unwrap());
        (count, silent, good) = (count + 1, silent.max(m - n), good.max(2 * (m - n)));
    }
    format!("in {count} shapes at most {silent} may stay silent, and at most {good} need no copy")
}

#[test]
fn up_to_4h_plus_2_helpers_all_or_all_but_one_send() {
    let within = (1..64).flat_map(|h| (2 * h + 1..=128.min(4 * h + 2)).map(move |m| (h, m)));
    let expected = "in 2110 shapes at most 1 may stay silent, and at most 2 need no copy";
    report("M from 2h + 1 to 4h + 2", &spare(within), expected);
    let expected = "in 31 shapes at most 2 may stay silent, and at most 4 need no copy";
    report("M = 4h + 3", &spare((1..32).map(|h| (h, 4 * h + 3))), expected);
}
