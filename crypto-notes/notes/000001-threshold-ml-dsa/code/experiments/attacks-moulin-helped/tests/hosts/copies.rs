//! One repeat or copy at an honest signer (specification, section 7, and the proof for the sealed layer). A process
//! that starts again on the seeds of a recorded batch stands for a source that repeats in its period, and for a copy.
//! A sound party runs once, so its messages can only be replayed. Helpers are sound unless a play lists them.
use crate::four::{Desk, Phase, answers, cut, joined, over, pad, phase, plus, prepared, start, sum};
use crate::run::framed;
use crate::world::{Helped, Record, World, open, ready};
use crate::{layer, recorded, upto};
use attacks_moulin_helped::{at_zero, forges};
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::LEN_K;
use moulin_core::hash::prf;
use moulin_core::ntt::forward_each;
use moulin_core::pick::Pick;
use moulin_core::statistic::{GRAM, Gram, MASKED_NOISE, factors_on};
use moulin_helped::committee::batch;
use moulin_helped::deposit::Ready;
use moulin_majority::Abort;
use moulin_majority::channel::{Channel, Message};
use moulin_majority::committee::{KEY, SHARE, Task};
use moulin_majority::prepare::{Early, Either, Outputs, Prepare, Program, placed};
use moulin_majority::rounding::candidates;
use moulin_majority::sealed::MARK;
use moulin_majority::sign::statistic;
use moulin_majority::suite::{FAILED_STREAM, FAILED_TAG};
use moulin_majority::wire::Landed;
use std::cell::RefCell;

/// The batches of the parties that start again on these draws and get the recorded replies, if none refuses.
fn again(w: &World, record: &Record, running: &[(usize, u64)]) -> Option<Vec<Ready>> {
    let branch = w.branch::<Helped>(record, running, record.rounds.len(), |_, _| {})?;
    Some(branch.steps.into_iter().filter_map(ready).collect())
}

/// A false sum of round 1, which gives other challenges.
fn moved(w: &[Fq]) -> Vec<Fq> {
    w.iter().map(|&x| x + Fq::from_i64(1 << 19)).collect()
}

/// What the coordinator holds after attempt a has signed the one approved message.
struct Signed {
    record: Record,
    desk: Desk,
    a: u8,
    old: Phase,
}

fn signed(w: &World) -> Signed {
    let (t, n) = (w.on.committee.t(), w.on.committee.n());
    let (record, mut desk, _, mut held) = prepared(w, &batch(&w.on, &upto(n), &upto(t), 4, 0, 0).unwrap());
    let (left, m) = (desk.ready.batch().left(), framed(b"", b"approved"));
    let run = |&a: &u8| (a, phase(&mut desk, &upto(n), &mut held[..t], &[a], &m));
    let (a, old) = left.iter().map(run).find(|(_, phase)| !phase.signatures.is_empty()).unwrap();
    Signed { record, desk, a, old }
}

/// Signer 1 starts again on a draw, and so do the next signers, who are corrupt. The coordinator reports a false w on
/// the same request, then the true v and the old replies on both checks. The last sum moves by the difference of the
/// challenges times s1. The coordinator reads messages alone, so the play is the same if all these signers are copies.
fn second_challenge(w: &World, signed: &Signed, corrupt: usize, draw: u64) -> String {
    let (Signed { record, desk, a, old }, m) = (signed, framed(b"", b"approved"));
    let running = Vec::from_iter((0..=corrupt).map(|i| (i, if i == 0 { draw } else { 0 })));
    let Some(mut copies) = again(w, record, &running) else {
        return "signer 1 refuses the old replies".into();
    };
    let (mut all, mut sent) = start(&mut copies, &[*a], &m);
    let true_w = cut(1, 1, &old.replies[0]).1;
    for r in 1..5 {
        sent.extend_from_slice(&old.sent[r - 1][corrupt + 1..]);
        if r < 4 {
            let (new, before) = (sum(r, 1, &sent), cut(r, 1, &old.replies[r - 1]));
            // The coordinator's own share of the verdicts reads no reply.
            let verdicts = || plus(&plus(&before.1, &sum(r, 1, &old.sent[r - 1]).1, -1), &new.1, 1);
            let told = match r {
                1 => (vec![], moved(&true_w)),
                2 => (new.0, before.1),
                _ => (before.0.clone(), verdicts()),
            };
            sent = answers(&mut all, &mut copies, &joined(&told));
        }
    }
    let change = plus(&sum(4, 1, &sent).0, &sum(4, 1, &old.sent[3]).0, -1);
    let change = Vec::from_iter(change.iter().map(|z| Fq::from_i64(z.centred())));
    let [c, d] = [&true_w, &moved(&true_w)].map(|w| desk.pick(*a, &m, w).unwrap().c);
    let s1 = over(&change, &std::array::from_fn(|i| d[i] - c[i]));
    let answers = sent[0].iter().any(|&x| x != 0);
    format!("signer 1 answers round 4: {answers}, forgery: {}", forges(&w.on, &s1))
}

#[test]
fn one_repeat_at_the_honest_signer_gives_the_key() {
    let key = "signer 1 answers round 4: true, forgery: true";
    for (shape, sealed) in [([2, 1, 3], true), ([2, 1, 3], false), ([3, 2, 5], true)] {
        let w = recorded(shape, sealed);
        let signed = signed(&w);
        let plays = [(shape[0] - 1, 0), (shape[0] - 1, 1), (shape[0] - 2, 0)];
        let got = plays.map(|(corrupt, draw)| second_challenge(&w, &signed, corrupt, draw));
        println!(
            "play: {shape:?}, {}: the old draw, a new one, and beside a sound signer: {got:?}",
            layer(sealed)
        );
        let beside_sound = "signer 1 answers round 4: false, forgery: false";
        assert_eq!(got, [key, "signer 1 refuses the old replies", beside_sound]);
    }
}

/// A party's points of the mask of the key, and for each live attempt those that the statistic reads.
type Points = (Vec<Fp>, Vec<[Vec<Fp>; 2]>);

thread_local! {
    static KEPT: RefCell<Points> = const { RefCell::new((Vec::new(), Vec::new())) };
}

/// The program of a batch, which leaves these points for its caller.
struct Spy(Either);

impl Program for Spy {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }
    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        self.0.step(e, landed)
    }
    fn outputs(self) -> Outputs {
        let (outputs, mut rows) = (self.0.outputs(), Vec::new());
        for made in outputs.attempts.iter().flatten() {
            let mut slots = made.nonce.to_vec();
            forward_each(&mut slots);
            rows.push([[&slots[..], &made.correlation].concat(), made.coin.to_vec()]);
        }
        KEPT.set((outputs.mask.to_vec(), rows));
        outputs
    }
}

/// The points of a party in a recorded batch, from its run keys. They do not read its dither seeds.
fn replayed(w: &World, record: &Record, place: usize, keys: &[u8]) -> Points {
    let (nonce, seeds) = (&record.rounds[0].sent[place][..KEY], vec![0; KEY * candidates(&record.task)]);
    let mut spy = Prepare::<Spy>::replay(&record.task, &w.on.key, place, nonce, &seeds, keys);
    for round in &record.rounds {
        if spy.is_early() {
            spy.round(&round.reply.to(place)).unwrap();
        }
    }
    KEPT.take()
}

/// The channel that the disk of a party gives for a recorded batch.
fn from_disk(w: &World, record: &Record, place: usize) -> Channel {
    let mut ch = Channel::new(record.task.group.clone(), place, placed(&w.shares[place], &record.task.group));
    ch.session = record.task.session(&record.rounds[0].reply.common);
    ch.derive_session_keys();
    ch
}

/// The points of v that a fallen party would hold on these challenges. Its disk gives its shares again, of spent
/// attempts too.
fn values(w: &World, record: &Record, desk: &Desk, place: usize, picks: &[Pick]) -> Vec<Fp> {
    let (batch, gram) = (desk.ready.batch(), &w.shares[place].mod_p[SHARE - 128..SHARE]);
    let point = |(pick, [row, coin]): (&Pick, [Vec<Fp>; 2])| {
        let factors = factors_on(Gram::Scaled, &batch.params, &pick.c, &pick.cc, &batch.difference);
        Fp::dot(&factors[..GRAM], &row) + Fp::dot(&factors[GRAM..MASKED_NOISE], gram) + coin[0]
    };
    let rows = replayed(w, record, place, &from_disk(w, record, place).session_keys()).1;
    picks.iter().zip(rows).map(point).collect()
}

/// At 3 of 5 with f = 2 no party is corrupt during batch and phase. One copy of signer 1 gets the same request and a
/// false w, answers round 2, and ends. Two parties fall later, when only their disks are left. The test counts the
/// attempts on which the adversary reads v for a second challenge under the first mask.
#[test]
fn a_copy_and_a_later_fall_show_two_values_under_one_mask() {
    let w = recorded([3, 2, 5], true);
    let task = batch(&w.on, &upto(5), &[1, 2, 3], 4, 0, 0).unwrap();
    let (record, mut desk, _, mut held) = prepared(&w, &task);
    let (left, m) = (desk.ready.batch().left(), framed(b"", b"approved"));
    let old = phase(&mut desk, &upto(5), &mut held[..3], &left, &m);
    let told = moved(&cut(1, left.len(), &old.replies[0]).1);
    let mut copy = again(&w, &record, &[(0, 0)]).unwrap();
    let mut process = start(&mut copy, &left, &m).0;
    let sent = cut(2, left.len(), &answers(&mut process, &mut copy, &joined(&(vec![], told.clone())))[0]).0;
    drop((process, copy));
    let picks =
        Vec::from_iter(left.iter().zip(told.chunks(LEN_K)).map(|(&a, w)| desk.pick(a, &m, w).unwrap()));
    let (context, weight) =
        (desk.contexts(&left, &m, &told)[1], task.group.weight::<Fp>(&[0, 1, 2], 0).inv());
    let read = |fallen: [usize; 2]| {
        let mut own = sent.clone();
        for j in fallen.into_iter().filter(|&j| j < 3) {
            own = plus(&own, &pad(&w, &task, j, &[0, j], &context, own.len()), 1);
        }
        let [a, b] = fallen.map(|j| values(&w, &record, &desk, j, &picks));
        let points = [1, fallen[0] as u8 + 1, fallen[1] as u8 + 1];
        at_zero(&points, &[&Vec::from_iter(own.iter().map(|&x| weight * x)), &a, &b])
    };
    // The judge reads the batches of both helpers, and that of signer 3 as it was.
    held[2] = again(&w, &record, &[(2, 0)]).unwrap().remove(0);
    let truth = Vec::from_iter(held[2..].iter().map(|ready| {
        let live = ready.batch().attempts.iter().flatten();
        Vec::from_iter(live.zip(&picks).map(|(attempt, pick)| statistic(ready.batch(), pick, attempt)))
    }));
    let truth = at_zero(&[3, 4, 5], &[&truth[0], &truth[1], &truth[2]]);
    let first = cut(2, left.len(), &old.replies[1]).0;
    let right =
        |read: Vec<Fp>| (0..left.len()).filter(|&i| read[i] == truth[i] && read[i] != first[i]).count();
    let got = [left.len(), right(read([1, 2])), right(read([1, 3]))];
    println!(
        "play: attempts, and values read once both other signers, or a signer and a helper, have fallen: {got:?}"
    );
    assert_eq!(got, [4, 4, 0]);
}

/// Under the layer no party is corrupt during the batch. Copies of signer 1 and of the listed helpers get End after the
/// first reply, while the batch becomes ready. The listed signers are sound, and their disks are read later. These give
/// the missing tags on the failure, the disclosure of signer 1 gives its mask, and its share less this mask is public.
fn late_disclosure(w: &World, record: &Record, helpers: &[usize], fallen: &[usize]) -> &'static str {
    let n = w.shares.len();
    let running = Vec::from_iter([0].iter().chain(helpers).map(|&i| (i, 0)));
    let (group, mut wire) = (&record.task.group, vec![vec![0; MARK * (n - 1)]; n]);
    for (i, copy) in w.branch::<Helped>(record, &running, 1, |_, _| {}).unwrap().all {
        wire[i] = copy.disclose().unwrap();
    }
    let session = record.task.session(&record.rounds[0].reply.common);
    for &j in fallen {
        let keys = placed(&w.shares[j], group);
        let tag = |k: usize| {
            prf(&keys[KEY * k..][..KEY], FAILED_TAG, &[&group.number(j), &group.number(k), &session])
                .bytes::<MARK>()
        };
        wire[j] = (0..n).filter(|&k| k != j).flat_map(tag).collect();
    }
    let Some(shown) = open(FAILED_STREAM, &session, group, &wire, 0, true) else {
        return "the disclosure stays shut";
    };
    let mask = replayed(w, record, 0, &shown[shown.len() - KEY * (n - 1)..]).0;
    let share = plus(&record.loaded(0), &mask, 1);
    let rows = Vec::from_iter(
        [&share[..1_280]].into_iter().chain(fallen.iter().map(|&j| &w.shares[j].mod_p[..1_280])),
    );
    let points = Vec::from_iter([0].iter().chain(fallen).map(|&i| i as u8 + 1));
    if forges(&w.on, &at_zero(&points, &rows)) { "forgery" } else { "no forgery" }
}

#[test]
fn copies_and_disks_that_are_read_later_give_the_key() {
    for [t, f, n] in [[2, 1, 3], [3, 2, 5]] {
        let w = recorded([t, f, n], true);
        let record = prepared(&w, &batch(&w.on, &upto(n), &upto(t), 4, 0, 0).unwrap()).0;
        let (helpers, signers) = (Vec::from_iter(t..n), Vec::from_iter(1..t));
        let plays = [(&helpers[..], &signers[..]), (&helpers[1..], &signers), (&helpers, &signers[1..])];
        let got = plays.map(|(helpers, fallen)| late_disclosure(&w, &record, helpers, fallen));
        let shut = "the disclosure stays shut";
        println!(
            "play: {t} of {n}: all helpers copied, one helper sound, and one signer never read: {got:?}"
        );
        assert_eq!(got, ["forgery", shut, shut]);
    }
}
