//! What the calls of a holder leave on the stack, in honest runs and at refusals.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../large-engine/tests/common/stack.rs"]
mod stack;

use common::{World, keys, listed};
use frazil::coordinator::Turn;
use frazil::fixed::{self, Moved, Mover};
use frazil::key::{GROUP_BYTES, Share};
use frazil::keygen::{Host, Keygen};
use frazil::profile::{Form, Profile};
use frazil::{Announcement, Approval, Party, families};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Long};
use seed_engine::{large, wire};
use stack::{FEW, deep, dump, left};
use std::collections::HashSet;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

const SEEDS: Seeds = Seeds::Run(3);

/// A call that leaves few bytes. The moves of an approval leave its public digests.
fn watched<T>(what: &str, call: impl FnOnce() -> T) -> T {
    let (mut call, mut out) = (Some(call), None);
    let got = left(&mut || out = Some(call.take().unwrap()()));
    let most = if matches!(what, "sign" | "announce") { 4 * FEW } else { FEW };
    assert!(got <= most, "{what} leaves {got} bytes");
    out.unwrap()
}

/// A call that moves public values, such as the matrix of a group, with the stack after it.
fn dumped<T>(call: impl FnOnce() -> T) -> (T, Vec<u8>) {
    let (mut call, mut out) = (Some(call), None);
    let stack = dump(&mut || out = Some(call.take().unwrap()()));
    (out.unwrap(), stack)
}

/// The stack holds a run of zeros about as long as the wipe of the call, in KiB.
fn wiped(what: &str, stack: &[u8], depth: usize) {
    let longest = stack.split(|&x| x != 0).map(<[u8]>::len).max().unwrap();
    assert!(longest > 1024 * depth - 256, "{what} {longest}");
}

/// Runs of eight secret bytes, from strings and from vectors of residues modulo q or P, as they lie in memory.
#[derive(Default)]
struct Secrets(HashSet<[u8; 8]>);

impl Secrets {
    fn string(&mut self, b: &[u8]) {
        self.0.extend(b.array_windows().filter(|w: &&[u8; 8]| w.iter().filter(|x| **x != 0).count() > 4));
    }

    /// The vectors of a share or a move, which start with lanes and end with Gamma.
    fn vectors(&mut self, b: &[u8], lanes: usize) {
        let short = wire::take_values(&b[..3680 * lanes], 1280 * lanes, 23).unwrap();
        let long = large::take(&b[b.len() - 784..], 128).unwrap();
        self.string(b);
        self.string(&short.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
        long.iter().for_each(|x| self.string(&x.to_le_bytes()));
    }

    fn of(share: &Share, keys: &Keys) -> Secrets {
        let (mut out, stored, held) = (Secrets::default(), share.encode(), keys.encode());
        out.string(&stored[GROUP_BYTES + 1..GROUP_BYTES + 97]);
        out.vectors(&stored[GROUP_BYTES + 97..], share.group().profile.stored_lanes());
        out.string(&held[132..held.len() - 193]);
        out
    }

    fn found(&self, stack: &[u8]) -> usize {
        stack.array_windows().filter(|w| **w != [0xa5; 8] && self.0.contains(*w)).count()
    }

    fn shun(&self, what: &str, stack: &[u8], depth: usize) {
        assert_eq!(self.found(stack), 0, "{what}");
        wiped(what, stack, depth);
    }
}

/// One round of calls.
fn round<S>(what: &str, states: &mut [S], call: &dyn Fn(usize, &mut S) -> Vec<u8>) -> Vec<Vec<u8>> {
    states.iter_mut().enumerate().map(|(j, s)| watched(what, || call(j, s))).collect()
}

fn generate(p: &Profile, held: &[Keys], kems: &[Vec<u8>]) -> Vec<Share> {
    let fresh: Vec<[u8; 64]> = (0..p.n).map(|j| SEEDS.get("keygen", j, 0)).collect();
    let start = |j: usize| dumped(|| Keygen::new(p, &held[j], kems, &fresh[j]).unwrap());
    let (first, stacks): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    let (mut states, mut sent): (Vec<_>, Vec<_>) = first.into_iter().unzip();
    let mut host = Host::new(p, &held[0].terms, &held[0].name).unwrap();
    let replies = loop {
        let replies = host.round(&sent).unwrap();
        if states[0].waits_for_verdict() {
            break replies;
        }
        sent = round("Keygen::step", &mut states, &|j, s| s.step(&held[j], &replies[j]).unwrap());
    };
    let end = |(j, s): (usize, Keygen)| {
        let own = SEEDS.get("own", j, 0);
        let (share, stack) = dumped(|| s.finish(&held[j], &replies[j], &own).unwrap());
        let (mut secrets, stored) = (Secrets::of(&share, &held[j]), watched("encode", || share.encode()));
        secrets.string(&fresh[j]);
        secrets.string(&seed_engine::hash::digest("frazil/stored", &[&held[j].encode()]));
        assert!(watched("fits", || share.fits(&held[j])));
        secrets.shun("Keygen::new", &stacks[j], 8);
        secrets.shun("Keygen::finish", &stack, 128);
        secrets.shun("report", &dumped(|| share.report(&held[j]).unwrap()).1, 60);
        secrets.shun("encode", &dumped(|| share.encode()).1, 64);
        secrets.shun("decode", &dumped(|| Share::decode(&stored).unwrap()).1, 64);
        let (again, own) = (Share::decode(&stored).unwrap(), keys::again(&held[j]));
        secrets.shun("Party::new", &dumped(|| Party::new(again, own).unwrap()).1, 128);
        // The same read finds a copy that a call leaves.
        let copy = || black_box(<[u8; 32]>::try_from(&stored[GROUP_BYTES + 1..][..32]).unwrap())[0];
        assert!(secrets.found(&dumped(copy).1) > 0);
        share
    };
    states.into_iter().enumerate().map(end).collect()
}

/// A batch, lists up to a signature, and then a false showing.
fn sign(w: &mut World) {
    let (asks, order) = (w.coordinator.ask(), w.coordinator.order(9, true));
    let salts = round("salt", &mut w.parties, &|j, x| x.salt(&SEEDS.get("salt", j, 0), &asks[j]).unwrap());
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut sent = round("join", &mut w.parties, &|_, x| x.join(&request).unwrap());
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        if last {
            let end = |j: usize, x: &mut Party| x.verdict(&SEEDS.get("noise", j, 0), &replies[j]).unwrap();
            sent = round("verdict", &mut w.parties, &end);
            break;
        }
        sent = round("step", &mut w.parties, &|j, x| x.step(&replies[j]).unwrap());
    }
    let shown = w.coordinator.committed(&sent).unwrap();
    w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap());
    let (signers, group, late) = (w.signers(0), w.parties[0].group().clone(), w.p.late);
    let mut turn = w.coordinator.begin(signers, b"", b"m").unwrap();
    while let Turn::List(entries) | Turn::Step(entries) = &turn {
        let approval = || Approval::new(&group, signers, b"", b"m");
        let answer = |j: usize, x: &mut Party| {
            if late && matches!(turn, Turn::List(_)) {
                let word = Announcement::new(&group, signers, b"", b"m").unwrap();
                let out = watched("announce", || x.announce(word, &entries[j])).unwrap();
                x.approve(approval().unwrap(), &x.waiting()[0].list).unwrap();
                return out;
            }
            watched("sign", || x.sign(approval(), &entries[j])).unwrap()
        };
        let answers: Vec<_> = w.parties[..w.p.t].iter_mut().enumerate().map(|(j, x)| answer(j, x)).collect();
        turn = w.coordinator.round(&answers).unwrap();
    }
    assert!(matches!(turn, Turn::Signed(_)));
    let mut owed = w.coordinator.ask().remove(0);
    owed[12] ^= 1;
    assert!(watched("false showing", || w.parties[0].sign(None, &owed)).is_err());
}

fn run(p: Profile) {
    let (held, kems) = listed(&p, Long::Aes, SEEDS);
    let shares = generate(&p, &held, &kems);
    let secrets = Secrets::of(&shares[0], &held[0]);
    let mut w = Box::new(World::of(shares, held, SEEDS, (0, 0)).small(9));
    sign(&mut w);
    // A party keeps its secrets on the heap, so a move of the value copies none.
    let (mut place, memory) = (vec![0; size_of::<Party>()], std::fs::File::open("/proc/self/mem").unwrap());
    memory.read_exact_at(&mut place, w.parties.as_ptr() as u64).unwrap();
    assert!(secrets.found(&place) == 0 && place.windows(64).any(|x| *x == w.parties[0].group().kid));
}

/// A move of the key among nine, with a false last reply to one holder.
fn moves() {
    let (p, mut m) = (Profile::row(Form::Three, 5, 9, 3).unwrap(), Meter::new(9));
    let (on, family) = (listed(&p, Long::Aes, SEEDS), families::for_signers(&p, 31).unwrap());
    m.begin(Phase::Keygen);
    let shares = keys::generate(&mut m, &p, &on, SEEDS).unwrap();
    let second = keys::set_up_beside(&mut m, &on.0, &family, SEEDS).unwrap();
    let both = |j: usize| (&on.0[j], &second[j]);
    let secrets = |j: usize| {
        let (mut out, held) = (Secrets::of(&shares[j], &on.0[j]), second[j].encode());
        out.string(&held[132..held.len() - 193]);
        out
    };
    let start = |j: usize| {
        let (fresh, mut all) = (SEEDS.get("move", j, 0), secrets(j));
        let (out, stack) = dumped(|| Mover::new(&shares[j], both(j), &family, &fresh));
        all.string(&fresh);
        all.shun("Mover::new", &stack, 128);
        out.unwrap()
    };
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..9).map(start).unzip();
    let mut host = fixed::Host::new(shares[0].group(), &on.0[0].terms, 31, &second[0].name).unwrap();
    let mut replies = host.round(&sent).unwrap();
    while !states[0].waits_for_verdict() {
        sent = round("Mover::step", &mut states, &|j, s| s.step(&shares[j], both(j), &replies[j]).unwrap());
        replies = host.round(&sent).unwrap();
    }
    replies[1][0] ^= 1;
    let end = |(j, s): (usize, Mover)| dumped(|| s.finish(&shares[j], both(j), &replies[j]));
    let mut ends = states.into_iter().enumerate().map(end);
    let ((moved, stack), (refused, other)) = (ends.next().unwrap(), ends.next().unwrap());
    let (moved, mut all) = (moved.unwrap(), secrets(0));
    let stored = watched("Moved::encode", || moved.encode());
    all.string(&stored[132..196]);
    all.vectors(&stored[196..], p.lanes());
    all.shun("Mover::finish", &stack, 128);
    secrets(1).shun("Mover::finish", &other, 128);
    let moved = watched("Moved::decode", || Moved::decode(&shares[0], &stored)).unwrap();
    assert!(refused.is_err() && watched("Moved::fits", || moved.fits(&shares[0], &second[0])));
    let read = (Share::decode(&shares[0].encode()).unwrap(), families::covering(&p).unwrap());
    let keys =
        [(&read.1, &on.0[0]), (&family, &second[0])].map(|(x, k)| Keys::decode_on(x, &k.encode()).unwrap());
    let [first, next] = keys;
    let stack = dumped(|| Party::for_signers(read.0, first, next, moved).unwrap()).1;
    all.shun("Party::for_signers", &stack, 128);
}

#[test]
fn calls_wipe_their_stack() {
    deep(|| run(Profile::row(Form::Three, 3, 4, 1).unwrap()));
    deep(|| run(Profile::row(Form::Two, 3, 4, 1).unwrap().with_late_approval(true)));
    deep(moves);
}
