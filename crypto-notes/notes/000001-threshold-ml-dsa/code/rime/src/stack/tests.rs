//! What the dead stack holds after a step, read through /proc/self/mem.
use crate::arith::times;
use crate::describe::identity_sign;
use crate::frame::{TAG, hk};
use crate::shaped::ShapedSigner;
use crate::steer::Pick;
use crate::wipe::{DEEP, SMALL, STEP, VERIFYING, noted};
use crate::{Abort, Batch, Digest, Form, Key, KeyGen, Next, Options, Parties, Relay, Session, Signer, Suite};
use crate::{ClearCoordinator, ClearGroup, ClearRecord, ClearSigner, Judged, OpenCoordinator, OpenSigner};
use std::cell::RefCell;
use std::collections::HashSet;
use std::io::{Read, Seek, SeekFrom};

const DEPTH: usize = 3 << 19;
const PAINT: u8 = 0xa5;
/// Bytes of the return addresses that nested wipes leave.
const FEW: usize = 96;

/// The result of a step that runs on a painted stack, and the dead stack after it, with the deepest byte first.
#[inline(never)]
fn after<T>(step: impl FnOnce() -> T) -> (T, Vec<u8>) {
    let (mut dump, mut file) = (vec![0; DEPTH], std::fs::File::open("/proc/self/mem").unwrap());
    let here = std::ptr::from_ref(&file) as u64;
    file.seek(SeekFrom::Start(here - DEPTH as u64)).unwrap();
    run(|| std::hint::black_box(&mut [PAINT; DEPTH + 65536]).len());
    let out = run(step);
    file.read_exact(&mut dump).unwrap();
    assert!(dump[..4096] == [PAINT; 4096], "the step reaches below the dump");
    (out, dump)
}
#[inline(never)]
fn run<T>(step: impl FnOnce() -> T) -> T {
    step()
}

/// The same, with the values that draws, secret hashes and products gave inside the step.
fn noting<T>(step: impl FnOnce() -> T) -> (T, Vec<u8>, Vec<Vec<u8>>) {
    noted::ALL.set(Some(Vec::new()));
    let (out, dump) = after(step);
    (out, dump, noted::ALL.take().unwrap())
}

/// The recovery data of the first run of key generation that ends with a key.
fn data(seeds: &[Key], d: &[u8]) -> Vec<u8> {
    let run = |k: u8| {
        let mut relay = Relay::new(d).unwrap();
        let fresh = |s: &Key| s.map(|b| b ^ k);
        let (mut runs, mut sent): (Vec<_>, Vec<_>) =
            seeds.iter().map(|s| KeyGen::start(s, d, &fresh(s)).unwrap()).unzip();
        while !runs.is_empty() {
            let replies = relay.round(&sent).unwrap();
            sent.clear();
            for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
                match run.reply(&reply).ok()? {
                    Next::Round(run, message) => (runs.push(*run), sent.push(message)).0,
                    Next::Certified(message) => sent.push(message),
                }
            }
        }
        Some(relay.finish(&sent).unwrap())
    };
    (0..16).find_map(run).unwrap()
}
fn signers(suite: Suite) -> Vec<Signer> {
    let seeds = [[1; 32], [2; 32], [3; 32]];
    let d = crate::describe(suite, false, 2, b"", &seeds.map(|s| crate::identity_key(&s).unwrap()));
    let data = data(&seeds, &d);
    seeds[..2].iter().map(|s| Signer::recover(s, &d, &data).unwrap()).collect()
}

/// Windows of eight coefficients of c times the share, for each pick, and the keys of F, each whole.
fn secrets(x: &Signer, picks: &[Option<Pick>]) -> HashSet<Vec<u8>> {
    let share = x.share.scaled(&x.g.row, 3);
    let products = picks.iter().flatten().map(|p| times(&x.g.row.level, &p.c, &share.0));
    let polys: Vec<_> = products.flat_map(|w| [w.0.one.clone(), w.0.two.clone()].concat()).collect();
    let bytes = |w: &[i32]| w.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<u8>>();
    let mut all: HashSet<_> = polys.iter().flat_map(|p| p.chunks(8).map(bytes)).collect();
    let keys = x.share.pairs.iter().map(|p| &p.1).chain([&x.share.key]);
    all.extend(keys.map(|k| k.0.to_vec()));
    all
}
/// Whether the dump holds a secret, and whether it holds more than a few return addresses below its nearest bytes.
fn left(dump: &[u8], secrets: &HashSet<Vec<u8>>, near: usize, few: usize) -> (bool, bool) {
    let found = dump.windows(32).any(|w| w != [0; 32] && w != [PAINT; 32] && secrets.contains(w));
    (found, dump[..DEPTH - near].iter().filter(|&&b| b != 0 && b != PAINT).count() > few)
}
/// Whether the dump holds zeros from its nearest bytes down to the depth, but for a few return addresses.
fn wiped(dump: &[u8], near: usize, depth: usize) -> bool {
    dump[DEPTH - depth.max(near)..DEPTH - near].iter().filter(|&&b| b != 0).count() <= FEW
}

fn session(suite: Suite) {
    let p = signers(suite);
    let (g, x) = (&p[0].g, &p[0]);
    let ((o1, h1), (o2, h2)) = (x.offer(&[1; 48]), p[1].offer(&[2; 48]));
    let (mut s, q) = Session::begin(g, 3, &[h1, h2], &[[1; 32], [2; 32]]).unwrap();
    let (a, first) = after(|| x.commit(o1, &q[0], &[3; 48]).unwrap());
    let b = p[1].commit(o2, &q[1], &[4; 48]).unwrap();
    s.committed(g, &[a.2, b.2]).unwrap();
    let q = s.reveal(b"", b"m").unwrap();
    let a = x.reveal(x.read_reveal(a.0, &q[0]).unwrap(), x.group().gid(), 3, b"", b"m").unwrap();
    let b = p[1].reveal(p[1].read_reveal(b.0, &q[1]).unwrap(), p[1].group().gid(), 3, b"", b"m").unwrap();
    let q = s.revealed(g, &[a.1, b.1]).unwrap();
    let picks = x.steer(&a.0, &q[0]).unwrap().0;
    let mut dumps = vec![first];
    if suite == Suite::Masked65 {
        dumps.push(after(|| x.sign(a.0, &q[0]).unwrap()).1);
    } else {
        let (flagged, dump) = after(|| x.flag(a.0, &q[0]).unwrap());
        let want = [&q[0][..64], &[15][..]].concat();
        dumps.extend([dump, after(|| x.respond_to(flagged.0, &want).unwrap()).1]);
    }
    let all = secrets(x, &picks);
    for dump in dumps {
        assert_eq!(left(&dump, &all, 16384, 32), (false, false), "{suite:?}");
    }
    // The control: a product that is left on the stack, near and deep, is found.
    let w = times(&g.row.level, &picks.iter().flatten().next().unwrap().c, &x.share.scaled(&g.row, 3).0);
    let plant = || std::hint::black_box(&[w.0.one[0]; 128]).len();
    assert_eq!(left(&after(plant).1, &all, 16384, 32), (true, true));
}

#[test]
fn a_step_leaves_no_product_of_the_share_and_no_key_on_the_dead_stack() {
    let run = || [Suite::Masked65, Suite::Flags65].into_iter().for_each(session);
    std::thread::Builder::new().stack_size(4 * DEPTH).spawn(run).unwrap().join().unwrap();
}

type Ran = (Vec<Vec<u8>>, HashSet<Vec<u8>>, Result<(), Abort>);
/// A run of 2 of 3 on the fresh bytes k: the dead stack after start_at and after each reply of the party at the place
/// own, the secrets of its run, and the end of its last reply. The reply number spoil to this party is changed.
fn run_of(suite: Suite, k: u8, own: usize, spoil: usize) -> Ran {
    let seeds: [[u8; 32]; 3] =
        core::array::from_fn(|i| core::array::from_fn(|k| (71 * i + 13 * k + 5) as u8));
    let d = crate::describe(suite, false, 2, b"", &seeds.map(|s| crate::identity_key(&s).unwrap()));
    let (mut relay, mut dumps, mut all) = (Relay::new(&d).unwrap(), vec![], HashSet::from([vec![k; 32]]));
    let fresh = [k; 32];
    let mut watch = |i: usize, step: &mut dyn FnMut() -> Result<Next, Abort>| {
        if i != own {
            return step();
        }
        let (next, dump, formed) = noting(step);
        dumps.push(dump);
        all.extend(formed);
        if let Ok(Next::Round(run, _)) = &next {
            all.extend(run.secrets());
        }
        next
    };
    let start = |i: usize| KeyGen::start_at(i as u16 + 1, &seeds[i], &d, &fresh);
    let boxed = |(run, message)| Next::Round(Box::new(run), message);
    let mut next: Vec<_> = (0..3).map(|i| watch(i, &mut || start(i).map(boxed))).collect();
    for reply in 1..=spoil.min(4) {
        let round = |x| match x {
            Ok(Next::Round(run, message)) => (Some(*run), message),
            _ => unreachable!(),
        };
        let (mut runs, sent): (Vec<_>, Vec<_>) = next.into_iter().map(round).unzip();
        let mut replies = relay.round(&sent).unwrap();
        // The third reply ends with a deal, and the others begin with the entry of party 1.
        let at = if reply == 3 { replies[own].len() - 1 } else { 40 };
        replies[own][at] ^= u8::from(reply == spoil);
        next = (0..3).map(|i| watch(i, &mut || runs[i].take().unwrap().reply(&replies[i]))).collect();
    }
    (dumps, all, next.remove(own).map(drop))
}

#[test]
fn key_generation_leaves_no_seed_key_or_piece_on_the_dead_stack() {
    let clean = |suite, (dumps, all, _): &Ran| {
        for (step, dump) in dumps.iter().enumerate() {
            // start_at wipes at two depths, so it leaves more return addresses.
            let few = if step == 0 { 64 } else { 32 };
            assert_eq!(left(dump, all, 16384, few), (false, false), "{suite:?}, step {step}");
        }
        // The control: a secret that is left on the stack, near and deep, is found.
        let secret: [u8; 32] = all.iter().max().unwrap()[..].try_into().unwrap();
        let plant = || std::hint::black_box(&[secret; 1024]).len();
        assert_eq!(left(&after(plant).1, all, 16384, 64), (true, true));
    };
    let run = move || {
        use Suite::*;
        for suite in [Masked65, Masked87, Gaussian87, Open65, Seeded65, Seeded87, Stamped87, Clear87] {
            clean(suite, &run_of(suite, 77, 1, 5));
            for spoil in 2..5 {
                let ended = run_of(suite, 77, 1, spoil);
                assert_eq!(ended.2, Err(Abort::Nobody));
                clean(suite, &ended);
            }
        }
        // The last reply ends before its signature, whose own wipe reaches deep, if the share fails the key check.
        for (suite, k) in [(Masked65, 5), (Masked87, 21), (Seeded65, 25)] {
            let ended = run_of(suite, k, 2, 5);
            assert_eq!(ended.2, Err(Abort::KeyCheck));
            clean(suite, &ended);
        }
    };
    std::thread::Builder::new().stack_size(4 * DEPTH).spawn(run).unwrap().join().unwrap();
}

/// Bytes that differ from place to place, so that a search does not take a run of one byte for them.
fn bytes<const N: usize>(k: usize) -> [u8; N] {
    core::array::from_fn(|i| (k + 29 * i + i * i * (2 * k + 1)) as u8)
}
const PLAIN: Options = Options { bound: false, wanted: false, attempts: 0 };
const BOUND: Options = Options { bound: true, ..PLAIN };
const WANTED: Options = Options { wanted: true, ..BOUND };

/// A key whose first t parties sign, and the secrets of party 2, whose steps are read back.
struct Watch {
    suite: Suite,
    seeds: Vec<Key>,
    d: Vec<u8>,
    data: Vec<u8>,
    set: Parties,
    /// The fresh bytes of each party for two handles, and for a hedge or a signature.
    fresh: Vec<([u8; 48], [u8; 48], Key)>,
    all: RefCell<HashSet<Vec<u8>>>,
}
impl Watch {
    /// The first secrets are the seed, the fresh bytes, the keys and seeds of the share, and windows of its pieces and
    /// of their sum. Windows of mostly zeros are left out, since public values hold them too. Each step that is read
    /// back adds the values that it formed.
    fn new(suite: Suite, options: Options, t: u8, n: usize) -> Self {
        let (seeds, set): (Vec<Key>, Parties) = ((0..n).map(bytes).collect(), (1 << t) - 1);
        let keys: Vec<_> = seeds.iter().map(|s| crate::identity_key(s).unwrap()).collect();
        let d = crate::describe_with(suite, options, t, b"", &keys);
        let data = data(&seeds, &d);
        let fresh: Vec<_> = (0..n).map(|i| (bytes(40 + i), bytes(60 + i), bytes(80 + i))).collect();
        let x = Signer::recover(&seeds[1], &d, &data).unwrap();
        let (mut all, sum) = (secrets(&x, &[]), x.share.scaled(&x.g.row, set));
        let polys = x.share.pieces.iter().chain([&sum]).flat_map(|w| w.0.one.iter().chain(&w.0.two));
        let dense = polys.flat_map(|p| p.chunks(8)).filter(|w| w.iter().filter(|&&v| v != 0).count() > 5);
        all.extend(dense.map(|w| w.iter().flat_map(|v| v.to_le_bytes()).collect()));
        all.extend(x.share.seeds.0.chunks(32).map(<[u8]>::to_vec));
        let own: [&[u8]; 5] = [&seeds[1], &x.share.session.0[..], &fresh[1].0, &fresh[1].1, &fresh[1].2];
        all.extend(own.map(|s| s[..32].to_vec()));
        // The control: a secret that is left on the stack, near and deep, is found, and so is a missing wipe.
        let dump = after(|| std::hint::black_box(&[seeds[1]; 1024]).len()).1;
        assert_eq!((left(&dump, &all, 8192, FEW), wiped(&dump, 8192, SMALL)), ((true, true), false));
        Self { suite, seeds, d, data, set, fresh, all: all.into() }
    }
    /// Below the nearest frames, the stack holds zeros down to the depth of the wipe, and few other bytes in all.
    fn read<T>(&self, name: &str, depth: usize, few: usize, step: impl FnOnce() -> T) -> T {
        let (out, dump, formed) = noting(step);
        self.all.borrow_mut().extend(formed);
        let seen = (left(&dump, &self.all.borrow(), 8192, few), wiped(&dump, 8192, depth));
        assert_eq!(seen, ((false, false), true), "{:?} {name}", self.suite);
        out
    }
    fn step<T>(&self, name: &str, depth: usize, step: impl FnOnce() -> T) -> T {
        self.read(name, depth, FEW, step)
    }
    /// One step of each signer on its state.
    fn round<S, T>(&self, name: &str, depth: usize, states: Vec<S>, step: impl Fn(usize, S) -> T) -> Vec<T> {
        let one = |(i, s)| if i == 1 { self.step(name, depth, || step(i, s)) } else { step(i, s) };
        states.into_iter().enumerate().map(one).collect()
    }
    /// A call that checks recovery data, for two parties. The check reaches below the wipe and a signer passes by value,
    /// so public values stay, and the two stacks differ in no more than a party's number, a mac and addresses.
    fn twice<T>(&self, name: &str, step: impl Fn(usize) -> T) -> Vec<T> {
        let one = |i| {
            let (out, dump, formed) = noting(|| step(i));
            self.all.borrow_mut().extend(formed.into_iter().filter(|_| i == 1));
            (out, dump)
        };
        let (outs, dumps): (Vec<_>, Vec<_>) = (0..2).map(one).unzip();
        let differ = dumps[0].iter().zip(&dumps[1]).filter(|x| x.0 != x.1).count();
        let found = left(&dumps[1], &self.all.borrow(), 0, 0).0;
        let seen = (found, wiped(&dumps[1], 192 << 10, DEEP), differ > 512);
        assert_eq!(seen, (false, true, false), "{:?} {name}", self.suite);
        outs
    }
    /// Recovery of each signer.
    fn recover<T>(&self, step: impl Fn(&Key, &[u8], &[u8]) -> Result<T, Abort>) -> Vec<T> {
        let one = |i: usize| step(&self.seeds[i], &self.d, &self.data).unwrap();
        let mut all = self.twice("recover", one);
        all.extend((2..self.set.count_ones() as usize).map(one));
        all
    }
}
fn parted<S, O>(moves: Vec<(S, O, Vec<u8>)>) -> (Vec<S>, Vec<Vec<u8>>) {
    moves.into_iter().map(|x| (x.0, x.2)).unzip()
}
fn halved<S>(moves: Vec<(S, Vec<u8>)>) -> (Vec<S>, Vec<Vec<u8>>) {
    moves.into_iter().unzip()
}

/// The request with its last byte changed, if the step is to refuse.
fn spoilt(mut request: Vec<u8>, refuse: bool) -> Vec<u8> {
    *request.last_mut().unwrap() ^= u8::from(refuse);
    request
}

/// A session of the masked form or with accept bits first, also in the order for two signers. If refuse is set, a false
/// seed, tag or gate ends it at Sign.
fn masked(suite: Suite, options: Options, t: u8, n: usize, pair: bool, refuse: bool) {
    let w = Watch::new(suite, options, t, n);
    let x = w.recover(Signer::recover);
    let (g, f, set) = (x[0].group(), &w.fresh, w.set);
    w.step("identity_key", STEP, || crate::identity_key(&w.seeds[1]).unwrap());
    w.step("acknowledge", STEP, || x[1].acknowledge(&f[1].2).unwrap());
    let (offers, handles) = halved(w.round("offer", SMALL, x.iter().collect(), |i, p| p.offer(&f[i].0)));
    let (mut s, q) = Session::begin(g, set, &handles, &vec![[1; 32]; x.len()]).unwrap();
    let q = w.round("hedged", SMALL, offers.iter().collect(), |i, o| x[i].hedged(o, &q[i], &f[i].2).unwrap());
    let (mut states, values) =
        parted(w.round("commit", STEP, offers, |i, o| x[i].commit(o, &q[i], &f[i].1).unwrap()));
    s.committed(g, &values).unwrap();
    let q = s.reveal(b"", b"m").unwrap();
    let reveal =
        |i: usize, c| x[i].reveal(x[i].read_reveal(c, &q[i]).unwrap(), g.gid(), set, b"", b"m").unwrap();
    if pair {
        let (peer, early) = (states.remove(1), reveal(0, states.remove(0)).1);
        let q = spoilt(s.pair_request(g, 1, &q[1], &early).unwrap(), refuse);
        let (q, early) = x[1].read_pair(peer, &q).unwrap();
        let refused = if g.row.form() == Form::Masked {
            w.step("reveal_and_sign", STEP, || x[1].reveal_and_sign(q, g.gid(), set, b"", b"m", &early))
                .is_err()
        } else {
            w.step("reveal_and_flag", STEP, || x[1].reveal_and_flag(q, g.gid(), set, b"", b"m", &early))
                .is_err()
        };
        return assert_eq!(refused, refuse);
    }
    let (mut states, values) = halved(w.round("reveal", STEP, states, reveal));
    let r = states.remove(1);
    if options.wanted {
        let q = s.revealed_first(g, &values, 2).unwrap();
        w.step("sign_wanted", STEP, || x[1].sign_wanted(r, &q).unwrap());
        return;
    }
    let q = spoilt(s.revealed(g, &values).unwrap().remove(1), refuse);
    if g.row.form() == Form::Masked {
        return assert_eq!(w.step("sign", STEP, || x[1].sign(r, &q)).is_err(), refuse);
    }
    if refuse {
        return assert!(w.step("flag", STEP, || x[1].flag(r, &q)).is_err());
    }
    let (flagged, mut want) = (w.step("flag", STEP, || x[1].flag(r, &q).unwrap()).0, vec![0; g.row.attempts]);
    want[flagged.bits.iter().position(|&b| b == 1).unwrap()] = 1;
    let want = [&q[..64], &crate::pack::put_codes(&want, 1)].concat();
    w.step("respond_to", STEP, || x[1].respond_to(flagged, &want).unwrap());
}

/// A session with shaped nonces, also in the order for two signers, as above.
fn shaped(suite: Suite, options: Options, t: u8, pair: bool, refuse: bool) {
    let w = Watch::new(suite, options, t, t.into());
    let x = w.recover(ShapedSigner::recover);
    let (g, f, set) = (x[0].signer().group(), &w.fresh, w.set);
    let (offers, handles) = halved(w.round("offer", SMALL, x.iter().collect(), |i, p| p.offer(&f[i].0)));
    let (mut s, q) = Session::begin(g, set, &handles, &vec![[1; 32]; x.len()]).unwrap();
    let (mut states, values) =
        parted(w.round("commit", STEP, offers, |i, o| x[i].commit(o, &q[i], &f[i].1).unwrap()));
    s.committed(g, &values).unwrap();
    let q = s.reveal(b"", b"m").unwrap();
    let reveal =
        |i: usize, c| x[i].reveal(x[i].read_reveal(c, &q[i]).unwrap(), g.gid(), set, b"", b"m").unwrap();
    if pair {
        let (peer, early) = (states.remove(1), reveal(0, states.remove(0)).1);
        let q = spoilt(s.pair_request(g, 1, &q[1], &early).unwrap(), refuse);
        let (q, early) = x[1].read_pair(peer, &q).unwrap();
        let refused = if g.row.form() == Form::Masked {
            w.step("reveal_and_sign", STEP, || x[1].reveal_and_sign(q, g.gid(), set, b"", b"m", &early))
                .is_err()
        } else {
            w.step("reveal_and_flag", STEP, || x[1].reveal_and_flag(q, g.gid(), set, b"", b"m", &early))
                .is_err()
        };
        return assert_eq!(refused, refuse);
    }
    let (mut states, values) = halved(w.round("reveal", STEP, states, reveal));
    let r = states.remove(1);
    if options.wanted {
        let q = s.revealed_first(g, &values, 2).unwrap();
        w.step("sign_wanted", STEP, || x[1].sign_wanted(r, &q).unwrap());
        return;
    }
    let q = spoilt(s.revealed(g, &values).unwrap().remove(1), refuse);
    let refused = if g.row.form() == Form::Masked {
        w.step("sign", STEP, || x[1].sign(r, &q)).is_err()
    } else {
        w.step("flag", STEP, || x[1].flag(r, &q)).is_err()
    };
    assert_eq!(refused, refuse);
}

/// A session with one round after the message.
fn once(suite: Suite, t: u8, n: usize) {
    let w = Watch::new(suite, PLAIN, t, n);
    let x = w.recover(Signer::recover);
    let (g, f, set) = (x[0].group(), &w.fresh, w.set);
    let (offers, handles) = halved(w.round("offer", SMALL, x.iter().collect(), |i, p| p.offer(&f[i].0)));
    let (batch, q) = Batch::begin(g, set, &handles, &vec![[1; 32]; x.len()]).unwrap();
    let commit = |i: usize, o| x[i].commit_once(o, &q[i], &f[i].1).unwrap();
    let (mut states, values) = parted(w.round("commit_once", STEP, offers, commit));
    let listed = batch.committed(g, &values).unwrap().0;
    let asked = if suite == Suite::Plain87 {
        let (d, q) = (states.remove(1), listed.sign_plain(g, &[4; 32], b"", b"m").unwrap().1);
        w.step("ask_plain", 0, || x[1].ask_plain(d, &q[1]).unwrap())
    } else {
        let q = listed.bind();
        let (mut states, values) =
            halved(w.round("bind", SMALL, states, |i, d| x[i].bind(d, &q[i]).unwrap()));
        let q = listed.bound(g, &values).unwrap().sign(g, b"", b"m").ok().unwrap().1;
        let b = states.remove(1);
        w.step("ask", 0, || x[1].ask(b, &q[1]).unwrap())
    };
    let value = w.step("sign_once", STEP, || x[1].sign_once(asked, g.gid(), set, b"", b"m").unwrap());
    assert!(value.len() > g.row.response_len());
}

/// A session of the open form, also in the order for two signers. If refuse is set, a false signature ends it at Sign.
fn open(pair: bool, refuse: bool) {
    let w = Watch::new(Suite::Open65, PLAIN, 2, 2);
    let x = w.recover(OpenSigner::recover);
    let (g, f) = (x[0].group(), &w.fresh);
    let mut s = OpenCoordinator::new(g, &[1, 2]).unwrap();
    let q = s.offer(g, &[[1; 32], [2; 32]]).unwrap();
    let (offers, values) = halved(w.round("offer", STEP, q, |i, q| x[i].offer(&q, &f[i].0).unwrap()));
    let q = s.begin(g, &values, &[[1; 32], [2; 32]]).unwrap();
    let (mut states, values) =
        parted(w.round("commit", STEP, offers, |i, o| x[i].commit(o, &q[i], &f[i].1).unwrap()));
    s.committed(g, &values).unwrap();
    let q = s.reveal(g, b"", b"m", &[5; 32]).unwrap();
    let reveal =
        |i: usize, c| x[i].reveal(x[i].read_reveal(c, &q[i]).unwrap(), g.gid(), 3, b"", b"m").unwrap();
    if pair {
        let (peer, early) = (states.remove(1), reveal(0, states.remove(0)).1);
        let q = x[1].read_pair(peer, &spoilt(s.request_pair(g, 1, &early).unwrap(), refuse)).unwrap();
        let end = w.step("reveal_and_sign", VERIFYING, || x[1].reveal_and_sign(q, g.gid(), 3, b"", b"m"));
        return assert_eq!(end.is_err(), refuse);
    }
    let (mut states, values) = halved(w.round("reveal", STEP, states, reveal));
    let (r, q) = (states.remove(1), spoilt(s.revealed(g, &values).unwrap().remove(1), refuse));
    assert_eq!(w.step("sign", VERIFYING, || x[1].sign(r, &q)).is_err(), refuse);
}

/// A session of the clear form, also in the order for two signers, then Attest on its record and Accuse. If refuse is
/// set, a false tag draws a complaint, or a false signature ends Accuse.
fn clear(suite: Suite, mode: u8, pair: bool, refuse: bool) {
    let w = Watch::new(suite, PLAIN, 2, 2);
    let (x, c) = (w.recover(ClearSigner::recover), &ClearGroup::new(&w.d, &w.data).unwrap());
    let (g, f) = (x[0].group(), &w.fresh);
    w.step("acknowledge", STEP, || x[1].acknowledge(&f[1].2).unwrap());
    let mut s = ClearCoordinator::new(c, &[1, 2]).unwrap();
    let q = s.offer(c, mode, &[[1; 32], [2; 32]]).unwrap();
    let (offers, values) = halved(w.round("offer", STEP, q, |i, q| x[i].offer(&q, &f[i].0).unwrap()));
    let (hd, q) = (&values[1][64..], s.begin(c, &values, &[[1; 32], [2; 32]], mode).unwrap());
    let (mut states, values) =
        parted(w.round("commit", STEP, offers, |i, o| x[i].commit(o, &q[i], &f[i].1).unwrap()));
    s.committed(c, &values).unwrap();
    let q = s.reveal(c, b"", b"m", &[5; 32]).unwrap();
    let reveal =
        |i: usize, c| x[i].reveal(x[i].read_reveal(c, &q[i]).unwrap(), g.gid(), 3, b"", b"m").unwrap();
    if pair {
        let (peer, early) = (states.remove(1), reveal(0, states.remove(0)).1);
        let q = x[1].read_pair(peer, &spoilt(s.request_pair(c, 1, &early).unwrap(), refuse)).unwrap();
        let value = w.step("reveal_and_sign", STEP, || {
            x[1].reveal_and_sign(q, g.gid(), 3, b"", b"m").unwrap().1.unwrap()
        });
        return assert_eq!(value.ends_with(&[1, 1, 0]), refuse);
    }
    let (states, values) = halved(w.round("reveal", STEP, states, reveal));
    let Ok(Judged::Passed(q)) = s.revealed(c, &values) else { panic!("Reveal passes") };
    let kept = |(record, value): (ClearRecord, Result<Vec<u8>, Abort>)| (record, value.unwrap());
    let (mut records, values) = halved(w.round("sign", STEP, states, |i, r| kept(x[i].sign(r, &q[i]))));
    if mode == 1 {
        s.signed(c, &values).unwrap();
        let q = s.want().unwrap();
        records = halved(w.round("respond", STEP, records, |i, r| kept(x[i].respond(r, &q[i])))).0;
    }
    let (record, ask) = (records.remove(1), [hd, &[1, 0, 4]].concat());
    let cell = [&[TAG, 1, 0, 0, 0], &record.ssid[..]].concat();
    let attested = w.step("attest", VERIFYING, || x[1].attest(record, &ask, &f[1].2).unwrap()).0;
    // Party 1 signs a false claim, so the reply of Accuse is the pair key.
    let said: Digest = hk(b"attest").part(g.gid()).word(1).word(2).part(&cell).part(&[7; 64]).public();
    let lie = [hd, &[7; 64], &identity_sign(&w.seeds[0], b"attest", &said, &[8; 32]).unwrap()].concat();
    let lie = spoilt(lie, refuse);
    assert_eq!(w.step("accuse", VERIFYING, || x[1].accuse(attested, &lie)).is_err(), refuse);
}

/// The repairs of the parties 1 and 2 on new seeds, each with the help of the two others.
fn repair(suite: Suite) {
    let w = Watch::new(suite, PLAIN, 2, 3);
    let x: Vec<_> = w.seeds.iter().map(|s| Signer::recover(s, &w.d, &w.data).unwrap()).collect();
    let acks: Vec<_> = x.iter().map(|p| p.acknowledge(&[1; 32]).unwrap()).collect();
    let (d, data, confirmed) = (&w.d, &w.data, crate::confirm(&w.d, &w.data, &acks).unwrap());
    let (gid, seed, p) = (x[0].group().gid(), |k: usize| &w.fresh[k].2, [1, 2]);
    let keys = w.twice("repair_key", |k| crate::repair_key(seed(k), d, &confirmed, p[k]).unwrap().1);
    w.step("repair_parcel", STEP, || x[1].repair_parcel(gid, 1, &keys[0]).unwrap());
    crate::repair::tests::FAULTS.set(1);
    w.step("repair_parcel", STEP, || x[1].repair_parcel(gid, 1, &keys[0]).unwrap_err());
    let parcels = [0, 1].map(|k| [1 - k, 2].map(|j| x[j].repair_parcel(gid, p[k], &keys[k]).unwrap()));
    let take = |k: usize| Signer::take_parcels(seed(k), d, data, gid, p[k], &parcels[k]).unwrap();
    w.twice("take_parcels", |k| {
        Signer::take_parcels(seed(k), d, data, gid, p[k], &parcels[k][..1]).unwrap_err()
    });
    let boxes = w.twice("take_parcels", take);
    w.twice("recover_repaired", |k| Signer::recover_repaired(seed(k), d, data, p[k], &boxes[k]).unwrap());
}

/// The control: a step that copies a draw, a secret hash or a product to the stack is seen.
#[test]
fn a_value_that_a_step_forms_is_sought() {
    deep(|| {
        let x = signers(Suite::Masked65).remove(0);
        let (level, key, label) = (&x.g.row.level, &x.share.key.0, [7; 64]);
        let (share, mut c) = (x.share.scaled(&x.g.row, 3), [0; 256]);
        (c[0], c[9]) = (1, -1);
        let steps: [&dyn Fn() -> [u8; 32]; 6] = [
            &|| crate::hash::f(key, TAG, 0, 4, &label).0[3][48..80].try_into().unwrap(),
            &|| hk(b"x").part(&key[..]).stream(48).0[16..].try_into().unwrap(),
            &|| *crate::ext::decaps(&label, &[0; 1568]).0,
            &|| *hk(b"x").part(&key[..]).secret::<32>().0,
            &|| window(&crate::sample::gaussian(level, &x.g.nonce[0], key, TAG, &label).0.0.two[1]),
            &|| window(&times(level, &c, &share.0).0.two[1]),
        ];
        for step in steps {
            let (_, dump, formed) = noting(|| std::hint::black_box(&[step(); 64]).len());
            assert!(left(&dump, &formed.into_iter().collect(), 0, 0).0);
        }
    });
}
/// The first window of eight coefficients with no zero.
fn window(p: &[i32; 256]) -> [u8; 32] {
    let w = p.chunks(8).find(|w| !w.contains(&0)).unwrap();
    core::array::from_fn(|i| w[i / 4].to_le_bytes()[i % 4])
}

fn deep(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(4 * DEPTH).spawn(run).unwrap().join().unwrap();
}

#[test]
fn the_masked_forms_leave_no_secret_on_the_dead_stack() {
    deep(|| {
        use Suite::*;
        for refuse in [false, true] {
            for suite in [Masked65, Flags87] {
                masked(suite, BOUND, 2, 3, false, refuse);
                masked(suite, BOUND, 2, 2, true, refuse);
            }
            masked(Gaussian87, PLAIN, 2, 3, false, refuse);
            for (suite, pair) in
                [(Shaped87, false), (Shaped87, true), (ShapedFlags87, false), (ShapedFlags87, true)]
            {
                shaped(suite, BOUND, 2, pair, refuse);
            }
        }
        masked(Masked87, WANTED, 3, 3, false, false);
        masked(Estimates65, PLAIN, 3, 5, false, false);
        shaped(Shaped65, WANTED, 3, false, false);
    });
}

#[test]
fn the_other_forms_and_repair_leave_no_secret_on_the_dead_stack() {
    deep(|| {
        use Suite::*;
        once(Stamped87, 2, 2);
        once(Plain87, 3, 5);
        for (pair, refuse) in [(false, false), (false, true), (true, false), (true, true)] {
            open(pair, refuse);
            clear(Clear65, 0, pair, refuse);
            clear(Clear87, 1, pair, refuse);
        }
        repair(Seeded65);
        repair(Seeded87);
    });
}
