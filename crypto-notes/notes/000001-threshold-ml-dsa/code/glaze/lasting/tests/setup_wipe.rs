//! No block of the heap that a party of a set-up frees holds a listed secret. The list has the first values of shares,
//! tags, keys, seeds, masks, pads, digits, keyed sponges and messages on links, and of some choices and strings.
#![allow(unsafe_code)]
use glaze::draw::Draw;
use glaze_lasting::draws::Draws;
use glaze_lasting::lanes::Prefix;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::{Form, LIFT, TIE};
use glaze_lasting::setup::shape::Shape;
use glaze_lasting::setup::{Coordinator, DESIGN, Party, Request, Spot, Step, links, view};
use glaze_lasting::zq::Zq;
use moulin_core::field::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::hash::prf;
use moulin_mpc::labels::{COINS, DRAW};
use moulin_mpc::task::Task;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashSet};
use std::sync::{Arc, Mutex};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    /// Place and size of the blocks that watched work took and that still stand, and a bar against calls from inside.
    static LIVE: RefCell<BTreeMap<usize, usize>> = const { RefCell::new(BTreeMap::new()) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

fn listed(change: impl FnOnce(&mut BTreeMap<usize, usize>) -> Option<usize>) {
    if BUSY.try_with(|busy| busy.replace(true)) == Ok(false) {
        let _ = LIVE.try_with(|live| change(&mut live.borrow_mut()));
        BUSY.set(false);
    }
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if ON.try_with(Cell::get) == Ok(true) {
            listed(|live| live.insert(block as usize, layout.size()));
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        listed(|live| live.remove(&(block as usize)));
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work of a signer with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The count of freed blocks that hold the first 24 bytes of a secret at a whole word, or all of one with 7 or 56.
fn left(secrets: &[Vec<u8>]) -> usize {
    let head = |s: &Vec<u8>| if [7, 56].contains(&s.len()) { s.len() } else { 24 };
    let heads: HashSet<&[u8]> = secrets.iter().map(|s| &s[..head(s)]).collect();
    let holds = |block: &Vec<u8>, size| block.windows(size).step_by(8).any(|w| heads.contains(w));
    FREED.take().iter().filter(|block| [7, 24, 56].iter().any(|&size| holds(block, size))).count()
}

/// Whether a block that still stands holds these bytes.
fn stands(bytes: &[u8]) -> bool {
    let block = |at: usize, size| unsafe { std::slice::from_raw_parts(at as *const u8, size) };
    let holds = |x: &[u8]| x.windows(bytes.len()).any(|w| w == bytes);
    LIVE.with_borrow(|live| live.iter().any(|(&at, &size)| holds(block(at, size))))
}

/// The first bytes of values as they lie in memory.
fn raw<T>(x: &[T], bytes: usize) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), bytes) }.to_vec()
}

fn pair(i: usize, j: usize) -> [u8; 32] {
    Draw::new("glaze-lasting/test", &[&[i.min(j) as u8, i.max(j) as u8]]).key()
}

/// What party 0 draws from its start: its parts, keys of draws and coins, masks, roots, bits and seeds. Then its keys.
fn drawn(shape: &Shape, task: &[u8], sid: &[u8; 64], refused: usize) -> Vec<Vec<u8>> {
    let (mut parts, mut key) = ([0; 192], vec![0; 64]);
    Draw::new("glaze-lasting/setup-start", &[&pair(0, 0), &[0], task, &[0; 8], &[1; 64]]).fill(&mut parts);
    let later = parts[128..].try_into().expect("64 bytes");
    Draw::new("glaze-lasting/draw-key", &[&parts[128..], sid]).fill(&mut key);
    let (draws, mut out) = (Draws::new(later, sid), Vec::from_iter(parts.chunks(64).map(<[u8]>::to_vec)));
    let w = draws.chain("w", 0, LIFT, shape.dealt_by(0).len());
    out.extend([key, raw(&w, 24), raw(&[-Zq::from_big(w[w.len() - 1])], 24)]);
    out.extend([raw(&draws.chain("g", 0, TIE, 12), 24), raw(&draws.uniform_q("M", 0, 22), 24)]);
    out.push(raw(&draws.uniform_q("M0", 0, 12), 24));
    let coins = |name: &str| prf(&parts[..64], COINS, &[&parts[64..128], sid, name.as_bytes()]).bytes::<64>();
    out.extend(["early", "dither", "check"].map(|name| coins(name).to_vec()));
    // The parts of the last two tosses open after rounds 18 and 20.
    let part =
        |name: &str, toss| prf(&coins("early"), DRAW, &[name.as_bytes(), &[toss, 0]]).bytes::<64>().to_vec();
    out.extend(
        [4, 5]
            .into_iter()
            .filter(|&x| refused <= 2 * x as usize + 10)
            .flat_map(|x| [part("piece", x), part("toss-rnd", x)]),
    );
    for (j, name) in
        (1..shape.parties).flat_map(|j| [(j, "root"), (j, "run-root"), (j, "base-bit"), (j, "run-seed")])
    {
        let mut bytes = vec![0; 27];
        draws.bytes(name, j, &mut bytes);
        if name == "base-bit" {
            // The choices, one in each byte, and the digits of the trees that they puncture.
            out.push(Vec::from_iter((0..56).map(|t| bytes[t / 8] >> (t % 8) & 1)));
            out.push(Vec::from_iter(bytes.iter().flat_map(|x| [!x.reverse_bits(), 0])));
        }
        out.push(bytes);
    }
    for key in (0..shape.parties).map(|j| pair(0, j)) {
        let formed = ["glaze-lasting/pair", "glaze-joined/engine-pair"].map(|x| Draw::new(x, &[&key]).key());
        out.extend([key, formed[0], formed[1]].map(|x| x.to_vec()));
    }
    out
}

/// The choices behind digits of two bits, one in each byte, and packed.
fn choices(digits: &[u16]) -> [Vec<u8>; 2] {
    let bits = Vec::from_iter(digits.iter().flat_map(|d| [1, 0].map(|l| (!d >> l & 1) as u8)));
    let packed = bits.as_chunks::<8>().0.iter().map(|x| x.iter().rev().fold(0, |sum, bit| sum << 1 | bit));
    [bits[..56].to_vec(), packed.collect()]
}

/// The first string of base transfers at a holder.
fn base(sid: &[u8; 64], j: usize, z: &[Fp]) -> Vec<u8> {
    let (mut seed, mut out) = ([0; 32], vec![0; 32]);
    (0..30).for_each(|i| seed[i] = (z[i / 6].value() >> (8 * (i % 6))) as u8);
    Prefix::new("glaze-lasting/base", &[&links::pair_name(sid, 0, j)]).squeeze(0, &seed, &mut out);
    out
}

#[test]
fn a_run_leaves_no_secret() {
    run(None);
}

#[test]
fn a_refused_run_leaves_no_secret() {
    [1, 5, 10, 11, 16, 20, 22].into_iter().for_each(|round| run(Some(round)));
}

/// A run whose party 0 is watched, up to the round in which it refuses a changed reply.
fn run(refused: Option<usize>) {
    let (t, n, form) = (6, 7, Form::small(1, 2));
    let shape = Shape { form, threshold: t, parties: n };
    let member = |i| Member::made([7; 64], i, t, &Vec::from_iter((0..n).map(|j| pair(i, j))));
    let members = Vec::from_iter((0..n).map(|i| member(i).expect("a member")));
    let (request, mut crs) = (Request::new(members[0].key(), t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let (mut hub, task) = Coordinator::<Plain>::new(&request);
    let begin =
        |i: usize| Party::<Plain>::start(&crs, &members[i], &request, &task, 0, &[1; 64]).expect("a start");
    let start = |i| if i == 0 { watched(|| begin(0)) } else { begin(i) };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..n).map(start).unzip();
    // K, D, a, z and strings at party 0, and z at each holder of a pair with it.
    let (peeked, held) = (Arc::new(Mutex::new(Vec::new())), Arc::new(Mutex::new(Vec::new())));
    for (i, party) in parties.iter_mut().enumerate() {
        let (peeked, held, shape) = (peeked.clone(), held.clone(), shape.clone());
        party.peek(Box::new(move |j, values, bytes| {
            let on = ON.replace(false);
            if i == 0 {
                let first = if values.is_empty() { bytes[..32].to_vec() } else { raw(values, 24) };
                peeked.lock().expect("a lock").push(first);
            }
            if i.min(j) == 0 && values.len() == 1080 && shape.grows(j, i) {
                held.lock().expect("a lock").push((i.max(j), values[..5].to_vec()));
            }
            ON.set(on);
        }));
    }
    let seen = Arc::new(Mutex::new(Vec::new()));
    let kept = seen.clone();
    parties[0].bend(Box::new(move |spot, x| {
        let on = ON.replace(false);
        // Listed polynomials are public. Each part of a table starts at a column of its own.
        let step = if let Spot::Rows(_) = spot { form.rows() + 3 } else { 31 };
        for at in (0..x.len()).step_by(step).filter(|_| !matches!(spot, Spot::Listed(_))) {
            kept.lock().expect("a lock").extend([raw(&x[at..], 24), raw(&x[x.len() - 1 - at..], 24)]);
        }
        ON.set(on);
    }));
    let (mut secrets, pairs) = (Vec::new(), Pairs::new(&members[0], &Vec::from_iter(0..n)));
    let (mut round, mut sid) = (0, [0; 64]);
    let store = loop {
        messages.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
        let (mut replies, name) = hub.close().expect("replies");
        if round == 0 {
            sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]);
            secrets.extend(drawn(&shape, &task, &sid, refused.unwrap_or(99)));
        }
        for h in 0..n {
            let mut pad = [Fp::ZERO; 3];
            pairs.add_zero_p("glaze-lasting/hand-pad", &[&hub.digest(), &[h as u8]], &mut pad);
            secrets.push(raw(&pad, 24));
        }
        for (j, ends) in (1..n).flat_map(|j| [(j, [0, j]), (j, [j, 0])]) {
            let (name, mut pad) = (links::pair_name(&sid, 0, j), vec![0; 32]);
            pairs.stream(j, "glaze-lasting/link-pad", ends, &[&name, &[round as u8]]).squeeze(&mut pad);
            secrets.push(pad);
        }
        // The links follow the sums in a message and in a reply.
        for (bytes, out) in [(&messages[0], true), (&replies[0], false)] {
            let mut end = bytes.len();
            for j in (1..n).rev() {
                let (from, to) = if out { (0, j) } else { (j, 0) };
                let (at, reader) =
                    (end - shape.linked(round, from, to), Pairs::new(&members[to], &pairs.set));
                let inner = links::open(&reader, &sid, &hub.digest(), from, round as u8, &bytes[at..end]);
                assert_eq!(inner.is_some(), at < end);
                secrets.extend(inner.map(|x| x[..24].to_vec()));
                end = at;
            }
        }
        if refused == Some(round) {
            // A false tag on a link is found after the other links are open. A short reply is refused at once.
            replies[0][0] ^= 1;
            replies[0].pop_if(|_| round != 16);
            assert!(watched(|| parties[0].round(&crs, &replies[0])).is_err());
            break None;
        }
        round += 1;
        for (j, label) in (1..n).flat_map(|j| [(j, "point"), (j, "deal-cover"), (j, "hand-cover")]) {
            for ends in [[0, j], [j, 0]] {
                let stream = || pairs.stream(j, &format!("glaze-lasting/{label}"), ends, &[&hub.digest()]);
                let (mut bytes, mut first) = (vec![0; 32], [Zq::ZERO]);
                stream().squeeze(&mut bytes);
                Zq::fill(&mut stream(), &mut first);
                secrets.extend([bytes, raw(&first, 24)]);
            }
        }
        // The last part of the start ends in round 1, and the masks w and the rest of step 1 end in round 11.
        let rest = parties[0].kept().pop().filter(|_| round == 11).map(|x| raw(x, 24));
        let early = Vec::from_iter(match round {
            1 => vec![secrets[2].clone()],
            _ => rest.into_iter().flat_map(|x| [x, secrets[4].clone()]).collect(),
        });
        assert!(early.iter().all(|x| stands(x)));
        let own = watched(|| parties[0].round(&crs, &replies[0]).expect("a step"));
        assert!(!early.iter().any(|x| stands(x)));
        let kept = parties[0].kept().into_iter().filter(|x| !x.is_empty());
        secrets
            .extend(kept.flat_map(|x| [raw(x, 24), raw(&x[x.len() / 2..], 24), raw(&x[x.len() - 3..], 24)]));
        let rest = Vec::from_iter((1..n).map(|i| parties[i].round(&crs, &replies[i]).expect("a step")));
        let sent = |step| if let Step::Send(message) = step { message } else { Vec::new() };
        match own {
            Step::Done(store) if name.is_some() => break Some(store),
            own => messages = [own].into_iter().chain(rest).map(sent).collect(),
        }
    };
    secrets.extend(seen.lock().expect("a lock").drain(..));
    secrets.extend(peeked.lock().expect("a lock").drain(..));
    secrets.extend(held.lock().expect("a lock").iter().map(|(j, z)| base(&sid, *j, z)));
    let Some(store) = store else { return assert_eq!(left(&secrets), 0) };
    let (share, provers, verifiers) = view(&store);
    secrets.extend([raw(share, 24), raw(&share[300..], 24)]);
    for k in 0..n - 1 {
        let (p, v) = (&provers[k], &verifiers[k]);
        secrets.extend([
            raw(&p.roots, 32),
            raw(&p.tags.data, 24),
            raw(&v.held.paths, 32),
            raw(&v.keys.data, 24),
            raw(&v.held.digits, 24),
        ]);
        secrets.extend(choices(&v.held.digits));
    }
    assert_eq!(left(&secrets), 0);
    // Control: the watch finds a copy.
    watched(|| drop(std::hint::black_box(share.to_vec())));
    assert_eq!(left(&secrets), 1);
    // Roots and paths lie in the written bytes at other places than whole words.
    watched(|| drop((*store).write()));
    let heads: HashSet<&[u8]> = secrets.iter().filter_map(|s| s.get(..24)).collect();
    assert!(FREED.take().iter().all(|block| block.windows(24).all(|w| !heads.contains(w))));
}
