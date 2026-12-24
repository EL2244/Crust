//! No block up to 1 MB that a party of a set-up frees holds a listed secret. The list has the first values of shares,
//! long tags and keys, seeds, masks, pads, missing leaves and keyed sponges, and of some choices and strings.
#![allow(unsafe_code)]
use glaze::draw::Draw;
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::inner::{Label, Use, Vectors, inner};
use glaze_lasting_samples::member::Member;
use glaze_lasting_samples::pairs::Pairs;
use glaze_lasting_samples::params::{DITHER, ERROR, Form, LIFT, OWN, TIE};
use glaze_lasting_samples::samples::commit;
use glaze_lasting_samples::setup::leaves::{Sums, label, sums};
use glaze_lasting_samples::setup::shape::{PROVES, Shape};
use glaze_lasting_samples::setup::{Coordinator, DESIGN, Party, Request, Spot, Step, links, view};
use glaze_lasting_samples::trees::{Names, leaves};
use glaze_lasting_samples::zq::Zq;
use moulin_core::field::Fp;
use moulin_core::pack::Vector;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::ring::I192;
use moulin_mpc::task::Task;
use moulin_mpc::wire::read_into;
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

/// An allocator that keeps a copy of each block up to 1 MB that it frees, unless it is zero. A block that grows moves.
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
        if layout.size() <= 1 << 20 && ON.try_with(|on| on.replace(false)) == Ok(true) {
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

/// The count of freed blocks that hold the first 24 bytes of a secret at a whole word, or all of one with 12 or 96.
fn left(secrets: &[Vec<u8>]) -> usize {
    let head = |s: &Vec<u8>| if [12, 96].contains(&s.len()) { s.len() } else { 24 };
    let heads: HashSet<&[u8]> = secrets.iter().map(|s| &s[..head(s)]).collect();
    let holds = |block: &Vec<u8>, size| block.windows(size).step_by(8).any(|w| heads.contains(w));
    FREED.take().iter().filter(|block| [12, 24, 96].iter().any(|&size| holds(block, size))).count()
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

const FORM: Form = Form::small(1, 1, [3, 2]);

/// The draws of a party, their key and the three parts of its start.
fn draws(own: &[u8; 32], party: u8, task: &[u8], sid: &[u8; 64]) -> (Draws, Vec<Vec<u8>>) {
    let (mut parts, mut key) = ([0; 192], vec![0; 64]);
    Draw::new("glaze-samples/setup-start", &[own, &[party], task, &[0; 8], &[1; 64]]).fill(&mut parts);
    Draw::new("glaze-lasting/draw-key", &[&parts[128..], sid]).fill(&mut key);
    let all = parts.chunks(64).map(<[u8]>::to_vec).chain([key]).collect();
    (Draws::new(&parts[128..].try_into().expect("64 bytes"), sid), all)
}

/// What party 0 draws for steps 1 to 5: the masks w and g, K, bits and seeds, with the choices and digits of the bits.
fn lifted(draws: &Draws, shape: &Shape) -> Vec<Vec<u8>> {
    let w = draws.chain("w", 0, LIFT, shape.dealt_by(0).len());
    let mut out = vec![raw(&w, 24), raw(&[-Zq::from_big(w[w.len() - 1])], 24)];
    out.push(raw(&draws.chain("g", 0, TIE, 1), 24));
    for j in 1..shape.parties {
        let [bits, root, seed] = ["base-bit", "run-root", "run-seed"].map(|name| {
            let mut bytes = vec![0; 27];
            draws.bytes(name, j, &mut bytes);
            bytes
        });
        out.push(Vec::from_iter((0..96).map(|t| bits[t / 8] >> (t % 8) & 1)));
        out.push(Vec::from_iter(bits.iter().flat_map(|x| [!x.reverse_bits(), 0])));
        out.extend([bits, root, seed, raw(&draws.uniform_p("K", j, 3), 24)]);
    }
    out
}

/// The numbers of the missing leaves, and the choices behind them, one in each byte and packed.
fn missing(x: &[i32]) -> [Vec<u8>; 3] {
    let deep = x[..20].iter().flat_map(|d| [2, 1, 0].map(|l| (!(d + 4) >> l & 1) as u8));
    let bits = Vec::from_iter(deep.chain(x[20..].iter().flat_map(|d| [1, 0].map(|l| (!d >> l & 1) as u8))));
    let packed = bits.as_chunks::<8>().0.iter().map(|x| x.iter().rev().fold(0, |sum, bit| sum << 1 | bit));
    [raw(x, 96), bits[..96].to_vec(), packed.collect()]
}

fn large(x: &[I192]) -> Vec<Vec<u8>> {
    Vec::from_iter(x.chunks(1).filter(|x| x[0].low_i64().abs() > 1 << 19).map(|x| raw(x, 24)))
}

/// The first values under each name of step 6, and the rests of the samples on these values.
fn drawn(draws: &Draws, sid: &[u8; 64], n: usize, values: &[Zq]) -> Vec<Vec<u8>> {
    let (own, noise) = (draws.chain("os", 0, OWN, 256), draws.chain("er", 0, ERROR, 271));
    let mut out = vec![raw(&own, 96), raw(&draws.uniform_q("mu", 0, 2), 24)];
    let (label, own) = (Label { setup: *sid, prover: 0, run: *sid, using: Use::Setup }, own.iter());
    let public = Vectors::new(&label, 1, 0, 271);
    let masks = inner(&public, &[public.all()], &Vec::from_iter(own.map(|x| x.low_i64() as i32)));
    out.extend(
        [large(&noise[..40]), large(&masks[..9]), large(&commit(&masks, values, &noise).rests[..9])].concat(),
    );
    out.extend((20..20 * n).flat_map(|x| large(&draws.chain("dt", x, DITHER, 4))));
    out
}

/// Roots, leaves and tags of the trees of j toward h.
fn trees(draws: &Draws, sid: &[u8; 64], [j, h]: [usize; 2]) -> Vec<Vec<u8>> {
    let mut bytes = [0; 1280];
    draws.bytes("root", h, &mut bytes);
    let mut out = Vec::from_iter(bytes.chunks(32).map(<[u8]>::to_vec));
    for (x, root) in bytes.as_chunks::<32>().0.iter().enumerate() {
        let (using, depth, offset) = if x < 20 { (0, 3, 4) } else { (3, 2, 0) };
        let (nodes, mut tag) = (leaves(&Names::new(sid, j, h, using), depth, x % 20, root), [Sums::empty()]);
        let names = Vec::from_iter((0..1 << depth).map(|y| (x % 20 + (depth << 8) + (y << 16)) as u64));
        let weights = Vec::from_iter((0..1 << depth).map(|y| [y - offset]));
        sums(&label(sid, j, h, using), &nodes, &names, &weights, 8, &mut tag);
        out.extend(
            nodes.chunks(32).map(<[u8]>::to_vec).chain([raw(&tag[0].long, 24), raw(&tag[0].masks, 24)]),
        );
    }
    out
}

#[test]
fn a_run_leaves_no_secret() {
    play(99);
}

#[test]
fn a_refused_run_leaves_no_secret() {
    play(15);
    play(20);
}

/// A run in which the reply to party 0 is changed in this round.
fn play(refused: usize) {
    let (t, n, form) = (6, 7, FORM);
    let key = |i: usize, j: usize| core::array::from_fn(|x| (37 * x + 16 * i.min(j) + i.max(j) + 1) as u8);
    let member = |i| Member::made([7; 64], i, t, &Vec::from_iter((0..n).map(|j| key(i, j))));
    let members = Vec::from_iter((0..n).map(|i| member(i).expect("a member")));
    let (request, mut crs) = (Request::new(members[0].key(), t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let (mut hub, task) = Coordinator::<Plain>::new(&request);
    let start =
        |i: usize| Party::<Plain>::start(&crs, &members[i], &request, &task, 0, &[1; 64]).expect("a start");
    let first = [watched(|| start(0))];
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = first.into_iter().chain((1..n).map(start)).unzip();
    let values = Arc::new(Mutex::new(Vec::new()));
    let held = values.clone();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let kept = seen.clone();
    parties[0].bend(Box::new(move |spot| {
        let (on, mut kept) = (ON.replace(false), kept.lock().expect("a lock"));
        if let Spot::Values(12, x) = &spot {
            *held.lock().expect("a lock") = x.to_vec();
        }
        match spot {
            Spot::Share(x) | Spot::Values(_, x) => kept.extend(x.chunks(7).map(|x| raw(x, 24))),
            Spot::Own(_, x, m) => kept.extend([raw(x, 24), raw(&x[250..], 24), raw(m, 24), raw(&m[3..], 24)]),
            Spot::Keys(_, m) => {
                kept.extend(m[..m.len() - 400].as_chunks::<808>().0.iter().map(|x| x[..24].to_vec()))
            }
            Spot::Sums(x) => kept.extend(x.as_chunks::<88>().0.iter().map(|x| [&x[..22], &[0, 0]].concat())),
            Spot::Strings(x) => kept.extend(x.chunks(32).map(<[u8]>::to_vec)),
            Spot::Listed(..) | Spot::Forced(_) => (),
        }
        ON.set(on);
    }));
    // What the provers send to party 0 on their links: a part of the trees, and the first difference of masks.
    let shape = Shape { form, threshold: t, parties: n };
    for (j, party) in parties.iter_mut().enumerate().skip(1) {
        let (kept, grower) = (seen.clone(), shape.grows(j, 0));
        let cut = shape.turn(PROVES[grower as usize], grower);
        let at = cut + shape.trees()[0] + shape.trees()[1] + shape.differences();
        party.bend(Box::new(move |spot| {
            if let Spot::Keys(0, m) = spot {
                let both = [m[cut.next_multiple_of(8)..][..24].to_vec(), [&m[at..at + 22], &[0, 0]].concat()];
                kept.lock().expect("a lock").extend(both);
            }
        }));
    }
    let (mut secrets, pairs) = (Vec::new(), Pairs::new(&members[0], &Vec::from_iter(0..n)));
    for pair in (0..n).map(|j| key(0, j)) {
        let formed = ["glaze-lasting/pair", "glaze-joined/engine-pair"].map(|x| Draw::new(x, &[&pair]).key());
        secrets.extend([pair, formed[0], formed[1]].map(|x: [u8; 32]| x.to_vec()));
    }
    let (mut round, mut sid, mut early) = (0, [0; 64], Vec::new());
    let formed = |sid: &[u8; 64]| {
        let all = Vec::from_iter((0..n).map(|j| draws(&key(j, j), j as u8, &task, sid)));
        let mut out = [drawn(&all[0].0, sid, n, &values.lock().expect("a lock")), all[0].1.to_vec()].concat();
        out.extend((1..n).flat_map(|j| [[0, j], [j, 0]]).flat_map(|way| trees(&all[way[0]].0, sid, way)));
        out.extend(seen.lock().expect("a lock").drain(..).chain(lifted(&all[0].0, &shape)));
        out
    };
    let store = loop {
        messages.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
        let (mut replies, name) = hub.close().expect("replies");
        if round == 0 {
            sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]);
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
        if round == refused {
            *replies[0].last_mut().expect("bytes") ^= 1;
            assert!(watched(|| parties[0].round(&crs, &replies[0])).is_err());
            secrets.extend(formed(&sid));
            return assert_eq!(left(&secrets), 0);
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
        let (drawn, parts) = draws(&key(0, 0), 0, &task, &sid);
        early.extend((round == 1).then(|| parts[2].clone()));
        if let Some(rest) = parties[0].kept().pop().filter(|_| round == 11) {
            early.extend([raw(rest, 24), lifted(&drawn, &shape).remove(0)]);
            let mut handed = Vec::<Fp>::new();
            read_into(&replies[0][replies[0].len() - Vector::values(rest.len()).len()..], &mut handed);
            handed.iter_mut().zip(rest).for_each(|(x, y)| *x = *x + *y);
            secrets.extend(handed.as_chunks::<54>().0.iter().map(|x| raw(x, 24)));
        }
        assert!(early.iter().all(|x| stands(x)));
        let own = watched(|| parties[0].round(&crs, &replies[0]).expect("a step"));
        assert!(!early.drain(..).any(|x| stands(&x)));
        let kept = parties[0].kept().into_iter().filter(|x| !x.is_empty());
        secrets
            .extend(kept.flat_map(|x| [raw(x, 24), raw(&x[x.len() / 2..], 24), raw(&x[x.len() - 3..], 24)]));
        let (small, masks) = parties[0].sides();
        secrets.extend(small.iter().filter(|x| x.len() == 40).flat_map(|x| missing(x)));
        secrets.extend(small.iter().filter(|x| x.len() > 40).flat_map(|x| [raw(x, 24), raw(&x[5120..], 24)]));
        secrets.extend(masks.iter().flat_map(|x| [raw(x, 24), raw(&x[x.len() - 1..], 24)]));
        let rest = Vec::from_iter((1..n).map(|i| parties[i].round(&crs, &replies[i]).expect("a step")));
        let sent = |step| if let Step::Send(message) = step { message } else { Vec::new() };
        match own {
            Step::Done(store) if name.is_some() => break store,
            own => messages = [own].into_iter().chain(rest).map(sent).collect(),
        }
    };
    let (share, _, provers, verifiers) = view(&store);
    secrets.extend(formed(&sid));
    secrets.extend([raw(share, 24), raw(&share[300..], 24)]);
    for k in 0..n - 1 {
        let (p, v) = (&provers[k], &verifiers[k]);
        // The names and weights of the leaves of a deep tree follow its missing leaf. At 1 and 5 they fit no public list.
        for (c, delta) in v.digits.iter().map(|d| (d >> 2) + 4).enumerate().filter(|x| x.1 % 4 == 1) {
            let names = [0, 1, 2].map(|y| c as u64 + (3 << 8) + (((y ^ delta) as u64) << 16));
            secrets.extend([raw(&names, 24), raw(&[0, 1, 2, 3, 4, 5].map(|y| delta - (y ^ delta)), 24)]);
        }
        secrets.extend([
            raw(&p.long, 24),
            raw(&p.joined, 24),
            raw(&v.long, 24),
            raw(&v.joined, 24),
            raw(&v.digits, 24),
        ]);
    }
    assert_eq!(left(&secrets), 0);
    // Control: the watch finds a copy.
    watched(|| drop(std::hint::black_box(share.to_vec())));
    assert_eq!(left(&secrets), 1);
    // The written parts are packed, so they are sought as written and at each place.
    let (bytes, _) = watched(|| (*store).write());
    secrets.extend(bytes[200..].windows(24).step_by(16).map(<[u8]>::to_vec));
    watched(|| drop(bytes));
    let heads: HashSet<&[u8]> =
        secrets.iter().filter_map(|s| s.get(..24).filter(|_| s.len() != 96)).collect();
    assert!(FREED.take().iter().all(|block| block.windows(24).all(|w| !heads.contains(w))));
}
