//! Moves of a lying coordinator and two cheaters against helpers ahead, in whole pools and blocks. Under all rules no
//! honest lock opens. With the rule that stops a move left out, the move works.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
use common::{Source, ahead, deal_coins, keys};
use glaze_helped::Abort;
use glaze_helped::ahead::lab::{self, Cheat, Keys};
use glaze_helped::ahead::{After, Coordinator, Pool, Session, Shape};
use glaze_helped::key::Key;
use glaze_helped::rows::{self, Kind};
use harness::seed::Seeds;
use pingo::field::Fe;
use pingo::params::{DIM, SIZES};
use pingo::relation::rule;
use pingo::{hash, names, stream, wire};
use rayon::prelude::*;
use std::sync::{Arc, OnceLock};

const SEEDS: Seeds = Seeds::Fixed("cheats");
/// Coins at which true scores pass, and coins that only a shift of three nats reaches.
const NEAR: Source = Source::Middle(0);
const FAR: Source = Source::Middle(-1500);
const R9: u64 = 1 << rule::BOUND;

/// One key for 3 of 5, which a test takes before it starts threads.
/// The places 0 to 2 sign, 3 and 4 help, and cheaters stand at 1 and 2.
fn small() -> &'static [Arc<Key>] {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    KEYS.get_or_init(|| {
        let plan = ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap());
        let stores = keys::deal(&plan, &SEEDS.get("deal", 0, 0)).unwrap().0;
        keys::keys(&stores, &[0, 1, 2, 3, 4], &[0, 2, 3])
    })
}

fn shape(coin: bool) -> Shape {
    Shape { coin, series: 3, blocks: 2, attempts: 2 }
}

/// A step, the round of the engines whose reply it takes (at Answer the block), and whether parties send.
type At = (&'static str, usize, bool);
type Change<'a> = &'a mut dyn FnMut(At, &mut Vec<Vec<u8>>, &mut Rig);
/// The step at which parties refused, with their places.
type Stop = (&'static str, Vec<(usize, Abort)>);

struct Rig {
    c: Coordinator,
    pools: Vec<Pool>,
    shape: Shape,
    pid: [u8; 64],
    number: u64,
}

/// The end of a called block: for each signer whether the sums toward it are its keys.
struct End {
    opened: Vec<bool>,
    signed: bool,
}

impl End {
    fn open(&self) -> bool {
        self.opened == [true; 3] && self.signed
    }
    fn shut(&self) -> bool {
        !self.opened[0] && !self.signed
    }
}

impl Rig {
    fn round(
        &mut self,
        at: (&'static str, usize),
        mut to: Vec<Vec<u8>>,
        change: Change,
        step: impl Fn(usize, &mut Pool, &[u8]) -> Result<Vec<u8>, Abort>,
    ) -> Result<Vec<Vec<u8>>, Stop> {
        change((at.0, at.1, false), &mut to, self);
        let all: Vec<_> = to.iter().enumerate().map(|(p, m)| step(p, &mut self.pools[p], m)).collect();
        let refused: Vec<_> =
            all.iter().enumerate().filter_map(|(p, r)| Some((p, *r.as_ref().err()?))).collect();
        if !refused.is_empty() {
            return Err((at.0, refused));
        }
        let mut from = all.into_iter().flatten().collect();
        change((at.0, at.1, true), &mut from, self);
        Ok(from)
    }

    /// A pool in which each place has its cheat.
    fn new(
        shape: Shape,
        source: Source,
        number: u64,
        cheat: &dyn Fn(usize) -> Cheat,
        change: Change,
    ) -> Result<Rig, Stop> {
        let (k, most) = (small(), [3, 2, 2]);
        let (c, request) = Coordinator::new(k[0].group().clone(), k[0].set(), k[0].active(), shape).unwrap();
        let name =
            |p: usize| Pool::name(k[p].clone(), &request, most, &SEEDS.get("name", p, number)).unwrap();
        let (pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
        let mut rig = Rig { c, pools, shape, pid: [0; 64], number };
        (0..5).for_each(|p| rig.pools[p].cheat(cheat(p)));
        let rules = cheat(0);
        rig.c.without(rules.equations | ((rules.off & lab::BINARY != 0) as u64) << 63);
        let list = rig.c.named(&fresh).unwrap();
        rig.pid = *rig.c.names()[0];
        let mut sent = rig.round(("start", 0), vec![list; 5], change, |_, x, m| x.start(m))?;
        let masked = deal_coins(k, &rig.pid, shape.layout(), source, &SEEDS.get("coins", 0, number));
        for r in 1.. {
            match rig.c.engines(&sent).unwrap() {
                After::Engines(m) => sent = rig.round(("engines", r), m, change, |_, x, m| x.engines(m))?,
                After::Roots(m) => {
                    rig.pools.iter_mut().for_each(|p| p.deal(masked.clone()));
                    rig.c.deal(masked);
                    let step = |p, x: &mut Pool, m: &[u8]| x.roots(m, &SEEDS.get("roots", p, number));
                    sent = rig.round(("roots", r), m, change, step)?;
                    break;
                }
            }
        }
        let lists = rig.c.rooted(&sent[..3]).unwrap();
        let points = rig.round(("toss", 0), lists, change, |_, x, m| x.toss(m))?;
        let toss = rig.c.tossed(&points).unwrap();
        let echo = rig.round(("echo", 0), vec![toss; 5], change, |_, x, m| x.echo(m))?;
        let tags = rig.c.echoed(&echo).unwrap();
        rig.round(("ready", 0), tags, change, |_, x, m| x.ready(m).map(|()| Vec::new()))?;
        Ok(rig)
    }

    /// A block up to its scores, with the request of Prove if an attempt passes.
    fn scored(&mut self, b: usize, change: Change) -> Result<(Session, Option<Vec<u8>>), Stop> {
        let count = (self.number << 16) + b as u64;
        let step = |p, x: &mut Pool, m: &[u8]| x.commit(m, &SEEDS.get("commit", p, count));
        let sent = self.round(("commit", 0), vec![self.c.commit(b); 3], change, step)?;
        let (mut s, m) = self.c.reveal(self.c.committed(b, &sent).unwrap(), b"ctx", b"msg").unwrap();
        let approval = |p: usize| ahead::approval(&small()[p], small()[p].party(), b"ctx", b"msg");
        let sent = self.round(("reveal", 0), vec![m; 3], change, |p, x, m| x.approve(m, &approval(p)))?;
        let m = self.c.revealed(&mut s, &sent).unwrap();
        let step = |p, x: &mut Pool, m: &[u8]| x.score(m, &SEEDS.get("score", p, count));
        let sent = self.round(("score", 0), vec![m; 3], change, step)?;
        let call = self.c.scored(&mut s, &sent, 0).unwrap();
        Ok((s, call.map(|c| c.1)))
    }

    /// A block in which an attempt passes.
    fn block(&mut self, b: usize, change: Change) -> Result<End, Stop> {
        let (mut s, call) = self.scored(b, change)?;
        let call = call.expect("an attempt passes");
        let sent = self.round(("prove", 0), vec![call; 3], change, |_, x, m| x.prove(m))?;
        let mut each = self.c.proved(&mut s, &sent).unwrap();
        if self.shape.coin {
            let sent = self.round(("coin", 0), each, change, |_, x, m| x.coin(m))?;
            let m = self.c.coined(&mut s, &sent).unwrap();
            let sent = self.round(("second", 0), vec![m; 3], change, |_, x, m| x.second(m))?;
            each = self.c.folded(&mut s, &sent).unwrap();
        }
        let sent = self.round(("open", 0), each, change, |_, x, m| x.open(m))?;
        let m = self.c.opened(&mut s, &sent).unwrap();
        let sent = self.round(("answer", b), vec![m; 3], change, |_, x, m| x.answer(m))?;
        let sums = self.c.sums(b, &sent);
        let opened = (0..3).map(|p| Some(sums[p]) == self.pools[p].noted().keys).collect();
        let signature = self.c.answered(s, &sent).unwrap();
        if let Some(sig) = &signature {
            harness::stock::assert_verifies(&small()[0].group().public.pk, b"ctx", b"msg", sig);
        }
        Ok(End { opened, signed: signature.is_some() })
    }
}

fn none(_: At, _: &mut Vec<Vec<u8>>, _: &mut Rig) {}

fn off(rules: u32) -> Cheat {
    Cheat { off: rules, ..Cheat::default() }
}

fn fe(bytes: &[u8]) -> Fe {
    wire::Reader::new(bytes).field().unwrap()
}

/// The last value of a message.
fn tail(m: &[u8]) -> Fe {
    fe(&m[m.len() - 32..])
}

/// Adds to the field value at a byte.
fn add(m: &mut [u8], at: usize, x: Fe) {
    let sum = fe(&m[at..]) + x;
    m[at..at + 32].copy_from_slice(&sum.encode());
}

/// The same for the value number i among the last count.
fn add_tail(m: &mut [u8], count: usize, i: usize, x: Fe) {
    add(m, m.len() - 32 * (count - i), x);
}

/// The value at 0 of the polynomial of degree 2 with these values at 1, 2 and 3.
fn secret(y: &[Fe]) -> Fe {
    Fe::small(3) * (y[0] - y[1]) + y[2]
}

/// A value that is drawn over all sets.
fn common_value(label: &str, input: &[u8]) -> Fe {
    let point = |k: &Arc<Key>| k.seeds().known(label, input, &[], 1).points.fields[0];
    secret(&small().iter().map(point).collect::<Vec<_>>())
}

fn lambda(pid: &[u8; 64]) -> Fe {
    common_value("pingo/helped-blind-p", pid)
}

fn coin(pid: &[u8; 64], series: usize) -> Fe {
    common_value("pingo/helped-first-coin", &names::input(pid, &[series]))
}

/// Block 0 of a pool in which these places shift their scores, under rules for all.
fn shifted(form: bool, liars: &[usize], lie: Cheat, rules: Cheat) -> End {
    let cheat =
        |p| if liars.contains(&p) { Cheat { shift: lie.shift, bits: lie.bits, ..rules } } else { rules };
    Rig::new(shape(form), FAR, 1, &cheat, &mut none).unwrap().block(0, &mut none).unwrap()
}

#[test]
fn honest_signers_open_all_locks() {
    for form in [false, true] {
        let mut rig = Rig::new(shape(form), NEAR, 0, &|_| off(0), &mut none).unwrap();
        assert!((0..3).all(|s| rig.block(2 * s, &mut none).unwrap().open()));
    }
}

#[test]
fn false_scores() {
    let without = |equations| Cheat { equations, ..Cheat::default() };
    for form in [false, true] {
        for (liars, shift) in [(&[1][..], 1108), (&[1, 2], 554)] {
            let lie = Cheat { shift, ..Cheat::default() };
            assert_eq!(shifted(form, liars, lie, off(0)).opened, [false; 3]);
            assert!(shifted(form, liars, lie, without(1 << rule::NORM)).shut());
            assert!(shifted(form, liars, lie, off(lab::BINARY)).shut());
            assert!(shifted(form, liars, lie, without(R9)).open());
        }
    }
}

#[test]
fn a_false_chi() {
    let lie = Cheat { bits: 1108, ..Cheat::default() };
    for form in [false, true] {
        assert!(shifted(form, &[2], lie, off(0)).shut());
        assert!(shifted(form, &[2], lie, Cheat { equations: R9, ..off(0) }).shut());
        assert!(shifted(form, &[2], lie, off(lab::BINARY)).open());
    }
}

/// The numbers of values in the deposits: where series s and the attempts begin, and the places of a prover.
fn layout(form: bool) -> (impl Fn(usize) -> usize, usize) {
    let places = if form { 96 } else { 343 };
    (move |s| 386 + s * (3 * places + 7), places)
}

/// Block 0 of a pool whose replies to Echo are changed.
fn deposited(form: bool, change: impl Fn(&mut Vec<Vec<u8>>)) -> End {
    let mut change = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| {
        if at == ("echo", 0, true) {
            change(m);
        }
    };
    Rig::new(shape(form), NEAR, 0, &|_| off(0), &mut change).unwrap().block(0, &mut none).unwrap()
}

/// A bit of one deposit at each kind of place shuts the honest lock, and the same bit for another series does not.
#[test]
fn changed_deposits() {
    small();
    for form in [false, true] {
        let (series, n) = layout(form);
        let inside = [0, 16, 17, 70, 71, 72, 82, n - 14, n - 1, 2 * n + 5, 3 * n, 3 * n + 3, 3 * n + 4];
        let flip = |x: usize| deposited(form, move |m| m[3][96 + 32 * x] ^= 1);
        let pool = [0, 1, 128, 384, 385, series(3)];
        let read: Vec<_> = pool.into_iter().chain(inside.map(|x| series(0) + x)).collect();
        read.par_iter().for_each(|&x| assert!(flip(x).shut(), "{form} {x}"));
        let unread = [series(1), series(1) + 3 * n, series(2) + 3 * n + 3, series(3) + 1, series(3) + 2];
        unread.par_iter().for_each(|&x| assert!(flip(x).open(), "{form} {x}"));
        assert_eq!(flip(series(0) + 3 * n + 1).opened, [true, false, true]);
    }
}

#[test]
fn dropped_swapped_and_replayed_deposits() {
    for form in [false, true] {
        let (series, mut old) = (layout(form).0, Vec::new());
        let mut keep = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| {
            if at == ("echo", 0, true) {
                old = m.clone();
            }
        };
        Rig::new(shape(form), NEAR, 7, &|_| off(0), &mut keep).unwrap();
        assert!(deposited(form, |m| m[4][96..].fill(0)).shut());
        assert!(deposited(form, |m| m[4][96..].copy_from_slice(&old[4][96..])).shut());
        assert!(deposited(form, |m| (3..5).for_each(|j| m[j][96..].copy_from_slice(&old[j][96..]))).shut());
        let turn = |m: &mut Vec<u8>| {
            m[96 + 32 * series(0)..96 + 32 * series(2)].rotate_left(32 * (series(1) - series(0)))
        };
        assert!(deposited(form, |m| m[3..].iter_mut().for_each(turn)).shut());
        let attempts = |m: &mut Vec<u8>| m[96 + 32 * series(3)..].rotate_left(32);
        assert!(deposited(form, |m| m[3..].iter_mut().for_each(attempts)).shut());
        // Only sums are kept, so the helpers may trade their deposits.
        let trade = |m: &mut Vec<Vec<u8>>| {
            let (a, b) = m.split_at_mut(4);
            a[3][96..].swap_with_slice(&mut b[0][96..]);
        };
        assert!(deposited(form, trade).open());
    }
}

/// Block 0 of a true pool, with one list of messages changed.
fn changed(form: bool, at: At, change: impl Fn(&mut Vec<Vec<u8>>)) -> Result<End, Stop> {
    let mut rig = Rig::new(shape(form), NEAR, 0, &|_| off(0), &mut none).unwrap();
    rig.block(0, &mut |now, m, _| {
        if now == at {
            change(m)
        }
    })
}

#[test]
fn false_sums_coins_and_split_views() {
    for form in [false, true] {
        let shut =
            |at, change: &dyn Fn(&mut Vec<Vec<u8>>)| changed(form, at, change).unwrap().opened == [false; 3];
        assert!(shut(("open", 0, true), &|m| add(&mut m[1], 0, Fe::ONE)));
        assert!(shut(("open", 0, true), &|m| m[1][32] ^= 1));
        assert!(shut(("answer", 0, false), &|m| add(&mut m[0], 2, Fe::ONE)));
        assert!(shut(("answer", 0, false), &|m| m[0][34] ^= 1));
        let last = |m: &mut Vec<u8>| add_tail(m, 1, 0, Fe::ONE);
        assert!(shut(("open", 0, false), &|m| last(&mut m[0])));
        assert!(shut((if form { "second" } else { "prove" }, 0, true), &|m| last(&mut m[1])));
        assert!(changed(form, ("none", 0, true), |_| {}).unwrap().open());
    }
    let shut =
        |at, change: &dyn Fn(&mut Vec<Vec<u8>>)| changed(true, at, change).unwrap().opened == [false; 3];
    assert!(shut(("coin", 0, true), &|m| add(&mut m[1], 0, Fe::ONE)));
    assert!(shut(("second", 0, false), &|m| add(&mut m[0], 2, Fe::ONE)));
    assert!(shut(("coin", 0, false), &|m| add_tail(&mut m[0], 1, 0, Fe::ONE)));
    assert!(shut(("prove", 0, true), &|m| add_tail(&mut m[1], 30, 0, Fe::ONE)));
}

/// A helper that sees another digest gets a polynomial through its own point, and still no signer is ready.
#[test]
fn another_digest_and_old_tags() {
    let all = |step| Some((step, vec![(0, Abort::Test), (1, Abort::Test), (2, Abort::Test)]));
    let (mut point, mut old) = (Vec::new(), Vec::new());
    let mut change = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| match at {
        ("toss", _, false) => m[3][0] ^= 1,
        ("toss", _, true) => point = m[3].clone(),
        ("echo", _, false) => m[3] = [&point[..], &[0; 64]].concat(),
        _ => {}
    };
    assert_eq!(Rig::new(shape(false), NEAR, 0, &|_| off(0), &mut change).err(), all("ready"));
    let mut keep = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| {
        if at == ("ready", 0, false) {
            old = m.clone();
        }
    };
    Rig::new(shape(false), NEAR, 7, &|_| off(0), &mut keep).unwrap();
    let mut replay = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| {
        if at == ("ready", 0, false) {
            m.iter_mut().zip(&old).for_each(|(x, y)| x[96..].copy_from_slice(&y[96..]));
        }
    };
    assert_eq!(Rig::new(shape(false), NEAR, 0, &|_| off(0), &mut replay).err(), all("ready"));
}

/// The cheaters fit a line with the value 7 at 0 to the point of the one honest signer. Helpers get the true toss.
#[test]
fn a_toss_of_the_coordinator() {
    let play = |rules: u32| {
        let mut y = Vec::new();
        let mut change = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| match at {
            ("toss", _, true) => {
                y = m.iter().map(|x| fe(x)).collect();
                let line = |x| (Fe::small(7) + (y[0] - Fe::small(7)) * Fe::small(x)).encode().to_vec();
                (m[1], m[2]) = (line(2), line(3));
            }
            ("echo", _, false) => {
                assert_eq!(fe(&m[0]), Fe::small(7));
                let top = (y[0] - y[1] - y[1] + y[2]) * Fe::small(2).inverse();
                let next = y[1] - y[0] - Fe::small(3) * top;
                m[3..].fill([secret(&y), next, top].map(|x| x.encode()).concat());
            }
            _ => {}
        };
        let cheat = |p| off(if p == 1 || p == 2 { lab::POINT | lab::ECHO } else { rules });
        Rig::new(shape(false), NEAR, 0, &cheat, &mut change)?.block(0, &mut none)
    };
    assert_eq!(play(0).err(), Some(("ready", vec![(0, Abort::Test)])));
    assert!(play(lab::ECHO).unwrap().open());
}

/// With no screen e is the blind times the check value, and the coordinator returns zero.
#[test]
fn the_screen() {
    for form in [false, true] {
        let play = |rules| {
            let cheat = |p| Cheat { shift: if p == 1 { 1108 } else { 0 }, ..off(rules) };
            let mut rig = Rig::new(shape(form), FAR, 1, &cheat, &mut none).unwrap();
            rig.c.tell(Fe::ZERO, Fe::ZERO);
            rig.block(0, &mut none).unwrap()
        };
        assert!(play(0).shut() && play(lab::SCREEN).open());
    }
}

/// Moves the parts of a cheater so that the sums toward each signer become these keys.
fn aim(m: &mut [Vec<u8>], sums: &[Keys], keys: &[Keys]) {
    for a in 0..3 {
        add(&mut m[1], 32 * a, keys[a].0 - sums[a].0);
        (0..32).for_each(|i| m[1][96 + 32 * a + i] ^= keys[a].1[i] ^ sums[a].1[i]);
    }
}

/// With no factors a cheater reads the error from its own key, and takes it off the honest one.
#[test]
fn the_factors() {
    for form in [false, true] {
        let play = |rules| {
            let cheat = |p| Cheat { shift: if p == 1 { 1108 } else { 0 }, ..off(rules) };
            let mut rig = Rig::new(shape(form), FAR, 1, &cheat, &mut none).unwrap();
            let mut change = |at: At, m: &mut Vec<Vec<u8>>, rig: &mut Rig| {
                if at == ("answer", 0, true) {
                    let sums = rig.c.sums(0, m);
                    let error = sums[1].0 - rig.pools[1].noted().keys.unwrap().0;
                    aim(m, &sums, &sums.iter().map(|s| (s.0 - error, s.1)).collect::<Vec<_>>());
                }
            };
            rig.block(0, &mut change).unwrap()
        };
        assert!(play(0).shut() && play(lab::FACTORS).open());
    }
}

/// A shifted e shows a cheater its factor. If the factor serves a second series, a false proof there shows the blind.
#[test]
fn one_series_for_each_factor() {
    let play = |rules| {
        let mut rig = Rig::new(shape(false), NEAR, 0, &|_| off(rules), &mut none).unwrap();
        let mut left = Fe::ZERO;
        let mut read = |at: At, m: &mut Vec<Vec<u8>>, rig: &mut Rig| {
            if at.0 == "answer" && at.2 {
                left = rig.c.sums(at.1, m)[1].0 - rig.pools[1].noted().keys.unwrap().0;
            }
        };
        rig.c.tell(Fe::ONE, Fe::ONE);
        assert!(rig.block(0, &mut read).unwrap().shut());
        let factor = left;
        rig.c.tell(Fe::ONE, Fe::ZERO);
        rig.pools[1].noted().shift = 300;
        let mut read = |at: At, m: &mut Vec<Vec<u8>>, rig: &mut Rig| {
            if at.0 == "answer" && at.2 {
                left = rig.c.sums(at.1, m)[1].0 - rig.pools[1].noted().keys.unwrap().0;
            }
        };
        assert!(rig.block(2, &mut read).unwrap().shut());
        let blind = left * (factor * rig.pools[1].noted().check.unwrap()).inverse();
        let mut fit = |at: At, _: &mut Vec<Vec<u8>>, rig: &mut Rig| {
            if at == ("open", 0, true) {
                let check = rig.pools[1].noted().check.unwrap();
                rig.c.tell(Fe::ONE, -(blind * check));
            }
        };
        (blind == lambda(&rig.pid), rig.block(4, &mut fit).unwrap())
    };
    let (all, less) = (play(0), play(lab::SERIES_IN_FACTORS));
    assert!(!all.0 && all.1.shut() && less.0 && less.1.open());
}

/// A true run shows the keys. If they read no view, they open the locks of a false run.
#[test]
fn keys_read_the_view() {
    for form in [false, true] {
        let play = |rules| {
            let mut rig = Rig::new(shape(form), NEAR, 0, &|_| off(rules), &mut none).unwrap();
            assert!(rig.block(0, &mut none).unwrap().open());
            let old: Vec<_> = (0..3).map(|p| rig.pools[p].noted().keys.unwrap()).collect();
            rig.pools[1].noted().shift = 300;
            let mut change = |at: At, m: &mut Vec<Vec<u8>>, rig: &mut Rig| {
                if at == ("answer", 2, true) {
                    let sums = rig.c.sums(2, m);
                    aim(m, &sums, &old);
                }
            };
            rig.block(2, &mut change).unwrap()
        };
        assert!(play(0).shut() && play(lab::VIEW).open());
    }
}

/// The masked entries of a proof.
fn entries(proof: &[u8]) -> Vec<i128> {
    let extra = small()[0].group().d.extra;
    wire::unpack_masked(&proof[160..160 + wire::masked_len(&SIZES, extra)], &SIZES, extra).unwrap()
}

/// A deposit over the deposit for 1 is the helper's point of a mask. With two corrupt points it gives the direction.
#[test]
fn hand_pads() {
    let play = |rules| {
        let (mut deposits, mut proof) = (Vec::new(), Vec::new());
        let mut keep = |at: At, m: &mut Vec<Vec<u8>>, _: &mut Rig| match at {
            ("echo", _, true) => deposits = m[3][96..].to_vec(),
            ("prove", _, true) => proof = m[0].clone(),
            _ => {}
        };
        let mut rig = Rig::new(shape(false), NEAR, 0, &|_| off(rules), &mut keep).unwrap();
        assert!(rig.block(0, &mut keep).unwrap().open());
        let (k, helper) = (small(), small()[3].party());
        // The cheaters take their own pads off.
        let bare = |kind: u8, at: usize, count: usize| {
            let mut out: Vec<_> = (0..count).map(|x| fe(&deposits[32 * (at + x)..])).collect();
            for key in k[1..3].iter().filter(|_| rules == 0) {
                let name = [names::input(&rig.pid, &[helper, key.party()]), vec![kind, 0, 0]].concat();
                let pair = (1 << helper) | (1 << key.party());
                let mut s = stream::one("pingo/helped-hand-p", &key.links()[helper], pair, &name);
                out.iter_mut().for_each(|x| *x = *x - hash::field(&mut s));
            }
            out
        };
        let (over, third) = (bare(0, 0, 1)[0].inverse(), bare(1, 386, DIM));
        let name = names::input(&rig.pid, &[0, k[0].party()]);
        let point = |p: usize| k[p].seeds().points(0, "pingo/early", &name, &SIZES[..258], 0);
        let (first, second, masked) = (point(1), point(2), entries(&proof));
        let mask = |i: usize| {
            Fe::small(6) * first.ints[i] - Fe::small(8) * second.ints[i] + Fe::small(3) * third[i] * over
        };
        let short = |x: Fe| x.words()[0] < 1 << 14 && x.words()[1..] == [0; 3];
        (0..DIM).filter(|&i| short(Fe::signed(masked[i] + (1 << 13)) - mask(i))).count()
    };
    assert_eq!((play(0), play(lab::HAND)), (0, DIM));
}

/// Two proofs in one series show the difference of two directions.
#[test]
fn one_call_for_a_series() {
    for form in [false, true] {
        let play = |rules| {
            let mut rig = Rig::new(shape(form), NEAR, 0, &|_| off(rules), &mut none).unwrap();
            let calls = [0, 1].map(|b| rig.scored(b, &mut none).unwrap().1.unwrap());
            let first = entries(&rig.pools[0].prove(&calls[0]).unwrap());
            let second = entries(&rig.pools[0].prove(&calls[1])?);
            Ok((0..DIM).all(|i| (first[i] - second[i]).abs() < 1 << 14) && first[..DIM] != second[..DIM])
        };
        assert_eq!((play(0), play(lab::TAKE)), (Err(Abort::Refused), Ok(true)));
    }
}

/// A prover that knows the coin before its first part moves one value of G, and three nats pass.
#[test]
fn the_coin_opens_after_the_first_parts() {
    let play = |series| {
        let cheat = |p| Cheat { shift: if p == 1 { 1108 } else { 0 }, ..off(0) };
        let mut rig = Rig::new(shape(true), FAR, 1, &cheat, &mut none).unwrap();
        rig.pools[1].noted().coin = Some(coin(&rig.pid, series));
        rig.block(0, &mut none).unwrap()
    };
    assert!(play(1).shut() && play(0).open());
}

/// A pool under the secret coin. change sees the replies to round r of the powers, and the weights that follow g_30 on
/// the reply as it stands or on an empty one. It gives whether all points lie on the true powers.
fn powers(
    rules: u32,
    number: u64,
    mut change: impl FnMut(usize, &mut Vec<Vec<u8>>, &mut Rig, &dyn Fn(bool) -> Vec<Fe>),
) -> Result<bool, Stop> {
    let (mut g, mut last, mut good) = (None, Vec::new(), false);
    let chain = |r: usize, g: &[u8; 64], reply: &[u8]| {
        let mut s = hash::xof("pingo/helped-power-chain", &[&hash::number(r), g, reply]);
        let mut next = [0; 64];
        s.squeeze(&mut next);
        (next, (0..87).map(|_| hash::field(&mut s)).collect::<Vec<_>>())
    };
    let mut outer = |at: At, m: &mut Vec<Vec<u8>>, rig: &mut Rig| match at {
        ("engines" | "roots", r, false) => {
            let before = *g.get_or_insert(rig.pid);
            change(r, m, rig, &|early| if early { chain(30, &before, &[]).1 } else { last.clone() });
            if r <= 30 {
                let (next, weights) = chain(r, &before, &m[0][m[0].len() - 96..]);
                (g, last) = (Some(next), weights);
            }
        }
        ("toss", _, false) => {
            let points: Vec<_> = rig.pools.iter().map(|p| p.powers().unwrap()).collect();
            let fits = |s: usize| {
                let (z, mut want) = (coin(&rig.pid, s), lambda(&rig.pid));
                (0..31).all(|u| {
                    let y: Vec<_> = points.iter().map(|p| p[31 * s + u]).collect();
                    let fine = secret(&y) == want && (0..2).all(|i| secret(&y[i + 1..]) == y[i]);
                    want = want * z;
                    fine
                })
            };
            good = (0..3).all(fits);
        }
        _ => {}
    };
    Rig::new(shape(true), NEAR, number, &|_| off(rules), &mut outer)?;
    Ok(good)
}

/// Whether the honest places 0, 3 and 4 refused the reply to Verdict.
fn stopped(end: Result<bool, Stop>) -> bool {
    end.is_err_and(|e| e.0 == "roots" && [0, 3, 4].iter().all(|&p| e.1.contains(&(p, Abort::Test))))
}

/// Adds to the value for a series in all replies of a round.
fn err(m: &mut [Vec<u8>], count: usize, i: usize, x: Fe) {
    m.iter_mut().for_each(|reply| add_tail(reply, count, i, x));
}

#[test]
fn false_split_and_replayed_powers() {
    assert_eq!(powers(0, 0, |_, _, _, _| {}), Ok(true));
    let wrong = |rules, at: usize, upto: usize| {
        powers(rules, 0, |r, m, _, _| {
            if r == at {
                err(&mut m[..upto], if r <= 30 { 3 } else { 1 }, 0, Fe::ONE)
            }
        })
    };
    [1, 2, 17, 29, 30, 31, 32].par_iter().for_each(|&r| assert!(stopped(wrong(0, r, 5)), "{r}"));
    [1, 17, 30, 31].par_iter().for_each(|&r| assert!(stopped(wrong(0, r, 1)), "{r}"));
    assert_eq!(wrong(lab::VERDICT, 17, 5), Ok(false));
    assert_eq!(wrong(lab::EACH_POWER, 30, 5), Ok(false));
    assert!(stopped(wrong(lab::EACH_POWER, 29, 5)));
    let mut old = vec![Vec::new(); 33];
    assert_eq!(powers(0, 7, |r, m, _, _| old[r] = m.clone()), Ok(true));
    let replay = |r: usize, m: &mut Vec<Vec<u8>>| {
        let len = if r <= 30 { 96 } else { 32 };
        let put = |(x, y): (&mut Vec<u8>, &Vec<u8>)| {
            let at = x.len() - len;
            x[at..].copy_from_slice(&y[at..])
        };
        m.iter_mut().zip(&old[r]).for_each(put);
    };
    assert!(stopped(powers(0, 0, |r, m, _, _| replay(r, m))));
}

/// An error in the last power, and a move that would hide it. Each works only with its rule left out.
#[test]
fn rules_of_the_powers() {
    small();
    type Move = fn(usize, &mut Vec<Vec<u8>>, &mut Rig, &dyn Fn(bool) -> Vec<Fe>);
    let known: Move = |r, m, _, w| match r {
        30 => err(m, 3, 0, Fe::ONE),
        31 => err(m, 1, 0, w(false)[28]),
        _ => {}
    };
    let cancel: Move = |r, m, _, w| {
        if r == 30 {
            err(m, 3, 0, w(true)[57]);
            err(m, 3, 1, -w(true)[28]);
        }
    };
    let zero: Move = |r, m, _, _| match r {
        30 => err(m, 3, 0, Fe::ONE),
        31 => {
            let all = tail(&m[0]);
            err(m, 1, 0, -all)
        }
        _ => {}
    };
    let read: Move = |r, m, rig, _| match r {
        30 => err(m, 3, 0, Fe::ONE),
        32 => {
            let error = tail(&m[1]) + rig.pools[1].kept().unwrap()[0];
            err(m, 1, 0, -error)
        }
        _ => {}
    };
    let plays = [
        (lab::PRODUCTS, known),
        (lab::WEIGHTS, cancel),
        (lab::LAST_MASK, zero),
        (lab::BLIND, read),
        (lab::TARGET, read),
    ];
    plays.par_iter().for_each(|&(rule, play)| {
        assert!(stopped(powers(0, 0, play)), "{rule}");
        assert_eq!(powers(rule, 0, play), Ok(false), "{rule}");
        assert_eq!(powers(rule, 0, |_, _, _, _| {}), Ok(true), "{rule}");
    });
}

/// With no mask in round 31, or no blind, the same error shows lambda.
#[test]
fn an_error_shows_no_blind() {
    let shown = |rules, at: usize| {
        let mut found = false;
        let end = powers(rules, 0, |r, m, rig, w| {
            if r == 30 {
                err(m, 3, 0, Fe::ONE);
            } else if r == at {
                let own = if r == 32 { rig.pools[1].kept().unwrap()[0] } else { Fe::ZERO };
                found = tail(&m[1]) + own == -(w(false)[28] * lambda(&rig.pid));
            }
        });
        assert!(stopped(end));
        found
    };
    assert!(!shown(0, 31) && shown(lab::LAST_MASK, 31) && !shown(0, 32) && shown(lab::BLIND, 32));
}
