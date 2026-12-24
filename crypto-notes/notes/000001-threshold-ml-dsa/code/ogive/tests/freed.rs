//! What a step of a party leaves in freed blocks and in dead frames follows from the messages and from the work of the
//! coordinator, or a twin run on other seeds leaves it too. Other bytes count as secrets, so the search needs no list
//! of them. Each step also clears its part of the stack and stays within its depth, and no block that it frees holds
//! a run of 32 bytes that lay on the stack before a step.
#![allow(unsafe_code)]

use harness::seed::fixed;
use mldsa::Xof;
use ogive::Form::{Pairs, Slots, Three};
use ogive::{Abort, Coordinator, Form, Keeper, KeyGen, Keying, Made, Making, Name, Next, Plan, PoolRelay};
use ogive::{Relay, Row, Signer, describe, description_id, group, identity_key, read_list};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::mem::take;

type Bytes = Vec<u8>;
type Messages = Vec<Bytes>;

/// The freed blocks and the stretches of dead frames that hold a byte other than zero.
#[derive(Default)]
struct Left {
    heap: HashMap<Bytes, &'static str>,
    stack: HashMap<Bytes, &'static str>,
    public: HashSet<Bytes>,
    /// The steps that cleared less of the stack than they should, with the bytes cleared.
    cleared: Found,
    /// The most stack that each step took, in bytes.
    deep: HashMap<&'static str, usize>,
    /// The blocks that the last steps of a key generation free, with the number of parties that free each.
    last: HashMap<Bytes, usize>,
}
impl Left {
    fn reached(&mut self, step: &'static str, stack: &[u64]) {
        let unused = stack.iter().take_while(|x| x.to_le_bytes() == [PAINT; 8]).count();
        let deep = self.deep.entry(step).or_default();
        *deep = (*deep).max(DEPTH - 8 * unused);
    }
}
type Found = Vec<(&'static str, usize)>;
const PUBLIC: &str = "public";
const DEPTH: usize = 1 << 20;
const PAINT: u8 = 0xaa;
thread_local! {
    static STEP: Cell<Option<&'static str>> = const { Cell::new(None) };
    static LEFT: RefCell<Left> = RefCell::default();
    /// The blocks of the step in work, one after the other, with their ends.
    static FREED: RefCell<(Bytes, Vec<usize>)> = RefCell::default();
}

/// An allocator that copies each block that a watched call frees. A block that grows always moves.
struct Copying;
unsafe impl GlobalAlloc for Copying {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        if let Ok(Some(step)) = STEP.try_with(Cell::take) {
            let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
            if step == PUBLIC {
                let _ = LEFT.try_with(|x| x.borrow_mut().public.insert(block.to_vec()));
            } else if block.iter().any(|&b| b != 0) {
                FREED.with_borrow_mut(|(all, ends)| {
                    all.extend_from_slice(block);
                    ends.push(all.len());
                });
            }
            STEP.set(Some(step));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static ALLOCATOR: Copying = Copying;

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + 8192]);
}
#[inline(never)]
fn below<T>(step: impl FnOnce() -> T) -> Box<T> {
    Box::new(step())
}
#[inline(never)]
fn dead(into: &mut [u64]) {
    let here = 0u64;
    let top = black_box(&raw const here as usize);
    for (i, x) in into.iter_mut().enumerate() {
        *x = unsafe { ((top - DEPTH + 8 * i) as *const u64).read_volatile() };
    }
}
/// The KiB of stack that a step must clear, some less than its wipe, since the end of a call writes there again.
fn clears(step: &str) -> usize {
    match step {
        "reply" | "certify" | "recover" => 600,
        "close" | "forget" | "decline" | "free" => 8,
        "end" | "drop" | "drop_blocks" | "plant" => 0,
        _ => 240,
    }
}
/// The KiB of stack that a call may take. Debug assertions deepen the calls of ML-DSA-87 and Verify.
fn needs(step: &str) -> usize {
    match step {
        "reply" | "certify" | "recover" => 700,
        "identity" | "start" if cfg!(debug_assertions) => 460,
        "relay" | "group" | "session" if cfg!(debug_assertions) => 400,
        _ => 270,
    }
}
/// Runs a step of a party on a painted stack, and keeps what it leaves.
#[inline(never)]
fn party<T>(step: &'static str, call: impl FnOnce() -> T) -> T {
    let (outer, mut stack) = (STEP.take(), vec![0; DEPTH / 8]);
    paint();
    STEP.set(Some(step));
    let out = below(call);
    STEP.set(None);
    dead(&mut stack);
    LEFT.with_borrow_mut(|left| {
        let kind = |x: u64| usize::from(x != 0) + usize::from(x.to_le_bytes() == [PAINT; 8]);
        let (mut depth, mut cleared) = (0, 0);
        for words in stack.chunk_by(|&a, &b| kind(a) == kind(b)).rev() {
            if kind(words[0]) == 1 {
                left.stack.entry(words.iter().flat_map(|x| x.to_le_bytes()).collect()).or_insert(step);
            } else if words[0] == 0 && depth < 32 << 10 {
                cleared = cleared.max(8 * words.len());
            }
            depth += 8 * words.len();
        }
        left.reached(step, &stack);
        if cleared < clears(step) << 10 {
            left.cleared.push((step, cleared));
        }
        let (freed, ends) = FREED.take();
        if step == "certify" {
            let blocks: HashSet<_> =
                [0].iter().chain(&ends).zip(&ends).map(|(&a, &b)| &freed[a..b]).collect();
            blocks.into_iter().for_each(|x| *left.last.entry(x.to_vec()).or_default() += 1);
        }
        ends.iter().fold(0, |from, &end| {
            left.heap.entry(freed[from..end].to_vec()).or_insert(step);
            end
        });
    });
    drop(stack);
    let out = *out;
    STEP.set(outer);
    out
}
/// Runs a call on public values on a painted stack, and notes its depth.
#[inline(never)]
fn public<T>(step: &'static str, call: impl FnOnce() -> T) -> T {
    let mut stack = vec![0; DEPTH / 8];
    paint();
    let out = below(call);
    let outer = STEP.take();
    dead(&mut stack);
    LEFT.with_borrow_mut(|left| left.reached(step, &stack));
    drop(stack);
    STEP.set(outer);
    *out
}
/// What a run leaves. All its work outside the steps of parties is public.
fn watched(run: impl FnOnce()) -> Left {
    STEP.set(Some(PUBLIC));
    run();
    STEP.set(None);
    LEFT.take()
}

/// Forgets what the parties have left so far, with no entry among the public blocks.
fn forget() {
    let outer = STEP.take();
    LEFT.with_borrow_mut(|left| (left.heap, left.stack) = Default::default());
    STEP.set(outer);
}

/// Counts as public what all n parties free alike in their last step, since a cheater among them forms it too.
fn alike(n: usize) {
    let outer = STEP.take();
    LEFT.with_borrow_mut(|left| {
        left.public.extend(take(&mut left.last).into_iter().filter(|x| x.1 == n).map(|x| x.0))
    });
    STEP.set(outer);
}

/// The framed hash of the specification, for public digests that the coordinator does not keep.
fn h(head: &str, parts: &[&[u8]]) -> Bytes {
    let (mut head, mut out) = (head.to_lowercase().into_bytes(), vec![0; 64]);
    head.resize(64, 0);
    let mut x = Xof::shake256().with(&head);
    for part in parts {
        x.absorb(&(part.len() as u64).to_le_bytes());
        x.absorb(part);
    }
    x.finish().squeeze(&mut out);
    out
}
/// The digest that begins with this name in a value of the coordinator.
fn digest<T>(value: &T, name: &Name) -> Bytes {
    let all =
        unsafe { std::slice::from_raw_parts((&raw const *value).cast::<u8>(), size_of::<T>()) }.to_vec();
    all.windows(64).find(|w| w[..16] == *name).unwrap().to_vec()
}
/// The matrix of a key generation, which a run that ends early gives to the parties alone.
fn matrix(form: Form, d: &[u8], first: &[Bytes], second: &[Bytes]) {
    let entries: Bytes = first.iter().flat_map(|x| h("rime/keygen/entry", &[x])).collect();
    let view = h("rime/keygen/view", &[&description_id(d), &[1, 0], &entries, &[]]);
    let coins: Bytes = second.iter().flat_map(|x| x[1568..1600].to_vec()).collect();
    let rho = h(&format!("ogive/{form:?}/dkg/rho"), &[&view, &coins]);
    black_box(Box::new(mldsa::sample::try_expand_a(mldsa::Set::MlDsa65, rho[..32].try_into().unwrap()).0));
}

/// A change of the request to the last place, at this call of this step.
type Spoil = (&'static str, usize, fn(&mut Bytes));
const HONEST: Spoil = ("", 0, |_| ());
fn spoil(how: &mut Spoil, step: &str, asks: &mut Messages) {
    if how.0 == step {
        if how.1 == 0 {
            how.2(asks.last_mut().unwrap());
        }
        how.1 = how.1.wrapping_sub(1);
    }
}
/// All states and replies, or the first refusal, after which the other states end.
fn all<T>(x: Vec<Result<(T, Bytes), Abort>>) -> Result<(Vec<T>, Messages), Abort> {
    let refused = x.iter().find_map(|r| r.as_ref().err().copied());
    let (states, replies): (Vec<T>, Messages) = x.into_iter().flatten().unzip();
    match refused {
        Some(e) => Err(party("end", || states.into_iter().fold(e, |e, _| e))),
        None => Ok((states, replies)),
    }
}
/// A key generation. Only the party whose reply is changed runs that step.
fn keygen(form: Form, seeds: &[[u8; 32]], d: &[u8], label: &str, mut how: Spoil) -> Result<Bytes, Abort> {
    let mut relay = Box::new(Relay::new(d)?);
    let start = |i: usize| {
        let fresh = fixed(label, i as u64);
        party("start", || KeyGen::start(&seeds[i], d, &fresh).map(|(run, m)| (Some(Box::new(run)), m)))
    };
    let (mut runs, mut messages) = all((0..seeds.len()).map(start).collect())?;
    let first = messages.clone();
    for round in 1..5 {
        if round == 2 {
            matrix(form, d, &first, &messages);
        } else if round == 4 {
            let mut other = messages.clone();
            other[0][0] ^= 1;
            assert!(relay.round(&other).is_err());
        }
        assert!(public("relay", || relay.takes(1, &messages[0])));
        let honest = public("relay", || relay.round(&messages))?;
        let mut replies = honest.clone();
        spoil(&mut how, "reply", &mut replies);
        let step = |(i, run): (usize, Option<Box<KeyGen>>)| {
            if replies != honest && replies[i] == honest[i] {
                return Ok((run, Vec::new()));
            }
            party(if round < 4 { "reply" } else { "certify" }, || match run.unwrap().reply(&replies[i])? {
                Keying::Round(run, message) => Ok((Some(run), message)),
                Keying::Certified(message) => Ok((None, message)),
            })
        };
        let steps = runs.into_iter().enumerate().map(step).collect();
        alike(seeds.len());
        (runs, messages) = all(steps)?;
    }
    public("relay", || relay.finish(&messages))
}

type Step = fn(&mut Keeper, &[u8]) -> Result<Bytes, Abort>;
/// The parties and the coordinator of one set.
struct Run {
    label: &'static str,
    form: Form,
    set: u16,
    layers: usize,
    c: Box<Coordinator>,
    #[allow(clippy::vec_box)]
    ks: Vec<Box<Keeper>>,
    ids: Vec<usize>,
    spoil: Spoil,
    tosses: usize,
    pools: Vec<Name>,
}
/// The number of a run on this row that ends at the key check.
fn long(row: u8) -> usize {
    match row {
        2 => 15,
        10 => 67,
        14 => 18,
        _ => 32,
    }
}
impl Run {
    fn new(label: &'static str, form: Form, row: u8, spoils: &[Spoil]) -> Self {
        let (t, n, team, set) = match (form, row) {
            (Three, 10) => (2, 3, 0, 7),
            (Three, _) => (2, 4, 0, 11),
            _ => (3, 4, 3, 15),
        };
        let seeds: [[u8; 32]; 5] = std::array::from_fn(|i| fixed(label, i as u64));
        let (seeds, stranger) = (&seeds[..n], &seeds[4]);
        let keys: Messages = seeds.iter().map(|s| party("identity", || identity_key(s).unwrap())).collect();
        let d = describe(form, &Row::find(row).unwrap(), t, team, b"freed", &keys);
        // A run that fails the key check gives its group to the parties alone.
        let honest = |count| keygen(form, seeds, &d, &format!("{label} key {count}"), HONEST);
        let data = (0..9).find_map(|count| honest(count).inspect_err(|_| forget()).ok()).unwrap();
        if !spoils.is_empty() {
            assert_eq!(honest(long(row)), Err(Abort::KeyCheck));
        }
        for (count, how) in spoils.iter().enumerate() {
            assert!(keygen(form, seeds, &d, &format!("{label} run {count}"), *how).is_err());
        }
        // The identity key that these calls form is public only if no fault strikes it.
        assert_eq!(party("recover", || Signer::recover(stranger, &d, &data).err()), Some(Abort::Nobody));
        assert_eq!(party("start", || KeyGen::start(stranger, &d, &[1; 32]).err()), Some(Abort::Nobody));
        let recover = |s| party("recover", || Box::new(Keeper::new(Signer::recover(s, &d, &data).unwrap())));
        let c = Box::new(Coordinator::new(public("group", || group(&d, &data)).unwrap(), set).unwrap());
        let ids = c.places().to_vec().iter().map(|&i| usize::from(i) - 1).collect();
        let (ks, layers) = (seeds.iter().map(recover).collect(), if row == 10 { 27 } else { 26 });
        Self { label, form, set, layers, c, ks, ids, spoil: HONEST, tosses: 0, pools: Vec::new() }
    }
    /// The running digests of each place after a round, on both sides.
    fn fold(&self, round: usize, sent: &[Bytes], asks: &[Bytes], seen: &mut [Bytes]) {
        let tail = [0, 416, 128][round.saturating_sub(self.layers + 2)];
        for a in 0..3 {
            let (mine, theirs) =
                (sent[a].split_at(sent[a].len() - tail), asks[a].split_at(asks[a].len() - tail));
            for (side, x, y) in [(0, mine.0, theirs.1), (1, mine.1, theirs.0)] {
                let (x, y) = if a < (a + 1 + side) % 3 { (x, y) } else { (y, x) };
                seen[2 * a + side] =
                    h("ogive/three/pool/seen", &[&seen[2 * a + side], &[round as u8, 0], x, y]);
            }
        }
    }
    fn pool(&mut self) -> Result<Name, Abort> {
        let kits = if self.form == Three { 32 } else { 0 };
        let (mut relay, order) = PoolRelay::begin(self.c.group(), self.set, 32, kits)?;
        self.tosses += 1;
        let toss = |&i: &usize| {
            let fresh = fixed(&format!("{} pool {}", self.label, self.tosses), i as u64);
            party("toss", || self.ks[i].signer().toss(&order, &fresh).map(|(m, x)| (Some(Box::new(m)), x)))
        };
        let (mut states, mut sent) = all(self.ids.iter().map(toss).collect())?;
        let (mut digests, mut seen) = (Vec::new(), Vec::new());
        for round in 1.. {
            let mut asks = public("pool", || relay.round(&sent))?;
            spoil(&mut self.spoil, "making", &mut asks);
            if round == 1 {
                digests = asks[0].clone();
            } else if round == 2 {
                let parts = [&order[..64], &order[64..66], &order[66..68], &order[68..], &digests, &asks[0]];
                seen = vec![h("ogive/three/pool", &parts); 7];
            } else if relay.finished() {
                h("ogive/three/coins", &[&seen[6], &asks[0][64..]]);
            } else {
                self.fold(round, &sent, &asks, &mut seen);
            }
            let step = |(a, m): (usize, Option<Box<Making>>)| {
                let k = &mut self.ks[self.ids[a]];
                party("making", || match m.unwrap().step(k.signer(), &asks[a])? {
                    Made::Round(m, message) => Ok((Some(m), message)),
                    Made::Kept(pool) => k.keep(*pool).map(|_| (None, Vec::new())),
                })
            };
            let next = all(states.into_iter().enumerate().map(step).collect());
            if relay.finished() {
                let seen = relay.seen()?;
                digest(&seen, &seen.name());
                self.pools.push(self.c.keep(seen)?);
                return next.map(|_| self.pools[self.pools.len() - 1]);
            }
            (states, sent) = next?;
        }
        unreachable!()
    }
    fn each(&mut self, name: &'static str, step: Step, mut asks: Messages) -> Result<Messages, Abort> {
        spoil(&mut self.spoil, name, &mut asks);
        let one = |(&i, ask): (&usize, &Bytes)| party(name, || step(&mut self.ks[i], ask)).map(|x| ((), x));
        Ok(all(self.ids.iter().zip(&asks).map(one).collect())?.1)
    }
    fn stock(&mut self, pool: &Name) -> Result<(), Abort> {
        let (b, ask) = self.c.commit(pool, 12)?;
        let r = self.each("commit", Keeper::commit, vec![ask; self.ids.len()])?;
        let (b, asks) = public("block", || b.committed(&self.c, &r))?;
        // The name of the content, which the coordinator forms only if all places open.
        let (x, at) = (&asks[0], 19 + 64 * asks.len());
        let (names, end) = ([&self.c.group().gid()[..], &digest(&b, pool)], x.len() - 32 * (asks.len() - 3));
        let counts = [&self.set.to_le_bytes(), &x[16..18], &[x[18], 0], &x[19..at], &x[at..end]];
        h(&format!("ogive/{:?}/content", self.form), &[&names[..], &counts].concat());
        let r = self.each("open", Keeper::open, asks)?;
        let ask = public("block", || b.opened(&mut self.c, &r))?;
        self.each("take", |k, x| k.take(x).map(|_| Vec::new()), vec![ask; self.ids.len()]).map(drop)
    }
    /// A list that all places but the last approve.
    fn list(&mut self, pool: &Name) -> Result<(), Abort> {
        let (form, n) = (self.form, self.ids.len());
        let plan = Plan { places: 12, first: 2, later: 5, slots: if form == Slots { 3 } else { 0 } };
        let (mut s, ask) = self.c.list(pool, self.set & !(1 << self.ids[n - 1]), plan, b"", b"m")?;
        let list: Step = |k, x| {
            let (asked, g) = (read_list(x)?, k.signer().group());
            let (did, gid, i) = (*g.description_id(), *g.gid(), k.signer().party());
            let helps = asked.approvers >> (i - 1) & 1 == 0;
            if helps { k.help(x) } else { k.list(x, &did, &gid, i, asked.set, b"", b"m") }
        };
        let decline: Step = |k, x| k.decline(x).map(|_| Vec::new());
        let reclaim: Step = |k, x| k.reclaim(x).map(|_| Vec::new());
        let [test, call, free]: [Step; 3] = match form {
            Three => [Keeper::score, Keeper::release, reclaim],
            _ => [Keeper::flags, Keeper::call, Keeper::call],
        };
        let d1 = digest(&s, &s.name());
        let listed = self.each("list", list, vec![ask.clone(); n]);
        let mut r = listed.or_else(|e| self.each("decline", decline, vec![ask; n]).and(Err(e)))?;
        let (mut pb, mut first) = (vec![d1.clone(); n], true);
        loop {
            let next = public("session", || s.step(&mut self.c, &r))?;
            if let Next::Test(_, x) | Next::Call(_, x) = &next {
                (0..n).for_each(|a| pb[a] = h("ogive/three/asked", &[&pb[a], &x[a]]));
                if take(&mut first) {
                    h(
                        &format!("ogive/{form:?}/opened"),
                        &[&d1, &x[0][if form == Three { 19 } else { 18 }..]],
                    );
                }
            }
            (s, r) = match next {
                Next::Test(s, x) => (s, self.each("test", test, x)?),
                Next::Call(s, x) => (s, self.each("call", call, x)?),
                Next::Released(_, x) if !x.is_empty() => return self.each("free", free, x).map(drop),
                _ => return Ok(()),
            }
        }
    }
    /// A pool, two blocks, and lists until the stock is spent.
    fn sign(&mut self) -> Result<(), Abort> {
        let pool = self.pool()?;
        self.stock(&pool)?;
        self.stock(&pool)?;
        while self.c.free() > 0 && (self.form != Three || self.c.left(&pool)?.1 > 0) {
            self.list(&pool)?;
        }
        Ok(())
    }
    /// A pool with a block in work.
    fn commit(&mut self) -> Result<Messages, Abort> {
        let pool = self.pool()?;
        let ask = self.c.commit(&pool, 12)?.1;
        self.each("commit", Keeper::commit, vec![ask; self.ids.len()])
    }
    /// Ends all pools, after close or drop_blocks or neither.
    fn end(&mut self, way: usize) {
        for k in &mut self.ks {
            match way % 3 {
                0 => k.lists().iter().for_each(|name| party("close", || k.close(name))),
                1 => party("drop_blocks", || k.drop_blocks()),
                _ => (),
            }
            self.pools.iter().for_each(|name| party("forget", || k.forget(name)));
        }
        self.pools.drain(..).for_each(|name| self.c.forget(&name));
    }
}

fn last(x: &mut Bytes) {
    *x.last_mut().unwrap() ^= 1;
}
/// The own entry, a signature, a deal, a ciphertext and an opening.
const KEYS: [Spoil; 5] = [
    ("reply", 0, last),
    ("reply", 1, |x| x[1600] ^= 1),
    ("reply", 2, last),
    ("reply", 2, |x| x.iter_mut().rev().skip(99).take(1).for_each(|b| *b ^= 1)),
    ("reply", 3, |x| x[0] ^= 1),
];
/// Changes that the last place refuses, at once or (in a layer of the circuit) at the next MAC.
fn spoils(form: Form, layers: usize) -> Vec<Spoil> {
    let mut out: Vec<Spoil> = vec![
        ("making", 0, last),
        ("commit", 0, |x| x[18] = 0),
        ("open", 0, |x| x.truncate(99)),
        ("take", 0, last),
        ("take", 1, |x| x[19] ^= 1),
        ("list", 0, |x| x[25] = 99),
        ("test", 0, last),
    ];
    let more: &[Spoil] = match form {
        Three => &[
            ("making", 1, last),
            ("making", 9, last),
            ("making", layers + 2, last),
            ("making", layers + 3, last),
            ("making", layers + 4, |x| x[0] ^= 1),
            ("making", layers + 4, last),
            ("open", 0, |x| x[147] ^= 1),
            ("test", 1, |x| x[18] = 99),
            ("call", 0, |x| x[16] = 99),
            ("call", 0, |x| x.extend(1..17)),
            ("free", 0, last),
        ],
        Pairs => {
            &[("open", 0, |x| x[211] ^= 1), ("open", 1, last), ("test", 1, |x| x[16] ^= 1), ("call", 0, last)]
        }
        Slots => &[("open", 0, |x| x[211] ^= 1), ("open", 1, last), ("free", 0, last)],
    };
    out.extend(more);
    out
}
/// A key and signatures, then a refusal at each step if spoilt is set. The parties end with all that they hold.
fn play(label: &'static str, form: Form, row: u8, spoilt: bool) {
    let mut run = Run::new(label, form, row, if spoilt { &KEYS } else { &[] });
    run.sign().unwrap();
    run.commit().unwrap();
    run.end(1);
    for (way, how) in spoils(form, run.layers).into_iter().filter(|_| spoilt).enumerate() {
        run.end(way);
        run.spoil = how;
        assert!(run.sign().is_err() && run.spoil.1 > 99, "{} {}", how.0, how.1);
    }
    run.spoil = HONEST;
    run.commit().unwrap();
    run.ks.drain(..).for_each(|k| party("drop", || drop(k)));
}

/// Whether a word is a number above -2^8 and below 2^16 or a place in memory.
fn plain(word: &[u8; 8]) -> bool {
    let (x, here) = (usize::from_le_bytes(*word), 0u8);
    let places = [&raw const here as usize, &raw const ALLOCATOR as usize, word.as_ptr() as usize];
    x < 1 << 16 || x.wrapping_neg() < 1 << 8 || places.iter().any(|at| at >> 40 == x >> 40)
}
/// The place, the length and a hash of each window of 16 and of 64 bytes.
fn windows(block: &[u8]) -> impl Iterator<Item = (usize, usize, u64)> {
    let mix = |a: u64, b: u64| {
        let x = u128::from(a ^ 0x9e37_79b9_7f4a_7c15) * u128::from(b ^ 0xd1b5_4a32_d192_ed03);
        (x >> 64) as u64 ^ x as u64
    };
    let word = |w: &[u8]| u64::from_le_bytes(w.try_into().unwrap());
    let short: Vec<u64> = block.windows(16).map(|w| mix(word(&w[..8]), word(&w[8..]))).collect();
    let long: Vec<u64> = short.windows(49).map(|s| mix(mix(s[0], s[16]), mix(s[32], s[48]))).collect();
    let placed = |len: usize, all: Vec<u64>| all.into_iter().enumerate().map(move |(at, x)| (at, len, x));
    placed(16, short).chain(placed(64, long))
}
/// The windows that can explain bytes. A short one must hold 12 values, since small numbers meet by chance.
fn telling(block: &[u8]) -> impl Iterator<Item = (usize, usize, u64)> {
    let values = |w: &[u8]| (0..16).filter(|&i| !w[..i].contains(&w[i])).count();
    windows(block).filter(move |w| w.1 == 64 || values(&block[w.0..]) >= 12)
}
/// The step and length of the blocks with most or more bytes in span that neither known blocks nor words explain.
fn unknown(
    blocks: &HashMap<Bytes, &'static str>,
    known: &HashSet<&Bytes>,
    words: &HashSet<&[u8; 8]>,
    (most, span): (usize, usize),
) -> Found {
    let open: Vec<_> = blocks.iter().filter(|x| !known.contains(x.0)).collect();
    let mut new: HashSet<u64> = open.iter().flat_map(|x| telling(x.0)).map(|w| w.2).collect();
    let mut sought = vec![false; 1 << 24];
    new.iter().for_each(|x| sought[(x >> 40) as usize] = true);
    for w in known.iter().flat_map(|b| windows(b)).filter(|w| sought[(w.2 >> 40) as usize]) {
        new.remove(&w.2);
    }
    let shows = |block: &Bytes| {
        let mut left: Vec<usize> = block.iter().map(|&b| usize::from(b != 0 && b != PAINT)).collect();
        let plain = block.as_chunks().0.iter().enumerate().filter(|x| plain(x.1) || words.contains(x.1));
        let seen = telling(block).filter(|w| !new.contains(&w.2)).map(|w| (w.0, w.1));
        plain.map(|x| (8 * x.0, 8)).chain(seen).for_each(|(at, n)| left[at..at + n].fill(0));
        left.windows(span.min(left.len())).any(|w| w.iter().sum::<usize>() >= most)
    };
    let found: HashSet<_> = open.into_iter().filter(|x| shows(x.0)).map(|x| (*x.1, x.0.len())).collect();
    let mut found: Found = found.into_iter().collect();
    found.sort();
    found
}
/// What a run leaves beyond public bytes: blocks of up to 8 bytes, other blocks and frames. The twin explains what is
/// the same for all keys, and in frames single words, unless they hold two small numbers, as pieces do.
fn secrets(run: &Left, twin: &Left) -> [Found; 3] {
    let mut known: HashSet<&Bytes> = run.public.iter().chain(&twin.public).collect();
    let word = |x: &Bytes| x[..].try_into().is_ok_and(|w| plain(w) || twin.heap.contains_key(x));
    let short = run.heap.iter().filter(|x| x.0.len() <= 8 && !known.contains(x.0) && !word(x.0));
    let short = short.map(|(block, step)| (*step, block.len())).collect();
    known.extend(twin.heap.keys().chain(twin.stack.keys()));
    let small = |w: &&[u8; 8]| w.as_chunks().0.iter().all(|&x| i32::from_le_bytes(x).unsigned_abs() < 256);
    let words = twin.stack.keys().flat_map(|b| b.as_chunks().0).filter(|w| !small(w)).collect();
    [
        short,
        unknown(&run.heap, &known, &HashSet::new(), (9, 16)),
        unknown(&run.stack, &known, &words, (24, 32)),
    ]
}
fn on_a_deep_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(4 * DEPTH).spawn(test).unwrap().join().unwrap();
}
fn leaves_nothing(form: Form, row: u8) {
    on_a_deep_stack(move || {
        let (run, twin) =
            (watched(|| play("one", form, row, true)), watched(|| play("two", form, row, false)));
        assert_eq!(secrets(&run, &twin), [[]; 3]);
        assert_eq!(run.cleared, []);
        assert_eq!(run.deep.iter().find(|x| *x.1 > needs(x.0) << 10), None);
        // Paint in a block shows room that a value left unset. Padding and public constants give shorter runs.
        let unset = |x: &Bytes| x.chunk_by(|a, b| a == b).any(|x| x[0] == PAINT && x.len() >= 32);
        assert_eq!(run.heap.iter().filter(|x| unset(x.0)).map(|x| x.1).next(), None);
    });
}

#[test]
fn three_signers_on_cells_leave_nothing() {
    leaves_nothing(Three, 2);
}

#[test]
fn three_signers_on_a_grid_leave_nothing() {
    leaves_nothing(Three, 10);
}

#[test]
fn two_pairs_leave_nothing() {
    leaves_nothing(Pairs, 15);
}

#[test]
fn two_pairs_with_slots_leave_nothing() {
    leaves_nothing(Slots, 14);
}

#[test]
fn the_search_sees_planted_values_and_passes_sent_ones() {
    let plant = |label: &str, sent: bool| {
        let x: [u8; 256] = fixed(label, 0);
        let small = x.map(|b| i32::from(b % 9) - 4);
        let blocks = || (x[..2].to_vec(), x[..8].to_vec(), x[..12].to_vec(), small[..32].to_vec());
        party("plant", || drop(black_box(blocks())));
        party("plant", || black_box(&mut { small })[0]);
        party("plant", || black_box(&mut <[u8; 32]>::try_from(&x[..32]).unwrap())[0]);
        party("unwiped", || ());
        if sent {
            black_box((blocks(), x.to_vec(), small.to_vec()));
        }
    };
    on_a_deep_stack(move || {
        let (run, twin) = (watched(|| plant("kept", false)), watched(|| plant("twin", false)));
        let [mut short, heap, stack] = secrets(&run, &twin);
        short.sort();
        assert_eq!([short, heap], [[("plant", 2), ("plant", 8)], [("plant", 12), ("plant", 128)]]);
        assert!(stack.iter().any(|x| x.1 < 256) && stack.iter().any(|x| x.1 >= 256), "{stack:?}");
        assert_eq!(run.cleared.iter().map(|x| x.0).collect::<Vec<_>>(), ["unwiped"]);
        assert_eq!(secrets(&watched(|| plant("sent", true)), &twin), [[]; 3]);
    });
}
