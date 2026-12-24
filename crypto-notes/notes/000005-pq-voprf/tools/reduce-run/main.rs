//! The driver of lean/Sylvanite/Spec/Cost/Drive.lean over omu::step, and toy adversaries.
use std::cell::RefCell;
use std::collections::HashMap;
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::server::{evaluate, EvalKey};
use sylvanite_core::xof::Digest;
use sylvanite_core::{client, keccak, keygen, linalg, sponge, suites};
use sylvanite_core::pack::bytes_to_words;
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::omu::{self, Conf, Phase};
use sylvanite_reduce::table::{self, Block, Table};
use sylvanite_reduce::{consts, draw, keys, publish};

struct World {
    cx: &'static Ctx,
    cf: &'static Conf,
    table: Option<Table>,
    /// The machine's state; None while it runs.
    phase: Option<Phase>,
    routed: bool,
    prf: Box<dyn FnMut(&[u8]) -> Vec<u8>>,
    ops: u64,
}

thread_local! {
    static WORLD: RefCell<Option<World>> = const { RefCell::new(None) };
    static RNG: RefCell<([u64; 25], usize)> = const { RefCell::new(([1; 25], 17)) };
}

fn draw_words(n: usize) -> Vec<u64> {
    RNG.with_borrow_mut(|(s, p)| {
        (0..n).map(|_| {
            if *p == 17 {
                keccak::f1600(s);
                *p = 0;
            }
            *p += 1;
            s[*p - 1]
        }).collect()
    })
}

fn world<T>(f: impl FnOnce(&mut World) -> T) -> T {
    WORLD.with_borrow_mut(|w| f(w.as_mut().unwrap()))
}

/// A hash call of the adversary goes to the machine, and one of the machine to the table.
fn hook(b: &[u8]) -> Block {
    if world(|w| w.phase.is_some()) {
        return bytes_to_words(&go(1, vec![b.to_vec()], vec![])[0]).unwrap().try_into().unwrap();
    }
    let fresh: Block = draw_words(17).try_into().unwrap();
    world(|w| {
        w.ops += 1;
        let t = w.table.take().unwrap();
        let (t, v) = if w.routed && !publish::is_public(b) { table::private(t, b, &fresh) } else { table::hash(t, b, &fresh) };
        w.table = Some(t);
        v
    })
}

fn on_table(f: impl FnOnce(Table) -> Table) {
    world(|w| w.table = Some(f(w.table.take().unwrap())))
}

/// Env.go: steps until the machine returns.
fn go(mut op: u8, mut msg: Msg, mut words: Vec<u64>) -> Msg {
    let (cx, cf, mut s) = world(|w| (w.cx, w.cf, w.phase.take().unwrap()));
    loop {
        let (next, act) = omu::step(cf, cx, s, op, msg, words);
        (s, op, msg, words) = (next, 0, vec![], vec![]);
        world(|w| w.routed = false);
        match act {
            Act::Draw(n, routed) => {
                words = draw_words(n);
                world(|w| w.routed = routed);
            }
            Act::Ask(a) => {
                // The challenger's own arithmetic makes no hash call.
                msg = vec![world(|w| (w.prf)(&a[0]))];
            }
            Act::Echo(a) => msg = a,
            Act::Put(b, v) => on_table(|t| table::put(t, &b, &v)),
            Act::Mark => on_table(table::mark),
            Act::Undo => on_table(table::undo),
            Act::Return(a) => {
                world(|w| w.phase = Some(s));
                return a;
            }
        }
    }
}

fn bytes(d: &Digest) -> Vec<u8> {
    d.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn eval(info: &[u8], req: &[u8]) -> Option<Vec<u8>> {
    go(2, vec![info.to_vec(), req.to_vec()], vec![]).pop()
}

fn check(info: &[u8], input: &[u8], out: &Digest) -> bool {
    !go(3, vec![info.to_vec(), input.to_vec(), bytes(out)], vec![]).is_empty()
}

type Forgery = (Vec<u8>, Vec<(Vec<u8>, Digest)>);

/// Env.drive. If knows, the adversary is given the key: prf_key or the machine's k_0, and k_1 in tagged suites.
fn play(cx: &'static Ctx, kind: u8, col: usize, challenge: Vec<u64>, prf: Box<dyn FnMut(&[u8]) -> Vec<u8>>, prf_key: Option<F>, knows: bool) -> bool {
    let (cs, bits): (&[u64], u32) = match cx.s.id {
        2 => (&consts::GAUSS_P192T, consts::GAUSS_B_P192T),
        3 => (&consts::GAUSS_V192, consts::GAUSS_B_V192),
        4 => (&consts::GAUSS_V192T, consts::GAUSS_B_V192T),
        _ => (&consts::GAUSS_B192, consts::GAUSS_B_B192),
    };
    let cf = Box::leak(Box::new(Conf { kind, col, cs: cs.to_vec(), bits }));
    WORLD.set(Some(World { cx, cf, table: None, phase: None, routed: false, prf, ops: 0 }));
    // A simulated proof fails the norm test as a real one can. The reduction then returns false; the test starts again.
    let pk = loop {
        world(|w| (w.table, w.phase) = (Some(table::empty()), Some(Phase::Fresh)));
        if let Some(pk) = go(0, vec![], challenge.clone()).pop() {
            break pk;
        }
        println!("the simulated proof failed");
    };
    let k = world(|w| match &w.phase {
        Some(Phase::Ready(sv)) => [prf_key.unwrap_or(sv.k0), sv.s.k1],
        _ => unreachable!(),
    });
    let (info, pairs) = toy(cx, &pk, knows.then_some(&k[..cx.s.tau]));
    go(4, vec![info], vec![]);
    for (x, y) in pairs {
        go(5, vec![x, bytes(&y)], vec![]);
    }
    !go(6, vec![], vec![]).is_empty()
}

/// Two honest sessions, each with its request sent again and sent damaged. With a key, it adds pairs of its own.
fn toy(cx: &Ctx, pk: &[u8], k: Option<&[F]>) -> Forgery {
    let info: &[u8] = if cx.s.tau == 2 { b"tag" } else { b"" };
    let key = keygen::validate(cx, pk).expect("the simulated key validates");
    let mut pairs = Vec::new();
    let mut answered = 0;
    for s in 0..2u8 {
        let xs: Vec<Vec<u8>> = (0..cx.s.n_main).map(|i| vec![s, i as u8]).collect();
        let rnd: Digest = draw_words(HW).try_into().unwrap();
        let (req, st) = client::blind(cx, &key, info, xs.clone(), &rnd).unwrap();
        let resp = eval(info, &req).expect("an honest request is answered");
        assert_eq!(eval(info, &req).unwrap(), resp);
        answered += 2;
        let mut bad = req.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(eval(info, &bad).is_none());
        let ys = client::finalize(cx, &st, &resp).expect("the reply is accepted");
        for (x, y) in xs.into_iter().zip(ys) {
            assert!(check(info, &x, &y), "the reply is the server's");
            assert!(!check(info, &x, &[0; HW]));
            pairs.push((x, y));
        }
    }
    if let Some(k) = k {
        let ek = EvalKey { kid: key.kid, k: k.to_vec() };
        for i in pairs.len()..answered * cx.s.n_main + 1 {
            let x = vec![9, i as u8, (i >> 8) as u8];
            let y = evaluate(cx, &ek, info, &x).unwrap();
            pairs.push((x, y));
        }
    }
    (info.to_vec(), pairs)
}

/// A rows x n matrix and a sample, real or uniform, as coefficients.
fn challenge(cx: &Ctx, rows: usize, real: bool) -> (Vec<u64>, Vec<u64>) {
    let (n, deg) = (cx.s.n, cx.s.deg);
    let a = draw::uniform(cx.s.q, rows * n * deg, &draw_words(5 * rows * n * deg), 0);
    let c = draw_words(5 * rows * deg);
    if !real {
        return (a, draw::uniform(cx.s.q, rows * deg, &c, 0));
    }
    let mut y = cx.rg.matvec(&linalg::ntt_of(&cx.rg, &a), rows, n, &draw::small(cx, n, &c, 0));
    cx.rg.zq.vadd(&mut y, &draw::small(cx, rows, &c, draw::small_words(cx, n)));
    cx.rg.intt_vec(&mut y);
    (a, y)
}

fn run(name: &str, s: &Suite) {
    let cx: &'static Ctx = Box::leak(Box::new(Ctx::new(s)));
    let report = |what: &str, knows: bool, got: bool, want: bool, t: std::time::Instant| {
        println!("{name} {what} adversary-has-key={knows}: {got} ({} table calls, {:.1?})", world(|w| w.ops), t.elapsed());
        assert_eq!(got, want);
    };
    for (real, knows) in [(true, false), (true, true), (false, true)] {
        for uv in [false, true] {
            let t = std::time::Instant::now();
            let (mut a, y) = challenge(cx, if uv { s.n + s.m } else { s.n }, real);
            a.extend(y);
            let col = if uv { s.tau * s.m - 1 } else { s.m / 2 };
            let got = play(cx, uv as u8, col, a, Box::new(|_| unreachable!()), None, knows);
            report(&format!("MLWE {} real={real}", if uv { "UV" } else { "B" }), knows, got, knows, t);
        }
    }
    for real in [true, false] {
        let t = std::time::Instant::now();
        let k = cx.fc.from_wide(&draw_words(12));
        let mut f = HashMap::new();
        let prf = move |p: &[u8]| {
            let shift = if real { k } else { cx.fc.from_wide(&draw_words(12)) };
            f.entry(p.to_vec()).or_insert_with(|| keys::symbol(cx, &shift, p)).clone()
        };
        let got = play(cx, 2, 0, vec![], Box::new(prf), Some(k), true);
        report(&format!("PRF real={real}"), true, got, real, t);
    }
}

fn main() {
    sponge::HOOK.set(hook).unwrap();
    let all = [("P192T", suites::P192T), ("V192", suites::V192), ("V192T", suites::V192T), ("B192", suites::B192)];
    let args: Vec<String> = std::env::args().skip(1).collect();
    for (n, s) in all.into_iter().filter(|x| args.is_empty() || args.iter().any(|a| a == x.0)) {
        std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(n, &s)).unwrap().join().unwrap();
    }
    println!("reduce-run: OK");
}
