//! The forger layer between real servers and a toy adversary.
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::server::{blind_evaluate, evaluate, load_sk, ServerKey};
use sylvanite_core::xof::Digest;
use sylvanite_core::{client, keccak, keygen, server_check, sponge, suites};
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::forger::{step, ForgerPhase};
use sylvanite_reduce::layer::{has, not_coins, num, reply, unnum};
use sylvanite_reduce::table::{self, Block, Table};
use sylvanite_reduce::dummy;

struct Servers {
    keys: Vec<(ServerKey, Vec<u8>, Vec<u8>)>,
    answered: HashMap<(u128, Vec<u8>), usize>,
}

thread_local! {
    static RNG: RefCell<([u64; 25], usize)> = const { RefCell::new(([7; 25], 17)) };
    static PUBLIC: RefCell<HashMap<Vec<u8>, Block>> = RefCell::new(HashMap::new());
    static PRIVATE: RefCell<Option<Table>> = const { RefCell::new(None) };
    static ADVERSARY: Cell<bool> = const { Cell::new(false) };
    static CX: Cell<Option<&'static Ctx>> = const { Cell::new(None) };
    static STATE: RefCell<Option<ForgerPhase>> = const { RefCell::new(None) };
    static BELOW: RefCell<Servers> = RefCell::new(Servers { keys: Vec::new(), answered: HashMap::new() });
}

fn words(n: usize) -> Vec<u64> {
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

fn bytes(d: &[u64]) -> Vec<u8> {
    d.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn hook(b: &[u8]) -> Block {
    if ADVERSARY.get() {
        let v = call(1, vec![b.to_vec()]).remove(0);
        return std::array::from_fn(|i| u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
    }
    let fresh: Block = words(17).try_into().unwrap();
    if !not_coins(b) {
        if let Some(t) = PRIVATE.take() {
            let (t, v) = table::private(t, b, &fresh);
            PRIVATE.set(Some(t));
            return v;
        }
    }
    PUBLIC.with_borrow_mut(|h| *h.entry(b.to_vec()).or_insert(fresh))
}

fn below(cx: &Ctx, m: Msg) -> Msg {
    BELOW.with_borrow_mut(|s| {
        if m[0][0] == 2 {
            let (pk, sk) = keygen::generate(cx, &words(HW).try_into().unwrap()).unwrap();
            let k = load_sk(cx, &sk).unwrap();
            let r = dummy::reference(cx, &k.key.kid);
            s.keys.push((k, pk.clone(), sk));
            return reply(vec![0], Some(pk), Some(r), false);
        }
        let i = unnum(&m[1]);
        let k = &s.keys[i as usize];
        match m[0][0] {
            3 => reply(vec![], Some(k.2.clone()), None, false),
            4 => reply(vec![0], Some(k.1.clone()), None, false),
            5 => {
                let r = blind_evaluate(cx, &k.0, &m[2], &m[3]).ok();
                *s.answered.entry((i, m[2].clone())).or_default() += r.is_some() as usize;
                reply(vec![0], r, None, false)
            }
            7 => reply(vec![0], None, None, server_check::verify(cx, &k.0.ek, &m[2], &m[3], &m[4])),
            op => panic!("call {op} went down"),
        }
    })
}

/// The driver's loop.
fn call(op: u8, msg: Msg) -> Msg {
    let (cx, was) = (CX.get().unwrap(), ADVERSARY.replace(false));
    let (mut op, mut msg, mut w, mut routed) = (op, msg, Vec::new(), false);
    loop {
        PRIVATE.set(routed.then(table::empty));
        let (s, a) = step(cx, 2, STATE.take().unwrap(), op, msg, w);
        PRIVATE.set(None);
        STATE.set(Some(s));
        (op, msg, w, routed) = (0, Vec::new(), Vec::new(), false);
        match a {
            Act::Draw(n, r) => (w, routed) = (words(n), r),
            Act::Ask(m) => msg = below(cx, m),
            Act::Echo(m) => msg = m,
            Act::Return(m) => {
                ADVERSARY.set(was);
                return m;
            }
            _ => panic!("a table operation"),
        }
    }
}

fn with(head: Vec<Vec<u8>>, xs: &[Vec<u8>]) -> Msg {
    head.into_iter().chain(xs.iter().cloned()).collect()
}

fn run(name: &str, s: &Suite, forge: bool) {
    let cx: &'static Ctx = Box::leak(Box::new(Ctx::new(s)));
    let time = std::time::Instant::now();
    CX.set(Some(cx));
    STATE.set(Some(ForgerPhase::Fresh));
    BELOW.set(Servers { keys: Vec::new(), answered: HashMap::new() });
    assert!(call(0, vec![]).is_empty());
    ADVERSARY.set(true);
    let t: Vec<u8> = if s.tau == 2 { b"tag".to_vec() } else { vec![] };
    let inputs = |c: u8| (0..s.n_main).map(|i| vec![c, i as u8]).collect::<Vec<_>>();
    let value = |i, x: &[u8]| call(6, vec![num(i), t.clone(), x.to_vec()]).remove(2);
    assert!(!has(&call(4, vec![num(0)]), 0), "no key yet");
    let k0 = call(2, vec![]);
    let k1 = call(2, vec![num(5), b"label".to_vec()]);
    assert!(has(&k1, 1) && !has(&call(2, vec![num(5), b"label".to_vec()]), 0) && !has(&call(2, vec![]), 0));
    assert_eq!(call(4, vec![num(0)])[2], k0[2]);

    let xs = inputs(1);
    let r = call(8, with(vec![num(0), t.clone(), vec![1]], &xs));
    assert!(has(&r, 0) && has(&r, 1) && has(&r, 2) && r[0].len() == 4 && r[0][1] > 0);
    for (x, y) in xs.iter().zip(&r[4..]) {
        assert_eq!(&value(0, x), y);
        assert!(has(&call(7, vec![num(0), t.clone(), x.clone(), y.clone()]), 3));
        assert!(!has(&call(7, vec![num(0), t.clone(), x.clone(), vec![0; DIGEST_BYTES]]), 3));
    }
    assert!(!has(&call(8, with(vec![num(0), t.clone(), vec![0]], &xs)), 2));
    assert!(!has(&call(8, with(vec![num(0), t.clone(), vec![1], vec![]], &xs)), 0));

    assert!(!has(&call(9, with(vec![num(7), t.clone()], &xs)), 0));
    let req = call(9, with(vec![num(0), t.clone()], &xs)).remove(2);
    let resp = call(5, vec![num(0), t.clone(), req.clone()]).remove(2);
    ADVERSARY.set(false);
    assert_eq!(BELOW.with_borrow(|b| blind_evaluate(cx, &b.keys[0].0, &t, &req)).unwrap(), resp, "the reply is the server's");
    ADVERSARY.set(true);
    let mut bad = req.clone();
    *bad.last_mut().unwrap() ^= 1;
    assert!(!has(&call(5, vec![num(0), t.clone(), bad]), 0));
    assert!(call(10, vec![num(0), resp.clone()])[0].is_empty());
    assert!(has(&call(10, vec![num(1), resp.clone()]), 3) && !has(&call(10, vec![num(1), resp]), 3));

    let key = keygen::validate(cx, &k0[2]).unwrap();
    let xs = inputs(2);
    let rnd: Digest = words(HW).try_into().unwrap();
    let (req, st) = client::blind(cx, &key, &t, xs.clone(), &rnd).unwrap();
    let resp = call(5, vec![num(0), t.clone(), req.clone()]).remove(2);
    assert_eq!(call(5, vec![num(0), t.clone(), req])[2], resp);
    for (x, y) in xs.iter().zip(client::finalize(cx, &st, &resp).unwrap()) {
        assert_eq!(value(0, x), bytes(&y), "the output is the random function's");
    }

    let sk1 = load_sk(cx, &call(3, vec![num(1)])[2]).unwrap();
    assert_eq!(bytes(&evaluate(cx, &sk1.ek, &t, b"x").unwrap()), value(1, b"x"));
    if forge {
        let sk = BELOW.with_borrow(|b| b.keys[0].2.clone());
        evaluate(cx, &load_sk(cx, &sk).unwrap().ek, &t, b"one more").unwrap();
        assert!(!has(&call(4, vec![num(0)]), 0), "idle after the forgery");
    }
    ADVERSARY.set(false);
    let out: Vec<Msg> = std::iter::from_fn(|| Some(call(255, vec![])).filter(|m| !m.is_empty())).collect();
    if forge {
        assert_eq!(out[0], vec![num(0), t.clone()]);
        assert_eq!(out.len() - 1, s.n_main + 1);
        assert_eq!(out[1..].iter().map(|m| &m[0]).collect::<HashSet<_>>().len(), s.n_main + 1);
        assert!(out[1..].iter().all(|m| has(&below(cx, vec![vec![7], num(0), t.clone(), m[0].clone(), m[1].clone()]), 3)));
    } else {
        assert!(out.is_empty());
    }
    println!("{name} forger adversary-has-key={forge}: {} pairs ({:.1?})", out.len().saturating_sub(1), time.elapsed());
}

fn main() {
    sponge::HOOK.set(hook).unwrap();
    let all = [("P192T", suites::P192T), ("V192", suites::V192), ("V192T", suites::V192T), ("B192", suites::B192)];
    let args: Vec<String> = std::env::args().skip(1).collect();
    let jobs: Vec<_> = all.into_iter().filter(|x| args.is_empty() || args.iter().any(|a| a == x.0)).map(|(n, s)| {
        std::thread::Builder::new().stack_size(1 << 30).spawn(move || [false, true].map(|f| run(n, &s, f))).unwrap()
    }).collect();
    jobs.into_iter().for_each(|j| { j.join().unwrap(); });
    println!("forger: OK");
}
