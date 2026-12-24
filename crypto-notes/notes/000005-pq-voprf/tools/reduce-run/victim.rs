//! The victim layer above a real server.
use std::cell::RefCell;
use std::collections::HashMap;
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params::REF_LEN;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::server::{blind_evaluate, evaluate, load_sk, ServerKey};
use sylvanite_core::{keccak, keygen, sponge, suites};
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::dummy;
use sylvanite_reduce::layer::{has, num, reply};
use sylvanite_reduce::table::{self, Block, Table};
use sylvanite_reduce::victim::{shared, step, VictimPhase};

thread_local! {
    static RNG: RefCell<([u64; 25], usize)> = const { RefCell::new(([9; 25], 17)) };
    static PUBLIC: RefCell<HashMap<Vec<u8>, Block>> = RefCell::new(HashMap::new());
    static PRIVATE: RefCell<Option<Table>> = const { RefCell::new(None) };
    /// 0: outside the layer. 1: a step that is not routed. 2: a routed step.
    static MODE: RefCell<u8> = const { RefCell::new(0) };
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

fn hook(b: &[u8]) -> Block {
    let fresh: Block = words(17).try_into().unwrap();
    let mode = MODE.with_borrow(|m| *m);
    assert!(mode != 1, "a step that is not routed hashed");
    if mode == 2 && !shared(b) {
        let (t, v) = table::private(PRIVATE.take().unwrap(), b, &fresh);
        PRIVATE.set(Some(t));
        return v;
    }
    PUBLIC.with_borrow_mut(|h| *h.entry(b.to_vec()).or_insert(fresh))
}

struct Run<'a> {
    cx: &'a Ctx,
    key: ServerKey,
    state: Option<VictimPhase>,
    sent: Vec<Msg>,
}

impl Run<'_> {
    fn below(&mut self, m: Msg) -> Msg {
        let r = match m[0][0] {
            5 => blind_evaluate(self.cx, &self.key, &m[2], &m[3]).ok(),
            6 => evaluate(self.cx, &self.key.ek, &m[2], &m[3]).ok().map(|d| d.iter().flat_map(|w| w.to_le_bytes()).collect()),
            _ => None,
        };
        self.sent.push(m);
        reply(vec![0], r, None, false)
    }

    /// The driver's loop.
    fn call(&mut self, op: u8, msg: Msg) -> Msg {
        let (mut op, mut msg, mut routed) = (op, msg, false);
        loop {
            PRIVATE.set(routed.then(table::empty));
            MODE.set(if routed { 2 } else { 1 });
            let (s, a) = step(self.cx, self.state.take().unwrap(), op, msg, Vec::new());
            MODE.set(0);
            self.state = Some(s);
            (op, msg, routed) = (0, Vec::new(), false);
            match a {
                Act::Draw(0, r) => routed = r,
                Act::Ask(m) => msg = self.below(m),
                Act::Return(m) => return m,
                _ => panic!("an action that the layer does not use"),
            }
        }
    }
}

fn run(name: &str, s: &Suite) {
    let time = std::time::Instant::now();
    let cx = Ctx::new(s);
    let (pk, sk) = keygen::generate(&cx, &words(HW).try_into().unwrap()).unwrap();
    let key = load_sk(&cx, &sk).unwrap();
    let (r, short) = (dummy::reference(&cx, &key.key.kid), keygen::shorten(&cx, &pk).unwrap());
    let mut v = Run { cx: &cx, key, state: Some(VictimPhase::Fresh), sent: Vec::new() };
    assert!(v.call(0, vec![]).is_empty());
    let t: Vec<u8> = if s.tau == 2 { b"tag".to_vec() } else { vec![] };
    let pair = |i: u128| vec![num(i), t.clone()];

    assert!(!has(&v.call(12, pair(0)), 0) && v.sent.is_empty(), "no password yet");
    v.call(11, vec![b"first".to_vec()]);
    v.call(11, vec![b"other".to_vec()]);
    let stolen = v.call(12, pair(0));
    assert_eq!(stolen, v.call(6, vec![num(0), t.clone(), b"first".to_vec()]), "the first password stays");
    assert!(has(&stolen, 0) && v.sent[0] == v.sent[1]);
    v.call(13, pair(0));
    v.call(14, pair(0));
    assert!(v.sent[2].len() == 4 + s.n_main && v.sent[2][3] == [0] && v.sent[2][4] == b"first");
    assert!(v.sent[3].len() == 3 + s.n_main && v.sent[3][0] == [9]);

    let refused = v.call(16, vec![short.clone(), r.clone()]);
    assert!(!has(&refused, 0) && refused[0].is_empty(), "the reference is not yet validated");
    assert_eq!(v.call(15, vec![pk.clone()])[2], r);
    assert!(!has(&v.call(15, vec![pk.clone(), vec![0; REF_LEN]]), 0));
    assert_eq!(v.call(15, vec![pk.clone(), r.clone()])[2], r);
    assert_eq!(v.call(16, vec![short.clone(), r.clone()])[2], r);
    assert!(!has(&v.call(16, vec![short[1..].to_vec(), r.clone()]), 0));

    let none = v.call(17, pair(0));
    assert!(!has(&none, 0) && none[0].is_empty(), "key 0 was refused");
    for (k, j, good) in [(1, 1, true), (4, 2, false)] {
        let started = v.call(17, pair(k));
        assert!(has(&started, 0) && started[0][0] > 0);
        let mut resp = v.call(5, vec![num(0), t.clone(), started[2].clone()]).remove(2);
        if !good {
            resp.pop();
        }
        let done = v.call(18, vec![num(j), resp.clone()]);
        assert!(has(&done, 2) == good && done[0] == [0] && done.len() == 4);
        let again = v.call(18, vec![num(j), resp]);
        assert!(!has(&again, 2) && again[0] == [0], "the session is spent");
    }
    assert!(v.call(18, vec![num(0), vec![]])[0].is_empty());
    assert!(v.call(255, vec![]).is_empty());
    println!("victim {name}: ok, {:.1} s", time.elapsed().as_secs_f64());
}

fn main() {
    sponge::HOOK.set(hook).unwrap();
    let want: Vec<String> = std::env::args().skip(1).collect();
    for (name, s) in [("P192T", suites::P192T), ("V192", suites::V192), ("V192T", suites::V192T), ("B192", suites::B192)] {
        if want.is_empty() || want.iter().any(|w| w == name) {
            std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(name, &s)).unwrap().join().unwrap();
        }
    }
}
