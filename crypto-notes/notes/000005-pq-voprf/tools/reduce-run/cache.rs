//! The cache layer between a real server and a toy adversary.
use std::cell::RefCell;
use std::collections::HashMap;
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::server::{blind_evaluate, evaluate, load_sk};
use sylvanite_core::{client, keccak, keygen, sponge, suites};
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::cache::{step, CachePhase};
use sylvanite_reduce::layer::has;
use sylvanite_reduce::table::Block;

thread_local! {
    static ORACLE: RefCell<([u64; 25], HashMap<Vec<u8>, Block>)> = RefCell::new(([9; 25], HashMap::new()));
}

fn hook(b: &[u8]) -> Block {
    ORACLE.with_borrow_mut(|(s, h)| {
        *h.entry(b.to_vec()).or_insert_with(|| {
            keccak::f1600(s);
            s[0..17].try_into().unwrap()
        })
    })
}

fn bytes(d: &[u64]) -> Vec<u8> {
    d.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn run(name: &str, s: &Suite) {
    let cx = Ctx::new(s);
    let (pk, sk) = keygen::generate(&cx, &[3; HW]).unwrap();
    let k = load_sk(&cx, &sk).unwrap();
    let (mut state, mut passed) = (Some(CachePhase::Fresh), 0);
    let mut call = |op: u8, msg: Msg| {
        let (mut op, mut msg) = (op, msg);
        loop {
            let (s, a) = step(&cx, state.take().unwrap(), op, msg, Vec::new());
            state = Some(s);
            op = 0;
            match a {
                Act::Ask(m) if m[0] == [2] => {
                    passed += 1;
                    msg = blind_evaluate(&cx, &k, &m[1], &m[2]).into_iter().collect();
                }
                Act::Ask(m) => {
                    let ok = evaluate(&cx, &k.ek, &m[1], &m[2]).is_ok_and(|d| bytes(&d) == m[3]);
                    msg = if ok { vec![vec![]] } else { vec![] };
                }
                Act::Return(m) => return (m, passed),
                _ => panic!("not an action of the cache"),
            }
        }
    };
    let r = call(0, vec![pk.clone()]).0;
    assert!(r[2] == pk && r[3][0] == s.id && r[3][1..] == bytes(&k.key.kid));
    let t: Vec<u8> = if s.tau == 2 { b"tag".to_vec() } else { vec![] };
    let xs: Vec<_> = (0..s.n_main).map(|i| vec![i as u8]).collect();
    let key = keygen::validate(&cx, &pk).unwrap();
    let (req, st) = client::blind(&cx, &key, &t, xs.clone(), &[5; HW]).unwrap();
    let mut bad = req.clone();
    *bad.last_mut().unwrap() ^= 1;
    assert!(matches!(call(5, vec![t.clone(), bad.clone()]), (r, 1) if !has(&r, 0)));
    let (first, n) = call(5, vec![t.clone(), req.clone()]);
    assert!(has(&first, 0) && n == 2);
    assert!(call(5, vec![t.clone(), req.clone()]) == (first.clone(), 2), "a repeated request went down");
    assert!(matches!(call(5, vec![t.clone(), bad]), (r, 2) if !has(&r, 0)));
    assert!(matches!(call(5, vec![t.clone(), vec![0; 9]]), (r, 2) if !has(&r, 0)));
    let y = bytes(&client::finalize(&cx, &st, &first[2]).unwrap()[0]);
    assert!(has(&call(7, vec![t.clone(), xs[0].clone(), y.clone()]).0, 3));
    assert!(!has(&call(7, vec![t.clone(), vec![99, 9], y.clone()]).0, 3));
    assert!(!has(&call(7, vec![t.clone(), xs[0].clone(), y[1..].to_vec()]).0, 3));
    assert!(call(4, vec![]).0[2] == pk && call(8, vec![y.clone()]).0 == [y] && call(255, vec![]).0.is_empty());
    println!("cache {name}: ok");
}

fn main() {
    sponge::HOOK.set(hook).unwrap();
    let only: Vec<String> = std::env::args().skip(1).collect();
    let all = [("P192T", suites::P192T), ("V192", suites::V192), ("V192T", suites::V192T), ("B192", suites::B192)];
    for (n, s) in all.into_iter().filter(|x| only.is_empty() || only.iter().any(|a| a == x.0)) {
        std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(n, &s)).unwrap().join().unwrap();
    }
}
