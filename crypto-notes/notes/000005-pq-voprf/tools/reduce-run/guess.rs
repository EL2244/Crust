//! The guess layer between one real server and a toy adversary.
use std::cell::RefCell;
use std::collections::HashMap;
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::server::{blind_evaluate, evaluate, load_sk};
use sylvanite_core::{client, keccak, keygen, server_check, sponge, suites};
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::dummy;
use sylvanite_reduce::guess::{step, GuessPhase};
use sylvanite_reduce::layer::{has, num, reply};
use sylvanite_reduce::table::Block;

thread_local! {
    static RNG: RefCell<([u64; 25], usize)> = const { RefCell::new(([9; 25], 17)) };
    static PUBLIC: RefCell<HashMap<Vec<u8>, Block>> = RefCell::new(HashMap::new());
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
    PUBLIC.with_borrow_mut(|h| *h.entry(b.to_vec()).or_insert(fresh))
}

fn bytes(d: &[u64]) -> Vec<u8> {
    d.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn run(name: &str, s: &Suite) {
    let cx = Ctx::new(s);
    let (pk, sk) = keygen::generate(&cx, &words(HW).try_into().unwrap()).unwrap();
    let key = load_sk(&cx, &sk).unwrap();
    let (mut state, mut passed) = (Some(GuessPhase::Fresh), 0);
    let mut call = |op: u8, msg: Msg| {
        let (mut op, mut msg, mut w) = (op, msg, Vec::new());
        loop {
            let (p, a) = step(s.id, 1, state.take().unwrap(), op, msg, w);
            state = Some(p);
            (op, msg, w) = (0, Vec::new(), Vec::new());
            match a {
                Act::Draw(n, false) => w = words(n),
                Act::Ask(m) => {
                    passed += 1;
                    msg = match m[0][0] {
                        4 => reply(vec![0], Some(pk.clone()), None, false),
                        5 => reply(vec![0], blind_evaluate(&cx, &key, &m[1], &m[2]).ok(), None, false),
                        7 => reply(vec![0], None, None, server_check::verify(&cx, &key.ek, &m[1], &m[2], &m[3])),
                        op => panic!("call {op} went down"),
                    }
                }
                Act::Return(m) => return (m, passed),
                _ => panic!("an action that the layer does not have"),
            }
        }
    };
    let challenge = reply(vec![0], Some(pk.clone()), Some(dummy::reference(&cx, &key.key.kid)), false);
    assert!(call(0, challenge.clone()).0.is_empty());
    assert!(!has(&call(4, vec![num(1)]).0, 0), "no key yet");
    let k0 = call(2, vec![num(3), b"a".to_vec()]).0;
    assert_eq!(call(2, vec![num(3), b"b".to_vec()]).0, challenge);
    assert!(!has(&call(2, vec![num(3), b"a".to_vec()]).0, 0), "a label is used once");
    assert!(has(&call(2, vec![]).0, 1) && !has(&call(3, vec![num(2)]).0, 0) && has(&call(3, vec![num(3)]).0, 0));
    assert!(!has(&call(3, vec![num(1)]).0, 0), "the challenge key cannot be corrupted");
    let t: Vec<u8> = if s.tau == 2 { b"tag".to_vec() } else { vec![] };
    for (i, k) in [&k0, &challenge].into_iter().enumerate() {
        let i = i as u128;
        assert_eq!(call(4, vec![num(i)]).0[2], k[2]);
        let xs: Vec<Vec<u8>> = (0..s.n_main).map(|j| vec![j as u8]).collect();
        let ck = keygen::validate(&cx, &k[2]).unwrap();
        let (req, st) = client::blind(&cx, &ck, &t, xs.clone(), &words(HW).try_into().unwrap()).unwrap();
        let resp = call(5, vec![num(i), t.clone(), req]).0.remove(2);
        let y = bytes(&client::finalize(&cx, &st, &resp).unwrap()[0]);
        assert!(has(&call(7, vec![num(i), t.clone(), xs[0].clone(), y]).0, 3));
        let (r, n) = call(7, vec![num(i), t.clone(), xs[0].clone(), vec![0; DIGEST_BYTES]]);
        assert!(!has(&r, 3) && n == 4 * i);
    }
    let stolen = load_sk(&cx, &call(3, vec![num(0)]).0[2]).unwrap();
    let y = bytes(&evaluate(&cx, &stolen.ek, &t, b"x").unwrap());
    assert!(has(&call(7, vec![num(0), t.clone(), b"x".to_vec(), y.clone()]).0, 3));
    assert_eq!(call(12, vec![b"x".to_vec(), y.clone()]).0, vec![b"x".to_vec(), y]);
    assert!(call(255, vec![]).0.is_empty());
    println!("guess {name}: ok");
}

fn main() {
    sponge::HOOK.set(hook).unwrap();
    let all = [("P192T", &suites::P192T), ("V192", &suites::V192), ("V192T", &suites::V192T), ("B192", &suites::B192)];
    let args: Vec<String> = std::env::args().skip(1).collect();
    for (name, s) in all {
        if args.is_empty() || args.iter().any(|a| a == name) {
            run(name, s);
        }
    }
}
