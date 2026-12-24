//! vectors/edge.json: branches that SHAKE256 and the real bounds do not reach (vectors/README.md).
//! Cases without oracle rules run on the core at each level of vector instructions. All cases run on a copy of the
//! core's source in which only the module keccak is replaced, by one that applies the rules.
extern crate alloc;

#[path = "../../core/src/lib.rs"]
#[allow(unused_attributes, unused_imports, dead_code)]
mod copy;
use sylvanite_core::params::HW;
use copy::*;

use serde_json::Value;
use sha2::{Digest, Sha256};

/// Takes the place of the core's module in the copy.
mod keccak {
    use crate::copy::keccak as real;
    use crate::HW;
    pub use real::*;

    pub enum Rule {
        /// The padded input block and the first words of the output.
        Hash([u64; 17], Vec<u64>),
        Stream { tag: u64, seed: Option<Vec<u64>>, sid: Option<u64>, from: u64, to: u64, period: u64, words: Option<Vec<u64>> },
    }

    thread_local!(pub static RULES: std::cell::RefCell<Vec<Rule>> = const { std::cell::RefCell::new(Vec::new()) });

    /// The output words that the rules fix for the state s before the permutation.
    fn fixed(rules: &[Rule], s: &[u64; 25]) -> [Option<u64>; 17] {
        let mut out = [None; 17];
        if s[17..] != [0; 8] {
            return out;
        }
        let stream = s[HW + 3] == 0x1f && s[HW + 4..16].iter().all(|&x| x == 0) && s[16] == 0x80 << 56;
        for r in rules {
            match r {
                Rule::Hash(m, w) if s[..17] == *m => w.iter().enumerate().for_each(|(i, &x)| out[i] = Some(x)),
                Rule::Stream { tag, seed, sid, from, to, period, words }
                    if stream && s[0] == *tag && sid.is_none_or(|x| x == s[HW + 1]) && seed.as_ref().is_none_or(|x| x[..] == s[1..=HW]) =>
                {
                    for (o, i) in out.iter_mut().zip(17 * s[HW + 2]..).filter(|(_, i)| from <= i && i < to) {
                        match words {
                            None => *o = None,
                            Some(w) if *period == 1 => *o = Some(w[0]),
                            Some(w) => *o = w.get(((i - from) % period) as usize).copied().or(*o),
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    pub fn f1600(a: &mut [u64; 25]) {
        let f = RULES.with_borrow(|r| fixed(r, a));
        real::f1600(a);
        (0..17).for_each(|i| a[i] = f[i].unwrap_or(a[i]));
    }

    pub fn f1600x4(a: &mut [X4; 25]) {
        let f: [_; 4] = RULES.with_borrow(|r| core::array::from_fn(|l| fixed(r, &a.map(|x| x[l]))));
        if f.as_flattened().contains(&None) {
            real::f1600x4(a);
        }
        (0..68).for_each(|i| a[i / 4][i % 4] = f[i % 4][i / 4].unwrap_or(a[i / 4][i % 4]));
    }
}

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors");

fn load(name: &str) -> Value {
    serde_json::from_slice(&std::fs::read(format!("{DIR}/{name}.json")).unwrap()).unwrap()
}
fn list(v: &Value) -> &Vec<Value> {
    v.as_array().unwrap()
}
fn bytes(v: &Value) -> Vec<u8> {
    match v.as_str() {
        Some(s) => hex::decode(s).unwrap(),
        None => vec![bytes(&v["byte"])[0]; v["len"].as_u64().unwrap() as usize],
    }
}
fn words(v: &Value) -> Vec<u64> {
    pack::bytes_to_words(&bytes(v)).unwrap()
}
fn digest(v: &Value) -> [u64; HW] {
    words(v).try_into().unwrap()
}
fn blob(b: &[u8]) -> Value {
    serde_json::json!({"len": b.len(), "sha256": hex::encode(Sha256::digest(b))})
}
fn flat(d: &[[u64; HW]]) -> Vec<u8> {
    d.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn mutate(mut b: Vec<u8>, c: &Value) -> Vec<u8> {
    if let Some(o) = c["offset"].as_u64() {
        bytes(&c["xor"]).iter().enumerate().for_each(|(i, x)| b[o as usize + i] ^= x);
    }
    b
}

fn rule(r: &Value) -> keccak::Rule {
    if r["hash"].is_string() {
        let mut m = bytes(&r["hash"]);
        m.push(0x1f);
        m.resize(136, 0);
        m[135] |= 0x80;
        return keccak::Rule::Hash(pack::bytes_to_words(&m).unwrap().try_into().unwrap(), words(&r["out"]));
    }
    let w = r["words"].is_string().then(|| words(&r["words"]));
    keccak::Rule::Stream {
        tag: words(&r["tag"])[0],
        seed: r["seed"].is_string().then(|| words(&r["seed"])),
        sid: r["sid"].as_str().map(|x| x.parse().unwrap()),
        from: r["from"].as_u64().unwrap(),
        to: r["to"].as_u64().unwrap_or(u64::MAX),
        period: r["period"].as_u64().unwrap_or(w.as_ref().map_or(1, |w| w.len() as u64)),
        words: w,
    }
}

/// The runner for the core or its copy.
macro_rules! runner {
    ($name:ident, $($core:ident)::+) => {
        mod $name {
            use super::{DIR, Value, blob, bytes, digest, flat, list, load, mutate};
            use serde_json::json;
            use $($core)::+::params_ctx::{Ctx, Error};
            use $($core)::+::{api, client, keygen, params::Suite, phash, server, server_check, suites};

            pub fn suite(name: &str, over: &Value) -> Suite {
                let all = [("P192T", suites::P192T), ("V192", suites::V192), ("V192T", suites::V192T), ("B192", suites::B192)];
                let mut s = all.into_iter().find(|x| x.0 == name).unwrap().1;
                for (k, x) in over.as_object().into_iter().flatten() {
                    let x: u128 = x.as_str().unwrap().parse().unwrap();
                    let at = |i: &str| i.parse::<usize>().unwrap();
                    match k.split('.').collect::<Vec<_>>()[..] {
                        ["t1_sq"] => s.t1_sq = x,
                        ["t2_sq"] => s.t2_sq = x,
                        ["b_sq"] => s.b_sq = x,
                        ["w_sq"] => s.w_sq = x,
                        ["lc_sq"] => s.lc_sq = x,
                        ["fh_sq"] => s.fh_sq = x.try_into().unwrap(),
                        ["pk", "tg2"] => s.pk.tg2 = x,
                        ["pk", "groups", g, "f2"] => s.pk.groups[at(g)].f2 = x.try_into().unwrap(),
                        ["pk", "groups", g, "bd", c] => s.pk.groups[at(g)].bd[at(c)] = x.try_into().unwrap(),
                        _ => panic!("{k}"),
                    }
                }
                s
            }

            fn error(e: Error) -> Value {
                json!(match e {
                    Error::Deserialize => "DeserializeError",
                    Error::InvalidKey => "InvalidKey",
                    Error::InvalidInput => "InvalidInput",
                    Error::InvalidRequest => "InvalidRequest",
                    Error::Verify => "VerifyError",
                    Error::Blind => "BlindError",
                    Error::KeyGen => "KeyGenError",
                })
            }

            fn blind(cx: &Ctx, key: &keygen::Key, c: &Value) -> Result<(Vec<u8>, client::State), Error> {
                client::blind(cx, key, &bytes(&c["tag"]), list(&c["inputs"]).iter().map(bytes).collect(), &digest(&c["rnd"]))
            }

            /// The suite's key and session 0, made without overrides.
            pub struct Base {
                pk: Vec<u8>,
                sk: server::ServerKey,
                request: Vec<u8>,
                state: client::State,
            }

            pub fn base(name: &str) -> Base {
                let (v, cx) = (load(name), Ctx::new(&suite(name, &Value::Null)));
                let (pk, sk) = keygen::generate(&cx, &digest(&v["key"]["seed"])).unwrap();
                let sk = server::load_sk(&cx, &sk).unwrap();
                let (request, state) = blind(&cx, &sk.key, &v["sessions"][0]).unwrap();
                Base { pk, sk, request, state }
            }

            fn result(b: &Base, c: &Value) -> Result<Value, Error> {
                let cx = &Ctx::new(&suite(c["suite"].as_str().unwrap(), &c["params"]));
                let kid = |k: &[u64; super::HW]| json!({"kid": hex::encode(flat(&[*k]))});
                Ok(match c["op"].as_str().unwrap() {
                    "session" => {
                        let (request, state) = blind(cx, &b.sk.key, c)?;
                        let response = server::blind_evaluate(cx, &b.sk, &bytes(&c["tag"]), &request).unwrap();
                        let mut out = json!({"request": blob(&request), "response": blob(&response)});
                        match client::finalize(cx, &state, &response) {
                            Ok(x) => out["outputs"] = blob(&flat(&x)),
                            Err(e) => out["finalize_error"] = error(e),
                        }
                        out
                    }
                    "blind_evaluate" => {
                        let request = c["file"].as_str().map_or_else(|| b.request.clone(), |f| std::fs::read(format!("{DIR}/{f}")).unwrap());
                        json!({"response": blob(&server::blind_evaluate(cx, &b.sk, &bytes(&c["tag"]), &mutate(request, c))?)})
                    }
                    "finalize" => json!({"outputs": blob(&flat(&client::finalize(cx, &b.state, &bytes(&c["response"]))?))}),
                    "evaluate" => {
                        let given = if c["ek"].is_string() { Some(server::load_ek(cx, &bytes(&c["ek"]))?) } else { None };
                        let out = server::evaluate(cx, given.as_ref().unwrap_or(&b.sk.ek), &bytes(&c["tag"]), &bytes(&c["input"]))?;
                        json!({"output": hex::encode(flat(&[out]))})
                    }
                    "verify" => json!({"valid": server_check::verify(cx, &b.sk.ek, &bytes(&c["tag"]), &bytes(&c["input"]), &bytes(&c["output"]))}),
                    "derive" => match api::derive_seed(cx.s.id, &bytes(&c["master"]), &bytes(&c["label"])) {
                        Ok(seed) => json!({"seed": hex::encode(seed)}),
                        Err(e) => json!({"error": format!("{e:?}")}),
                    },
                    "load_short" => {
                        let mut short = mutate(keygen::shorten(cx, &b.pk)?, c);
                        short.resize(short.len().wrapping_add_signed(c["grow"].as_i64().unwrap_or(0) as isize), 0);
                        let trusted = api::parse_ref(&[vec![cx.s.id], bytes(&c["kid"])].concat()).unwrap();
                        match api::PublicKey::from_short(cx.s.id, &short, &trusted) {
                            Ok(key) => json!({"kid": hex::encode(&key.key_ref()[1..])}),
                            Err(e) => json!({"error": format!("{e:?}")}),
                        }
                    }
                    "tag_lift" => json!({"h": hex::encode(phash::tweak(cx, &b.sk.key.kid, &bytes(&c["tag"]))?.enc)}),
                    "keygen" => {
                        let (pk, sk) = keygen::generate(cx, &digest(&c["seed"]))?;
                        assert_eq!(keygen::validate(cx, &pk).unwrap().kid, server::load_sk(cx, &sk).unwrap().key.kid);
                        json!({"pk": blob(&pk), "sk": hex::encode(sk)})
                    }
                    "validate" => kid(&keygen::validate(cx, &mutate(b.pk.clone(), c))?.kid),
                    "load_sk" => kid(&server::load_sk(cx, &bytes(&c["sk"]))?.key.kid),
                    op => panic!("{op}"),
                })
            }

            pub fn check(b: &Base, c: &Value) {
                let got = result(b, c).unwrap_or_else(|e| json!({"error": error(e)}));
                let mut want = c["expect"].clone();
                want.as_object_mut().unwrap().retain(|k, _| !["why", "restarts", "try", "only_failure"].contains(&&k[..]));
                assert_eq!(got, want, "{}: {} {}: {}", stringify!($name), c["suite"], c["op"], c["name"]);
            }
        }
    };
}
runner!(programmed, crate::copy);
runner!(shipped, sylvanite_core);

fn cases(name: &str, slow: bool) -> Vec<Value> {
    let all = load("edge")["cases"].take();
    let some: Vec<_> = list(&all).iter().filter(|c| c["suite"] == name && (c["slow"] == true) == slow).cloned().collect();
    assert!(!some.is_empty());
    some
}

fn with_oracle(name: &str, slow: bool) {
    let b = programmed::base(name);
    for c in cases(name, slow) {
        keccak::RULES.set(c["oracle"].as_array().into_iter().flatten().map(rule).collect());
        programmed::check(&b, &c);
    }
}

use sylvanite_ct::cpu::{Level, limit};

fn without_oracle(name: &str) {
    let plain: Vec<_> = cases(name, false).into_iter().filter(|c| c["oracle"].is_null()).collect();
    assert!(!plain.is_empty());
    // The limit holds for the process, so these tests take turns.
    static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _turn = TURN.lock();
    for level in [Level::Base, Level::V3, Level::V4] {
        limit(level);
        let b = shipped::base(name);
        plain.iter().for_each(|c| shipped::check(&b, c));
    }
}

macro_rules! suites {
    ($($f:ident $name:literal)*) => {$(
        mod $f {
            #[test] fn oracle() { super::with_oracle($name, false) }
            #[test] fn shipped() { super::without_oracle($name) }
        }
    )*};
}
suites!(p192t "P192T" v192 "V192" v192t "V192T" b192 "B192");

#[test]
#[ignore = "each case tries 2^32 nonces"]
fn grind_to_the_end() {
    with_oracle("V192", true)
}

#[test]
fn given_words() {
    use sylvanite_core::sample;
    let v = &load("edge")["given_words"];
    let ints = |v: &Value| list(v).iter().map(|x| x.as_i64().unwrap_or_else(|| x.as_str().unwrap().parse().unwrap())).collect::<Vec<_>>();
    for c in list(&v["Shuffle"]) {
        let mut x: Vec<u32> = ints(&c["in"]).iter().map(|&x| x as u32).collect();
        sample::shuffle(&words(&c["words"]), &mut x);
        assert_eq!(x.iter().map(|&x| x as i64).collect::<Vec<_>>(), ints(&c["out"]));
    }
    for c in list(&v["Gauss"]) {
        let s = shipped::suite(c["suite"].as_str().unwrap(), &Value::Null);
        let all = [("lad_r", s.lad_r), ("lad_w", s.lad_w), ("lad_y1", s.lad_y1), ("lad_y2", s.lad_y2), ("lad_beta", s.lad_beta), ("lad_g", s.pk.lad_g)];
        let l = all.into_iter().find(|x| c["ladder"] == x.0).unwrap().1;
        let (mut w, mut out) = (vec![words(&c["pool_word"])[0]; 32], [0; 3]);
        w.resize(sample::gauss_words(&l.steps[..l.len], 3), words(&c["later_words"])[0]);
        sample::gauss(&l.steps[..l.len], &w, &mut out);
        assert_eq!(out[..], ints(&c["out"]), "{c}");
    }
    for c in list(&v["Coset"]) {
        let s = shipped::suite(c["suite"].as_str().unwrap(), &Value::Null);
        let centres: Vec<u128> = list(&c["c"]).iter().map(|x| u128::from_str_radix(x.as_str().unwrap(), 16).unwrap()).collect();
        let mut out = vec![0; centres.len()];
        sample::coset(&s.lad_beta.steps[..s.lad_beta.len], s.kappa_beta, &centres, &words(&c["words"]), &mut out);
        assert_eq!(out, ints(&c["out"]), "{c}");
    }
}
