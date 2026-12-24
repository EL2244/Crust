//! Compares the code's constants and lengths with params/suites.json and the vectors.
use serde_json::{Value, json};
use sylvanite_core::params::{self, Ladder, MAX_LADDER, Suite};
use sylvanite_core::{params_prf, scheme, sizes, suites};

fn read(file: &str) -> String {
    std::fs::read_to_string(format!("{}/../../{file}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn each(f: impl Fn(&Suite, &Value, &Value)) {
    let all: Value = serde_json::from_str(&read("params/suites.json")).unwrap();
    let listed = all["suites"].as_array().unwrap();
    assert_eq!(listed.len(), 4);
    for j in listed {
        let id = scheme::code_of(j["name"].as_str().unwrap().as_bytes()).unwrap();
        f(&suites::suite(id).unwrap(), j, &all);
    }
}

/// Large numbers are strings in the file.
fn number(v: &Value) -> u128 {
    v.as_str().map_or_else(|| v.as_u64().unwrap() as u128, |s| s.parse().unwrap())
}

macro_rules! same {
    ($x:expr, $j:expr, $($field:ident),*) => { $(assert_eq!($x.$field as u128, number(&$j[stringify!($field)]), stringify!($field));)* };
}

fn ladder(l: &Ladder, j: &Value) {
    assert_eq!(json!(l.steps[..l.len]), j["steps"]);
    assert_eq!(l.steps[l.len..], [(0, 0); MAX_LADDER][l.len..]);
}

/// The listed entries come first; the rest are zero.
fn padded<T: Copy + Into<i64>>(x: &[T], j: &Value) {
    let mut want: Vec<i64> = j.as_array().unwrap().iter().map(|v| v.as_i64().unwrap()).collect();
    want.resize(x.len(), 0);
    assert_eq!(x.iter().map(|&v| v.into()).collect::<Vec<i64>>(), want);
}

#[test]
fn suites() {
    each(|s, j, all| {
        same!(s, j, id, mode, deg, n, d, s, m, tau, cts, slots, n_main, reps, fold, q, qb, e, beta, du, dv, weight, j1, j2);
        same!(s, j, t1_sq, t2_sq, zb1, zb2, b_sq, w_sq, lc_sq, fh_sq, kappa_beta);
        assert_eq!(s.prim as u128, number(&j["gen"]));
        assert_eq!(hex::encode(s.pd.map(u64::to_le_bytes).as_flattened()), j["pd"]);
        padded(&s.t, &all["field"]["rings"][s.d.to_string()]["t"]);
        for (l, name) in [(&s.lad_r, "lad_r"), (&s.lad_w, "lad_w"), (&s.lad_y1, "lad_y1"), (&s.lad_y2, "lad_y2"), (&s.lad_beta, "lad_beta")] {
            ladder(l, &j[name]);
        }
        same!(s.client, j["client"], log_d, k, rows, mu, ell, eta, grind);
        same!(s.pk, j["pk"], log_d, k, rows, ell, eta, rho, grind, jg, tg2, zbg);
        ladder(&s.pk.lad_g, &j["pk"]["lad_g"]);
        for (g, j) in s.pk.groups.iter().zip(j["pk"]["groups"].as_array().unwrap()) {
            same!(g, j, first, count, f2, fb, nb);
            assert_eq!(g.spectral, j["spectral"]);
            padded(&g.bd, &j["bd"]);
        }
        padded(&suites::COS_T, &all["cos_t"]);
        let modes = [params::MODE_PLAIN, params::MODE_VERIFIABLE, params::MODE_BATCH];
        assert_eq!(s.mode, modes[(s.slots > s.n_main) as usize + (s.reps > 0) as usize]);
    });
}

fn decimal(words: &[u64]) -> String {
    let (mut w, mut digits) = (words.to_vec(), Vec::new());
    while w.iter().any(|&x| x != 0) {
        let rest = w.iter_mut().rev().fold(0u128, |rest, x| {
            let v = rest << 64 | *x as u128;
            *x = (v / 10) as u64;
            v % 10
        });
        digits.push(b'0' + rest as u8);
    }
    digits.iter().rev().map(|&d| d as char).collect()
}

#[test]
fn field() {
    each(|_, _, all| {
        let f = &all["field"];
        assert_eq!([&params_prf::PRF_P[..], &params_prf::PRF_G, &params_prf::PRF_L].map(decimal), [&f["p"], &f["g"], &f["l"]].map(|v| v.as_str().unwrap()));
        assert_eq!([params_prf::Y0_256, params_prf::Y0_64].map(|y| decimal(&y)), ["256", "64"].map(|d| f["rings"][d]["y0"].as_str().unwrap()));
        assert_eq!([params::HW, params::FP_WORDS, params::FP_BYTES].map(|x| x as u128), [&all["digest_words"], &all["wide_words"], &f["p_bytes"]].map(number));
    });
}

/// The most siblings that l leaves of a tree of this depth can need.
fn siblings(l: usize, depth: usize) -> usize {
    let c = l.next_power_of_two();
    l * (depth - c.ilog2() as usize) + c - l
}

#[test]
fn lengths() {
    each(|s, j, _| {
        let (size, digest) = (|name: &str| number(&j["sizes"][name]) as usize, params::DIGEST_BYTES);
        let least = size("request_max") - digest * siblings(s.client.ell, s.client.log_d);
        assert_eq!([sizes::min_request(s), sizes::max_request(s)], [least, least + digest * s.client.ell * s.client.log_d]);
        let least = 2 + size("pk") + size("pi_pk_max") - digest * siblings(s.pk.ell, s.pk.log_d);
        assert_eq!([sizes::min_public_key(s), sizes::max_public_key(s)], [least, least + digest * s.pk.ell * s.pk.log_d]);
        assert_eq!(sizes::short_key(s), 2 + size("pk") + digest);
        assert_eq!(sizes::response(s), size("response"));
    });
}

#[test]
fn lengths_of_encodings() {
    each(|s, j, _| {
        let v: Value = serde_json::from_str(&read(&format!("vectors/{}.json", j["name"].as_str().unwrap()))).unwrap();
        let bytes = |v: &Value| v.as_str().unwrap().len() / 2;
        assert_eq!([bytes(&v["key"]["sk"]), bytes(&v["key"]["ek"])], [params::SK_BYTES, sizes::evaluation_key(s)]);
        // Full digests come after the fixed part.
        let fits = |v: &Value, least: usize, most: usize| {
            let n = number(&v["len"]) as usize;
            assert!(least <= n && n <= most && (n - least) % params::DIGEST_BYTES == 0);
        };
        fits(&v["key"]["pk"], sizes::min_public_key(s), sizes::max_public_key(s));
        for x in v["sessions"].as_array().unwrap() {
            fits(&x["request"], sizes::min_request(s), sizes::max_request(s));
            assert_eq!(bytes(&x["response"]), sizes::response(s));
        }
    });
}
