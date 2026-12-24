use std::time::Instant;
use sylvanite_core::params_ctx::{Ctx, Error};
use sylvanite_core::params::Suite;
use sylvanite_core::params::{DIGEST_BYTES, HW};
use sylvanite_core::{client, keygen, server, suites};

fn round_trip(s: &Suite) {
    let cx = Ctx::new(s);
    let t = Instant::now();
    let (pk, sk) = keygen::generate(&cx, &[s.id as u64; HW]).unwrap();
    let t_gen = t.elapsed();
    let t = Instant::now();
    let key = keygen::validate(&cx, &pk).unwrap();
    let t_val = t.elapsed();
    let srv = server::load_sk(&cx, &sk).unwrap();
    assert_eq!(key.kid, srv.key.kid);
    assert_eq!(keygen::load_short(&cx, &keygen::shorten(&cx, &pk).unwrap()).unwrap().kid, key.kid);
    let ek = server::load_ek(&cx, &server::put_ek(&cx, &srv.ek)).unwrap();
    let info: &[u8] = if s.tau == 2 { b"tag" } else { b"" };
    for run in 0..3u64 {
        let inputs: Vec<Vec<u8>> = (0..s.n_main).map(|i| vec![i as u8, run as u8]).collect();
        let t = Instant::now();
        let (req, st) = client::blind(&cx, &key, info, inputs.clone(), &[run; HW]).unwrap();
        let t_bl = t.elapsed();
        let t = Instant::now();
        let resp = server::blind_evaluate(&cx, &srv, info, &req).unwrap();
        let t_ev = t.elapsed();
        let t = Instant::now();
        let out = client::finalize(&cx, &st, &resp).unwrap();
        let t_fi = t.elapsed();
        for i in 0..s.n_main {
            assert_eq!(out[i], server::evaluate(&cx, &ek, info, &inputs[i]).unwrap());
        }
        println!(
            "suite {} pk {} (attempt {}) req {} resp {} | gen {t_gen:?} validate {t_val:?} blind {t_bl:?} eval {t_ev:?} fin {t_fi:?}",
            s.id, pk.len(), sk[2 + DIGEST_BYTES], req.len(), resp.len()
        );
        let mut bad = req.clone();
        bad[7] ^= 1;
        assert_eq!(server::blind_evaluate(&cx, &srv, info, &bad), Err(Error::InvalidRequest));
        assert_eq!(server::blind_evaluate(&cx, &srv, b"other", &req), Err(Error::InvalidRequest));
    }
}

#[test]
fn p192t() {
    round_trip(&suites::P192T)
}
#[test]
fn v192() {
    round_trip(&suites::V192)
}
#[test]
fn v192t() {
    round_trip(&suites::V192T)
}
#[test]
fn b192() {
    round_trip(&suites::B192)
}
