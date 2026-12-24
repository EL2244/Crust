use super::sc::params::Suite;
use super::sc::params::HW;
use super::sc::params_ctx::Ctx;
use super::sc::suites::{B192, P192T, V192, V192T};
use super::sc::{client, keygen, server};
use crate::Case;

type Run = Box<dyn FnMut() -> u64>;

fn sum(b: &[u8]) -> u64 {
    b.iter().fold(0, |h: u64, &x| h.rotate_left(7) ^ x as u64)
}

/// One step of a session: 0 validate, 1 blind, 2 blind_evaluate, 3 finalize, 4 evaluate, 5 load a short key.
fn step(s: &Suite, which: u8) -> Run {
    let cx = Ctx::new(s);
    let (pk, sk) = keygen::generate(&cx, &[1; HW]).ok().unwrap();
    let (key, srv) = (keygen::validate(&cx, &pk).ok().unwrap(), server::load_sk(&cx, &sk).ok().unwrap());
    let tag: &[u8] = if s.tau == 2 { b"tag" } else { b"" };
    let inputs = vec![b"input".to_vec(); s.n_main];
    let (request, st) = client::blind(&cx, &key, tag, inputs.clone(), &[2; HW]).ok().unwrap();
    let response = server::blind_evaluate(&cx, &srv, tag, &request).ok().unwrap();
    let short = keygen::shorten(&cx, &pk).ok().unwrap();
    Box::new(move || match which {
        0 => keygen::validate(&cx, &pk).ok().unwrap().kid[0],
        1 => sum(&client::blind(&cx, &key, tag, inputs.clone(), &[2; HW]).ok().unwrap().0),
        2 => sum(&server::blind_evaluate(&cx, &srv, tag, &request).ok().unwrap()),
        3 => client::finalize(&cx, &st, &response).ok().unwrap()[0][0],
        4 => server::evaluate(&cx, &srv.ek, tag, b"input").ok().unwrap()[0],
        _ => keygen::load_short(&Ctx::new(&cx.s), &short).ok().unwrap().kid[0],
    })
}

macro_rules! cases {
    ($($s:ident),*) => {&[$(
        (concat!("protocol ", stringify!($s), " validate"), || step(&$s, 0)),
        (concat!("protocol ", stringify!($s), " blind"), || step(&$s, 1)),
        (concat!("protocol ", stringify!($s), " blind_evaluate"), || step(&$s, 2)),
        (concat!("protocol ", stringify!($s), " finalize"), || step(&$s, 3)),
        (concat!("protocol ", stringify!($s), " evaluate"), || step(&$s, 4)),
        (concat!("protocol ", stringify!($s), " load_short"), || step(&$s, 5)),
    )*]};
}

pub const CASES: &[Case] = cases!(P192T, V192, V192T, B192);
