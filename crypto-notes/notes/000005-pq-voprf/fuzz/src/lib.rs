//! Fixed keys and sessions for the fuzz targets. The first byte of an input picks the suite.
use sylvanite_core::params::HW;
use std::sync::OnceLock;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::{client, server, suites};

pub struct World {
    pub cx: Ctx,
    pub sk: Vec<u8>,
    pub srv: server::ServerKey,
    pub tag: &'static [u8],
    pub request: Vec<u8>,
    pub state: client::State,
    pub response: Vec<u8>,
}

fn world(i: usize) -> World {
    let name = ["P192T", "V192", "V192T", "B192"][i];
    let cx = Ctx::new([&suites::P192T, &suites::V192, &suites::V192T, &suites::B192][i]);
    let text = std::fs::read(format!("{}/../vectors/{name}.json", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let v: serde_json::Value = serde_json::from_slice(&text).unwrap();
    let sk = hex::decode(v["key"]["sk"].as_str().unwrap()).unwrap();
    let srv = server::load_sk(&cx, &sk).unwrap();
    let tag: &[u8] = if cx.s.tau == 2 { b"tag" } else { b"" };
    let (request, state) = client::blind(&cx, &srv.key, tag, vec![vec![1]; cx.s.n_main], &[1; HW]).unwrap();
    let response = server::blind_evaluate(&cx, &srv, tag, &request).unwrap();
    World { cx, sk, srv, tag, request, state, response }
}

pub fn pick(data: &[u8]) -> Option<(&'static World, &[u8])> {
    static ALL: [OnceLock<World>; 4] = [const { OnceLock::new() }; 4];
    let (i, rest) = data.split_first()?;
    let i = *i as usize % 4;
    Some((ALL[i].get_or_init(|| world(i)), rest))
}

/// The constants of a suite, without a key.
pub fn context(data: &[u8]) -> Option<(&'static Ctx, &[u8])> {
    static ALL: OnceLock<[Ctx; 4]> = OnceLock::new();
    let (i, rest) = data.split_first()?;
    Some((&ALL.get_or_init(|| [&suites::P192T, &suites::V192, &suites::V192T, &suites::B192].map(Ctx::new))[*i as usize % 4], rest))
}
