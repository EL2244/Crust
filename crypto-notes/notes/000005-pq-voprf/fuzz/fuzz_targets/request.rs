#![no_main]
use std::sync::OnceLock;
use sylvanite_core::server;
use sylvanite_ct::cpu::{Level, limit};
use sylvanite::{B192, P192T, Server, Suite, V192, V192T};

type Answer = Box<dyn Fn(&[u8], &[u8]) -> Option<Vec<u8>> + Send + Sync>;

fn api<S: Suite>(sk: &[u8]) -> Answer {
    let server = Server::<S>::from_bytes(sk).unwrap();
    Box::new(move |request, tag| server.blind_evaluate(request, tag).ok())
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static API: [OnceLock<Answer>; 4] = [const { OnceLock::new() }; 4];
    let Some((w, b)) = sylvanite_fuzz::pick(data) else { return };
    limit(Level::Base);
    let core = server::blind_evaluate(&w.cx, &w.srv, w.tag, b).ok();
    assert_eq!(core.is_some(), b == w.request);
    // The public API with vector instructions agrees with the baseline.
    limit(Level::V4);
    let i = w.cx.s.id as usize - 2;
    let make = [api::<P192T>, api::<V192>, api::<V192T>, api::<B192>][i];
    assert_eq!(API[i].get_or_init(|| make(&w.sk))(b, w.tag), core);
});
