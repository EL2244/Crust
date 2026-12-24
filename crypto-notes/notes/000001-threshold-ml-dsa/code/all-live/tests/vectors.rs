//! Fixed seeds give fixed keys, messages and signatures.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use all_live::Pieces;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use harness::{Meter, stock};

#[test]
fn runs_repeat() {
    let head = "Runs of examples/demo.rs on the fixed seeds of the harness under the label vectors.\n\
                A transcript is the digest of all messages. Long values but one key and one signature are given by their digests.\n\
                The run of stock 3 of 5 signs under the context \"vectors context\". \
                The two lines with no run give those of narrow 5 of 9 in full.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    // The last run signs under a context.
    for (kind, t, n, ctx) in [
        (Pieces::Narrow, 5, 9, &b""[..]),
        (Pieces::Narrow, 13, 19, b""),
        (Pieces::Stock, 3, 5, b"vectors context"),
    ] {
        let (mut meter, seeds, name) =
            (Meter::new(n).with_transcript(), Seeds::Fixed("vectors"), format!("{kind:?} {t} of {n}"));
        let (g, parties) = demo::keygen(&mut meter, kind, t, n, seeds).unwrap();
        v.digest(&format!("{name}, public key"), g.public_key());
        v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
        let mut sessions = (1..41).map(|k| {
            let fresh = |i| seeds.get("fresh", i, k);
            demo::session_on(&mut meter, &g, &parties, (ctx, b"vectors"), |_| (ctx, &b"vectors"[..]), fresh)
        });
        let sig = sessions.find_map(Result::unwrap).unwrap();
        stock::assert_verifies(g.public_key(), ctx, b"vectors", &sig);
        v.bytes(&format!("{name}, transcript"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
        if n == 9 {
            v.bytes("public key", g.public_key());
            v.bytes("signature", &sig);
        }
    }
    v.finish();
}
