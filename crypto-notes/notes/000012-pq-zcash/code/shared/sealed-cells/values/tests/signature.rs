use sc_values::signature::*;
use sc_values::*;
use sigrows::one_call::{recover::key_from, Ch};

/// Two builds differ in the order in which they try the last nonce, and the random source is stuck.
fn recovered(su: Suite, firmware: [Dg; 2], draw: [Dg; 2], n: u64) -> bool {
    let (k, msg) = (Scheme::Ap.key(su, &[n; 4], b"path", &Z), [7; 4]);
    let build = [Ch::default(), Ch { k: 7, a: 33, b: 12, ..Ch::default() }];
    let s: Vec<_> = (0..2).map(|i| {
        let x = Scheme::Ap.run(su, &k, &msg, &Session { firmware: firmware[i], request: Z, draw: draw[i] }, build[i]);
        assert!(Scheme::Ap.verify(&k.kd, &msg, &x));
        (msg, x)
    }).collect();
    key_from(QUERIES, &k.kd, &s) == Some(k.ask)
}

#[test]
fn a_signer_that_measures_part_of_its_code_gives_up_the_key() {
    for su in [Suite::Sealed, Suite::Standard] {
        for n in 0..10 {
            assert!(recovered(su, [[1; 4]; 2], [Z; 2], n), "one digest for both builds");
            assert!(!recovered(su, [[1; 4], [2; 4]], [Z; 2], n), "all code measured");
            assert!(!recovered(su, [[1; 4]; 2], [Z, [1; 4]], n), "a working source");
        }
    }
}

#[test]
fn signatures_verify_on_their_message_only() {
    let k = Scheme::Ap.key(Suite::Sealed, &[1; 4], b"path", &Z);
    let s = Scheme::Ap.sign(Suite::Sealed, &k, &[2; 4], &Session::default()).unwrap();
    assert_eq!(8 * s.len(), 15_944);
    assert!(Scheme::Ap.verify(&k.kd, &[2; 4], &s) && !Scheme::Ap.verify(&k.kd, &[3; 4], &s));
}
