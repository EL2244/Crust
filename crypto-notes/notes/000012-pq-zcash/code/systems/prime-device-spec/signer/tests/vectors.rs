use prime_signer::*;
use std::process::Command;

const LEDGER: &[u8; 32] = b"test chain                      ";

/// Compiles signer.c, and compares keys and signatures.
#[test]
fn agrees_with_the_c_signer() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../signing/recursive-hash-signer/signer.c");
    let program = concat!(env!("CARGO_TARGET_TMPDIR"), "/signer");
    assert!(Command::new("gcc").args(["-O2", "-w", "-o", program, source]).status().unwrap().success());
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let word = |w: &Word| hex(&w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    let params = Params::full(LEDGER);
    for i in 0..8 {
        let (seed, m) = ([i, 1, 2, u64::MAX - i], [3, 4, i, 5]);
        let key = Key::new(&params, &seed);
        let bytes = key.sign(&m).unwrap().to_bytes();
        let out = Command::new(program).args(["vector", &word(&seed), &word(&m)]).output().unwrap().stdout;
        assert_eq!(String::from_utf8(out).unwrap(), format!("{}\n{}\n", word(&key.public), hex(&bytes)));
        assert_eq!((bytes.len(), count_calls(|| verify(&params, &key.public, &m, &bytes))), (29436, (true, 1663)));
    }
}

#[test]
fn refuses_changes() {
    let params = Params::new(LEDGER, 21, 23, (4, 8), 4, &[3, 3, 3]);
    let key = Key::new(&params, &[1, 2, 3, 4]);
    let bytes = key.sign(&[5; 4]).unwrap().to_bytes();
    assert!(verify(&params, &key.public, &[5; 4], &bytes));
    assert!(!verify(&params, &key.public, &[6; 4], &bytes));
    for bit in (0..8 * bytes.len()).step_by(7) {
        let mut changed = bytes.clone();
        changed[bit / 8] ^= 1 << (bit % 8);
        assert!(!verify(&params, &key.public, &[5; 4], &changed));
    }
}

#[test]
fn hedged_counters_double_every_layer_and_a_hedged_randomizer_none() {
    let params = Params::full(LEDGER);
    let key = Key::new(&params, &[1, 2, 3, 4]);
    let m = [7; 4];
    let plain = key.sign(&m).unwrap();
    let counters = key.sign_hedged(&m, &Hedge { first_counter: 1 << 30, ..Default::default() }).unwrap();
    assert_eq!(graft::doubled(&params, (&m, &plain), (&m, &counters)).len(), 12);
    for r in 1..40 {
        let other = key.sign_hedged(&m, &Hedge { randomizer: [r, 0, 0], ..Default::default() }).unwrap();
        assert!(graft::doubled(&params, (&m, &plain), (&m, &other)).is_empty());
    }
}
