//! CheckInner reads bytes from another party. Altered bytes cause no panic, and none is accepted.
use aggregate_prove::api::two_layer::Aggregator;
use aggregate_vectors::{Text, cases, changed, file};
use aggregate_verify::two_layer::open;
use aggregate_verify::{Check, Failure, Id, Message, Refusal};
use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

static PANICKED: AtomicBool = AtomicBool::new(false);

#[test]
fn altered_inner_proofs_are_refused() {
    let aggregator = |list: &str| {
        let id = Id::trusted(&file("two-layer", "id", list)).unwrap();
        let header = open(&file("two-layer", "header", list), &id).unwrap();
        Aggregator::new(&header, std::thread::available_parallelism().unwrap()).unwrap()
    };
    let all = cases("two-layer");
    let honest = |c: &&aggregate_vectors::Json| {
        c.get("verdict").text() == "accept" && c.get("lists").list().is_empty()
    };
    let case = all.get("inner_cases").list().iter().find(honest).unwrap();
    let (text, bytes, own) = (Text::of_case(case), changed("two-layer", "inner", case), aggregator("253"));
    let m = Message::new(&text.ctx, &text.body).unwrap();
    assert!(own.check_inner(&m, &bytes).is_ok());
    // The check catches a panic and refuses, so the hook reports it.
    let before = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        PANICKED.store(true, Relaxed);
        before(info)
    }));
    let with = |f: &dyn Fn(&mut Vec<u8>)| {
        let mut b = bytes.clone();
        f(&mut b);
        b
    };
    let n = bytes.len();
    let mut altered: Vec<_> = (33..n).step_by(n / 300).map(|i| with(&|b| b[i] ^= 1 << (i % 8))).collect();
    for from in [33, 1000, n / 4, n / 2, n - 8] {
        altered.extend([0, 1, 0x80, 0xff].map(|x| with(&|b| b[from..].fill(x))))
    }
    let refused = Refusal::Proof(Failure::Check(Check::InnerProof));
    let verdicts = own.check_inner_all(&m, &altered.iter().map(|b| &b[..]).collect::<Vec<_>>());
    assert!(verdicts.into_iter().all(|v| v.err() == Some(refused)));
    let verdict = |f: &dyn Fn(&mut Vec<u8>)| own.check_inner(&m, &with(f)).err();
    for len in [0, 1, 33, n - 8, n - 1, n + 8] {
        assert_eq!(verdict(&|b| b.resize(len, 0)), Some(Refusal::Length))
    }
    assert_eq!(verdict(&|b| b[0] = 1), Some(Refusal::Bitmap), "a shard with no key");
    assert_eq!(verdict(&|b| b[1..33].fill(0)), Some(Refusal::Bitmap), "no signer");
    assert_eq!(verdict(&|b| b[32] |= 0x80), Some(Refusal::Bitmap), "an index with no key");
    assert_eq!(verdict(&|b| b[1..26].fill(0xff)), Some(Refusal::Bitmap), "more signers than slots");
    assert_eq!(aggregator("256").check_inner(&m, &bytes).err(), Some(refused), "another list");
    assert!(!PANICKED.load(Relaxed))
}
