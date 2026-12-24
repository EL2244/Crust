use key_proof::{
    field::*, forge::*, format::*, hash::*, joint::*, keccak::*, prove::*, sha256::*, signer::*, text::*, verify::*,
};

const ID: Account = Account { shared: false, alg: 1, label: [0; 4] };
const F: Word = [3; 4];

fn input(i: u64) -> Input {
    Input { alpha: [i, 1, 0, 0], omega: [i, 2, 0, 0], f: F, code: [4; 4], noise: [5; 4] }
}

fn standard() -> Format {
    Format::new(Chain::TEST, Shape::STANDARD)
}

fn honest(fmt: &Format, i: u64) -> Parsed {
    let (u, p) = sign(fmt, &[i; 4], &ID, &input(i)).unwrap();
    parse(fmt, &F, &u, &p).unwrap()
}

#[test]
fn published_hash_values() {
    assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(hex(&shake128(b"", 16)), "7f9c2ba4e88f827d616045507605853e");
    // sample 4 of NIST's examples for KMAC
    let key: Vec<u8> = (0x40..0x60).collect();
    assert!(hex(&kmac256(&key, b"My Tagged Application", &[0, 1, 2, 3], 64))
        .starts_with("20c570c31346f703c9ac36c61c03cb64c3970d0cfc787e9b"));
}

#[test]
fn constants_of_the_lean_model() {
    // pin in RowVerifier/FixedRowKeys.lean
    let fmt = Format::with(Chain::TEST, Shape::STANDARD, 0, 0, 0x201);
    assert_eq!(fmt.id, [0x3f5805450d19a9eb, 0x10c83707f63a1307, 0xf1e16d68d67e6ea9, 0x315bed9d912a01cd]);
    assert_eq!(fmt.joint_id(10), [0x29aa10e1b1703f47, 0xcc4ecf901891f3be, 0x43ea94e7d7276912, 0x5783ff7e2cc217a1]);
    assert_eq!(TAU6 * E(1, 1), E(0, 1));
    assert_eq!((Shape::STANDARD.bytes(), Shape::SHORT.bytes()), (11536, 10876));
}

#[test]
fn honest_proofs_pass_both_verifiers() {
    for shape in [Shape::STANDARD, Shape::SHORT] {
        let fmt = Format::new(Chain::TEST, shape);
        for i in 0..200 {
            let (u, p) = sign(&fmt, &[i; 4], &ID, &input(i)).unwrap();
            assert_eq!(verify(&fmt, &F, &u, &p), Ok(()));
            assert_eq!(u, blind(&fmt.chain, &input(i).alpha, &public(&fmt.chain, &[i; 4], &ID)));
        }
        for (g, lanes) in [(4, Lanes(true, true)), (4, Lanes(false, true)), (10, Lanes(true, false))] {
            let proofs: Vec<_> = (0..g as u64).map(|i| honest(&fmt, i)).collect();
            assert!(Text::new(&fmt, g, lanes).failures(&assignment(&proofs, &advice(&fmt, &proofs).unwrap())).is_empty());
        }
    }
}

#[test]
fn a_run_repeats_only_on_equal_inputs() {
    let fmt = standard();
    let x = input(1);
    let base = sign(&fmt, &[1; 4], &ID, &x).unwrap();
    assert_eq!(base, sign(&fmt, &[1; 4], &ID, &x).unwrap());
    for y in [Input { omega: [9; 4], ..x }, Input { code: [9; 4], ..x }, Input { noise: [9; 4], ..x }] {
        let other = sign(&fmt, &[1; 4], &ID, &y).unwrap();
        assert_eq!(other.0, base.0);
        assert!(other.1.chunks(16).zip(base.1.chunks(16)).all(|(a, b)| a != b));
    }
}

#[test]
fn another_statement_format_or_byte_is_refused() {
    let fmt = standard();
    let (u, p) = sign(&fmt, &[1; 4], &ID, &input(1)).unwrap();
    assert!(verify(&fmt, &[4; 4], &u, &p).is_err() && verify(&fmt, &F, &[4; 4], &p).is_err());
    assert!(verify(&Format::with(Chain::TEST, Shape::STANDARD, 2, 1, 0), &F, &u, &p).is_err());
    assert!(verify(&Format::new(Chain { net: 2, ..Chain::TEST }, Shape::STANDARD), &F, &u, &p).is_err());
    assert_eq!(verify(&fmt, &F, &u, &p[1..]), Err(Refusal::Length));
    for i in 0..p.len() {
        let mut q = p.clone();
        q[i] ^= 1 << (i % 8);
        assert!(verify(&fmt, &F, &u, &q).is_err(), "byte {i}");
    }
}

/// Which of Ver's three tests pass, and which classes of Chk's tests fail with the proof in slot 1 of 4.
fn verdicts(fmt: &Format, text: &Text, u: &Word, p: &[u8]) -> ([bool; 3], Vec<Check>) {
    let bad = parse(fmt, &F, u, p).unwrap();
    let native = [bad.ground, bad.cap_holds(fmt), bad.sum_holds(&fmt.shape)];
    let proofs = vec![honest(fmt, 7), bad, honest(fmt, 8), honest(fmt, 9)];
    let mut failed: Vec<Check> =
        text.failures(&assignment(&proofs, &advice(fmt, &proofs).unwrap())).iter().map(|&i| text.check[i]).collect();
    failed.dedup();
    (native, failed)
}

/// A prover without a witness, or with a changed message, fails one test only. So that test is the one that stops it.
#[test]
fn cheating_provers_fail_one_test() {
    let fmt = standard();
    let text = Text::new(&fmt, 4, Lanes(true, true));
    let (a, mu, omega) = ([[1; 4], [2; 4]], [[5; 4], [6; 4]], [7; 4]);
    let x = fmt.program.trace(&fmt.chain, &a, &[8; 4]);
    let u: Word = x[348..352].try_into().unwrap();
    let sum = ([true, true, false], vec![Check::Sum(1)]);
    // a false word in the trace, or a blinded key that the trace does not give
    for i in (0..352).step_by(7) {
        let mut y = x.clone();
        y[i] ^= 1 << (i % 64);
        assert!(!fmt.program.holds(&y));
        let p = prove_words(&fmt, &y, &F, &mu, &omega).unwrap();
        assert_eq!(verdicts(&fmt, &text, &y[348..352].try_into().unwrap(), &p), sum, "word {i}");
    }
    // one changed element in each message
    let table = Table::new(&fmt, &x, &mu, &omega);
    let last = fmt.shape.messages().len() - 1;
    for j in 0..=last {
        let p = prove_tampered(&fmt, &x, &F, &table, &mut |k, m| {
            m[0] += if k == j { E::ONE } else { E::ZERO };
            false
        })
        .unwrap();
        let cap = ([true, false, true], vec![Check::Cap(1)]);
        assert_eq!(verdicts(&fmt, &text, &u, &p), if j == 0 || j == last { cap } else { sum.clone() }, "message {j}");
    }
    // one message without its ground bits
    for j in 0..=last {
        let p = prove_tampered(&fmt, &x, &F, &table, &mut |k, _| k == j).unwrap();
        assert_eq!(verdicts(&fmt, &text, &u, &p), ([false, true, true], vec![Check::Grinding(1)]), "nonce {j}");
    }
    // pads that are not tied
    for k in [46, 54, 60] {
        let mut t = Table::new(&fmt, &x, &mu, &omega);
        let j = fmt.shape.ns() - 1 - fmt.shape.first_pad() - k;
        t.symbols[j] += E::ONE;
        t.rows[j / fmt.shape.m][fmt.shape.h() + j % fmt.shape.m] += E::ONE;
        assert_eq!(verdicts(&fmt, &text, &u, &prove_tampered(&fmt, &x, &F, &t, &mut |_, _| false).unwrap()), sum, "pad {k}");
    }
    // a committed symbol that differs from the one used in the rounds
    let mut t = Table::new(&fmt, &x, &mu, &omega);
    t.rows[2][fmt.shape.h() + 5] += E::ONE;
    assert_eq!(verdicts(&fmt, &text, &u, &prove_tampered(&fmt, &x, &F, &t, &mut |_, _| false).unwrap()), sum);
}

/// False advice for honest proofs, and forgeries that meet all tests but one.
#[test]
fn false_advice_is_refused() {
    let fmt = standard();
    let text = Text::new(&fmt, 4, Lanes(true, true));
    let proofs: Vec<_> = (0..4).map(|i| honest(&fmt, i)).collect();
    let good = assignment(&proofs, &advice(&fmt, &proofs).unwrap());
    let read = text.ops.iter().filter_map(|o| if let Op::App(Code::Var(i), _) = o { Some(*i as usize) } else { None });
    for i in read.step_by(23) {
        let mut v = good.clone();
        v[i] ^= 1 << (i % 61);
        assert!(!text.failures(&v).is_empty(), "variable {i}");
    }
    for j in 0..fmt.shape.joint_messages().len() {
        let a = advice_tampered(&fmt, &proofs, &mut |coins, _| coins.len() == j).unwrap();
        assert!(text.failures(&assignment(&proofs, &a)).iter().map(|&i| text.check[i]).eq([Check::JointGrinding]));
    }
    for (how, slot) in Forgery::ALL.into_iter().flat_map(|h| (0..4).map(move |s| (h, s))) {
        let v = forge(&fmt, how, &F, &[9; 4], slot as u64, (0..4).map(|i| honest(&fmt, i)).collect(), slot);
        let failed = text.failures(&v);
        assert!(!failed.is_empty() && failed.iter().all(|&i| text.check[i] == how.stopped_by(slot)), "{how:?}");
    }
}
