//! A fault adds a multiple of q to one coefficient of a piece in memory. Responses are formed mod q and stay right, while
//! the squared length in the exponent of Accept passes 2^63 and wraps to a negative value, so that the test always passes.
//! The crate has no test of responses against faults, so nothing stops such a response.
use harness::stock;
use mldsa::Set;
use resets::rime_keys::{description, keygen, seed};
use resets::source;
use rime::parts::{self, Vector};
use rime::{Session, Signer};

const Q: i32 = 8_380_417;
/// The row for 2 of 3: V, L and Z ln M.
const V: u64 = 225_500_000;
const L: u64 = 2;
const LN_MZ: u64 = 30_320_000_000;

/// The exponent of section 9 over the integers.
fn exact(y: &Vector, w: &Vector) -> i128 {
    let dot = |a: &[[i32; 256]], b: &[[i32; 256]]| -> i128 {
        a.as_flattened().iter().zip(b.as_flattened()).map(|(&x, &y)| i128::from(x) * i128::from(y)).sum()
    };
    2 * L as i128 * (dot(y.one(), w.one()) + 8 * dot(y.two(), w.two()))
        + dot(w.one(), w.one())
        + 2 * dot(w.two(), w.two())
        + LN_MZ as i128
}

/// How many of 200 nonces pass Accept, on the share 2 a + b after one coefficient gains m q, and for how many the
/// exponent of the crate differs from the exact one. m is the multiple that a piece gains, times its weight 2 or 1.
fn passes(m: i32) -> (usize, usize) {
    let piece = |name| parts::bounded(65, &source(name, 0, 0), &[0; 64]).0;
    let (a, b, mut sum) = (piece("a"), piece("b"), Vector::zero(65));
    let (one, two) = sum.parts();
    for (out, (x, y)) in
        one.iter_mut().chain(two).zip(a.one().iter().chain(a.two()).zip(b.one().iter().chain(b.two())))
    {
        *out = std::array::from_fn(|j| 2 * x[j] + y[j]);
    }
    let mut share = parts::scaled(65, &sum);
    share.parts().0[0][0] += m * Q;
    let (shape, trials) = (gauss::Shape::new((32 * V, 1), (V, 1), 5, 6), parts::trials(64 * L * L * V));
    let (mut passed, mut wrapped, mut coins) = (0, 0, [0; 64]);
    for k in 0..200 {
        let y = parts::gaussian(65, &shape, &source("key", 0, 0), 2, &source("nonce", 0, k)).0;
        let c = mldsa::sample::challenge(Set::MlDsa65, &source::<48>("hash", 0, k)).map(mldsa::ring::centre);
        let w = parts::times(65, &c, &share);
        let e = parts::exponent(L, LN_MZ, &y, &w, parts::energy(&w));
        parts::coins(&source("key", 0, 0), &source("coin", 0, k), &mut coins);
        passed += usize::from(parts::accept(&trials, e, &coins));
        wrapped += usize::from(i128::from(e) != exact(&y, &w));
    }
    (passed, wrapped)
}

#[test]
fn a_multiple_of_q_wraps_the_exponent() {
    let (passed, wrapped) = passes(0);
    assert!((100..140).contains(&passed) && wrapped == 0);
    // 49 (m q)^2 modulo 2^64 must be 2^63 or more. This first holds for m from 52 to 73, and again for larger m. So
    // 32 q serves on a piece of weight 2, and not on one of weight 1.
    assert_eq!([52, 64, 73, 96, 192, -64].map(passes), [(200, 200); 6]);
    assert_eq!([32, 51].map(passes), [(0, 0); 2]);
    assert_eq!(passes(74), (0, 200));
}

/// Sessions among parties 1 and 2 of 2 of 3. The variant strikes the piece of weight 2 that party 1 carries alone,
/// after its load, and the fault lasts.
#[test]
fn flags_of_whole_sessions() {
    let (d, data) = (description(2, 3, false), keygen(2, 3, false));
    let g = rime::group(&d, &data).unwrap();
    let signers: Vec<_> = (1..=2).map(|i| Signer::recover(&seed(i), &d, &data).unwrap()).collect();
    let mut set = 0;
    for n in 0..4 {
        let (offers, handles): (Vec<_>, Vec<_>) =
            (0..2).map(|m| signers[m].offer(&source("offer", m, n))).unzip();
        let (mut session, asks) =
            Session::begin(&g, 3, &handles, &[source("salt", 0, n), source("salt", 1, n)]).unwrap();
        let (states, replies): (Vec<_>, Vec<_>) = (offers.into_iter().enumerate())
            .map(|(m, o)| signers[m].commit(o, &asks[m], &source("next", m, n)).unwrap())
            .map(|(state, _, reply)| (state, reply))
            .unzip();
        session.committed(&g, &replies).unwrap();
        let asks = session.reveal(b"", b"approved").unwrap();
        let (states, replies): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
            .map(|(m, s)| signers[m].read_reveal(s, &asks[m]).unwrap())
            .enumerate()
            .map(|(m, s)| signers[m].reveal(s, g.gid(), 3, b"", b"approved").unwrap())
            .unzip();
        let asks = session.revealed(&g, &replies).unwrap();
        let replies: Vec<_> =
            states.into_iter().enumerate().map(|(m, s)| signers[m].sign(s, &asks[m]).unwrap()).collect();
        let flags: String = (0..14).map(|k| char::from(b'0' + (replies[0][k / 8] >> (k % 8) & 1))).collect();
        let signature = session.signed(&g, &replies).unwrap().unwrap();
        let verifies = stock::verifies(g.public_key(), b"", b"approved", &signature);
        println!(
            "play: session {n}, flags of party 1 {flags}, commitment hash {:02x?}, stock verifiers accept: {verifies}",
            &signature[..4]
        );
        set += flags.matches('1').count();
        assert!(verifies);
    }
    println!("play: party 1 sets {set} of 56 flags");
    assert!(std::env::var_os("PLAY_REPORT").is_some() || (20..46).contains(&set));
}
