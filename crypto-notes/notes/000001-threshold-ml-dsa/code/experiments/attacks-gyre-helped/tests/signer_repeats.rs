//! A signer whose nonce comes back takes an old hand-off again (specification, sections 10 and 12). Setting B with three
//! helpers and one lane. The coordinator is corrupt, and so are the signers that a play names. It runs one attempt to
//! its end, with central claims in round 3. After the event it runs rounds 1 and 2 again on the same approved message,
//! with a false reply in round 1. This reply changes the challenge, and two responses on one nonce give s1. All steps
//! are real. A second process on the same key, count, seed and messages is a copy of the first.
#[path = "support/random.rs"]
mod random;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{KEY, key, report};
use attacks_gyre_helped::lock::{APPROVED, less};
use attacks_gyre_helped::run::Rounds;
use attacks_gyre_helped::world::{Keys, copy};
use gyre_helped::extension::F11;
use gyre_helped::field::{mul, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, Request, collect};
use gyre_helped::hash::{Digest, values};
use gyre_helped::key::{M_VALUES, N1, inner, vector};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::Geometry;
use gyre_helped::prepare::Preparer;
use gyre_helped::sign::{Signer, formatted, weight_of};
use gyre_helped::wire::{Abort, Reader};
use mldsa::Poly;
use random::{Opened, central, challenge_of, end, open, record};

/// The seed that a stuck source gives at each draw, and one that differs from it.
const STUCK: [u8; 32] = [1; 32];
const OTHER: [u8; 32] = [2; 32];
/// The count of each signer when it gives the nonce of the hand-off.
const COUNT: u64 = 5;

/// What befalls a signer after the first use.
#[derive(Clone, Copy)]
enum Event {
    /// It is corrupt, and builds its old state again.
    Corrupt,
    /// Its process goes on, and gives one more nonce on this seed.
    GoesOn([u8; 32]),
    /// A new process starts from this stored count. It gives nonces on this seed until its count has passed COUNT, and
    /// one at least.
    Starts(u64, [u8; 32]),
}
use Event::{Corrupt, GoesOn, Starts};

/// The first use: a key at T of N, a batch, its hand-off to the first T holders, two true rounds, and round 3.
fn first_use(t: usize, n: usize) -> (Keys, Handed, Vec<Signer>, Opened) {
    let keys = Keys::generate(&Committee::setting_b(n, t, 3, 1, 1, 1).unwrap(), "signer repeats");
    let (public, task) = (&keys.public, [3; 32]);
    let helper = |a: usize| Preparer::for_key(public, keys.helpers[a].copy(), task, &[4; 32], 1).unwrap();
    let mut helpers: Vec<Preparer> = (0..3).map(helper).collect();
    let mut list: Vec<&mut dyn Rounds> = helpers.iter_mut().map(|h| h as _).collect();
    record(&Geometry::new(3, 1, 1).unwrap(), &mut list, &task).unwrap();
    let rid = helpers[0].rid();
    let mut senders: Vec<_> = helpers.into_iter().map(|h| h.sender(public).unwrap()).collect();
    let mut signers: Vec<_> = keys.holders.iter().map(|k| Signer::resume(copy(public, k), COUNT)).collect();
    let nonces = signers[..t].iter_mut().map(|p| p.nonce(&STUCK).unwrap()).collect();
    let request = Request {
        groups: vec![0],
        signers: (0..t as u32).collect(),
        nonces,
        level: 1,
        senders: vec![0, 1, 2],
    };
    let bytes = request.encode();
    let replies: Vec<_> = senders.iter_mut().map(|s| s.0.hand_off(public, &bytes).unwrap()).collect();
    let handed = collect(public, &rid, &senders[0].1, &bytes, &replies).unwrap();
    (0..t).for_each(|j| assert_eq!(signers[j].take(public, &handed.takes[j]), Ok(1)));
    let mut first = open(public, &handed, (0, 0), &mut signers, &[]).unwrap();
    end(public, &handed, &mut first, &mut signers);
    (keys, handed, signers, first)
}

fn befall(keys: &Keys, signer: &mut Signer, event: Event) {
    let (from, seed) = match event {
        Corrupt => (COUNT, STUCK),
        Starts(from, seed) => (from, seed),
        GoesOn(seed) => return assert!(signer.nonce(&seed).is_ok()),
    };
    *signer = Signer::resume(copy(&keys.public, &keys.holders[signer.me()]), from);
    for _ in from.min(COUNT)..=COUNT {
        signer.nonce(&seed).unwrap();
    }
}

fn play(n: usize, events: &[Event]) -> String {
    let (keys, handed, mut signers, first) = first_use(events.len(), n);
    for (j, &event) in events.iter().enumerate() {
        befall(&keys, &mut signers[j], event);
        if let Err(e) = signers[j].take(&keys.public, &handed.takes[j]) {
            return format!("signer {j} refuses the old hand-off ({e:?})");
        }
    }
    let again = open(&keys.public, &handed, (0, 0), &mut signers, &[1]).unwrap();
    key(keys.public.pk(), &from_two(&first.psi, &first.c_hat, &again.psi, &again.c_hat).unwrap()).into()
}

const REFUSED: &str = "signer 0 refuses the old hand-off (Nonce)";

#[test]
fn an_old_count_and_a_repeated_seed_give_the_key() {
    report("2 of 3, one corrupt, the count lags by one", &play(3, &[Starts(COUNT, STUCK), Corrupt]), KEY);
    report("2 of 3, one corrupt, a disk rolled back by four", &play(3, &[Starts(2, STUCK), Corrupt]), KEY);
    report(
        "3 of 5, two corrupt, a second process on the count",
        &play(5, &[Starts(COUNT, STUCK), Corrupt, Corrupt]),
        KEY,
    );
    report("3 of 5, nobody corrupt, second processes of all", &play(5, &[Starts(COUNT, STUCK); 3]), KEY);
}

#[test]
fn a_true_count_or_another_seed_is_refused() {
    report("2 of 3, a restart on the true count", &play(3, &[Starts(COUNT + 1, STUCK), Corrupt]), REFUSED);
    report("2 of 3, an old count and another seed", &play(3, &[Starts(2, OTHER), Corrupt]), REFUSED);
}

#[test]
fn a_stuck_source_in_one_process() {
    report("2 of 3, one corrupt, one process, stuck source", &play(3, &[GoesOn(STUCK), Corrupt]), REFUSED);
    report("2 of 3, one corrupt, one process, another seed", &play(3, &[GoesOn(OTHER), Corrupt]), REFUSED);
}

/// At 3 of 5, signer 0 is copied and answers alone: on this approved message, with lie added to the reply of round 1
/// and shift to the claims of round 3. The adversary takes off the pads of the corrupt signers and subtracts the old
/// message of each round. In round 2 it divides by the difference of the challenges. In round 3 the judge tests
/// whether the copy's lock has moved by a sum on its lock key and its share of sigma_0 alone.
fn alone(corrupt: &[usize], message: &[u8], lie: u32, shift: u32) -> String {
    let (keys, handed, mut signers, first) = first_use(3, 5);
    let (public, m, s) = (&keys.public, formatted(b"", message).unwrap(), [0, 1, 2]);
    befall(&keys, &mut signers[0], Starts(COUNT, STUCK));
    signers[0].take(public, &handed.takes[0]).unwrap();
    assert_eq!(signers[1].take(public, &handed.takes[1]), Err(Abort::Nonce));
    let bare = |reply: &[u8], chain: &Digest| {
        let mut list = Reader::new(reply).list(1 << 12).unwrap();
        for &j in corrupt {
            let parts: [&[u8]; 4] =
                [&keys.holders[j].holders()[0], &[0; 4], &(j as u32).to_le_bytes(), chain];
            let pad = values(b"gyre-helped/pad", &parts, list.len());
            list.iter_mut().zip(pad).for_each(|(v, p)| *v = sub(*v, p));
        }
        list
    };
    let (mut session, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
    let new1 = bare(&signers[0].round1_among(public, &s, &m, &one).unwrap(), &session.chain());
    let mut e = first.e.clone();
    e[0] ^= lie;
    let two = session.claim_one(&e).unwrap();
    let (new2, c_hat) =
        (bare(&signers[0].round2(public, &two).unwrap(), &session.chain()), challenge_of(&session));
    let three = session.claim_two(public, &central(shift).0, &central(shift).1).unwrap().0;
    let new3 = bare(&signers[0].round3(public, &three).unwrap(), &session.chain());
    let [old1, old2, old3] = [0, 1, 2].map(|r| bare(&first.sent[r][0], &first.chains[r]));
    let (weight, copied) = (weight_of(&s, 0), &keys.holders[0]);
    let right = |w: Vec<u32>| (0..N1).filter(|&c| w[c] == mul(weight, copied.s1()[c])).count();
    let found = from_two(&old2[..N1], &first.c_hat, &new2[..N1], &c_hat).map_or(0, right);
    let sum = |c: &Poly, e: &[u32], (a, b): (Vec<u32>, Vec<u32>)| {
        let keyed = inner(copied.k(), &less(&public.public_part(c), &vector(e, &a, &b)));
        (0..256).fold(keyed, |x, p| x.plus(copied.sigma()[0][p].scale(mul(weight, c[p]))))
    };
    let moved = F11::at(&new3, M_VALUES).minus(F11::at(&old3, M_VALUES));
    let shows = moved == sum(&c_hat, &e, central(shift)).minus(sum(&first.c_hat, &first.e, central(0)));
    let (again, lock) =
        (if new1 == old1 { "repeats" } else { "is new" }, if shows { "a sum" } else { "no sum" });
    format!("round 1 {again}; {found} values of the share; {lock} from the lock")
}

#[test]
fn a_copy_beside_a_good_signer() {
    let nothing = |again| format!("round 1 {again}; 0 values of the share; no sum from the lock");
    report("signer 1 good, a false reply in round 1", &alone(&[2], APPROVED, 1, 0), &nothing("repeats"));
    report("signer 1 good, a second approved message", &alone(&[2], b"another", 0, 0), &nothing("is new"));
    report("signer 1 good, other claims in round 3", &alone(&[2], APPROVED, 0, 16), &nothing("repeats"));
    let share = "round 1 repeats; 1280 values of the share; no sum from the lock";
    report("signer 1 corrupt too, a false reply in round 1", &alone(&[1, 2], APPROVED, 1, 0), share);
}
