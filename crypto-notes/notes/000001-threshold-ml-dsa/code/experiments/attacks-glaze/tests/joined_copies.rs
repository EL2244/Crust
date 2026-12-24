//! Copies and faults at signers of joined Glaze and of its hardened forms (specs/glaze-joined.md, section 8, and
//! specs/glaze-joined-forms.md, section 3), on the crate at full size.
//! Keys stand under a fixed seed of the matrix, with no test of its file. Pools have 1 to 50 blocks, and no session
//! makes them: a dealer draws their coins, and in all plays but the last puts them where each attempt passes. A copy is
//! a second process on the same key, pool and bytes. The last three plays also run under a change of the crate, which
//! variants/joined-*.toml names.
use attacks_glaze::joined::honest::bound::{self, Desk};
use attacks_glaze::joined::honest::keys::{Listed, quick_in};
use attacks_glaze::joined::honest::run::{self, into_window};
use attacks_glaze::joined::{Deal, Int, P, Q, centred, desk, forges, inverse, power, release, times, values};
use attacks_glaze::report;
use glaze::ring::{adjoint_int, mul_sparse};
use glaze_joined::bound::coordinator::Block;
use glaze_joined::bound::pool::dealt;
use glaze_joined::bound::sign::Signer;
use glaze_joined::coordinator::{self, commit_request};
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::keys::{self, Group, Key};
use glaze_joined::wire::HEAD;
use std::sync::Arc;

const M: &[u8] = b"a message";
const FORM: Form = Form { kind: BOUND, level: 192 };

/// The group and the keys of the first T parties at 5 of 5 (row 207) or 7 of 10 (row 201).
fn keyed(form: Form, row: u8) -> (Arc<Group>, Vec<Key>) {
    if row == 207 {
        return quick_in(form, row, 0, 1);
    }
    let d = Deal::passing(form, row, &[127], 6);
    (d.group(), d.keys(0).expect("keys"))
}

/// Signers of a hardened form on these keys, with coins in the middle of the window, so that each attempt passes.
fn gated((group, keys): (Arc<Group>, Vec<Key>), blocks: usize) -> Desk {
    let (ready, pool) = dealt(&group, &keys, blocks, &[3; 32], &into_window(&group)).expect("a pool");
    Desk { signers: bound::signers(&group, keys, ready), group, pool }
}

fn minus(a: &Int, b: &Int) -> Int {
    std::array::from_fn(|i| a[i] - b[i])
}

/// x / c modulo m, centred, for each polynomial.
fn over(x: &[Int], c: &Int, m: i64) -> Vec<Int> {
    let by = inverse(c, m).expect("a unit");
    x.iter().map(|p| times(p, &by, m).map(|v| centred(v, m))).collect()
}

/// The challenge of attempt 0 of block 0, and the sum of all responses less the nonces of the cheaters, who are all
/// signers but 0 and commit on these bytes.
fn beside_cheaters(form: Form, row: u8, own: u8, theirs: u8) -> (Int, Vec<Int>) {
    let bytes = |i: usize| [if i == 0 { own } else { theirs }; 32];
    let (nonces, c, replies): (Vec<Vec<Int>>, _, Vec<Vec<u8>>) = if form == Form::PLAIN {
        let (g, keys) = keyed(form, row);
        let mut d = desk(&g, keys, 1, "attacks-glaze/copy", true);
        let (pool, request) = (d.pool.clone(), commit_request(&d.pool, 0));
        let committed = d.all(|s| s.commit(&request, &bytes(s.key().id))).expect("cells");
        let nonces = d.signers[1..].iter().map(|s| s.nonce(0, 0).expect("a nonce")).collect();
        let mut block = coordinator::Block::new(&g, &pool, 0, &committed).expect("sums");
        let request = d.reveal(&mut block, M);
        d.score(&mut block, &request);
        let each =
            block.answer_requests(&d.prove(&block.prove_request(0)).expect("proofs")).expect("requests");
        (nonces, block.steer(0), d.all(|s| s.answer(&each[s.key().id])).expect("responses"))
    } else {
        let mut d = gated(keyed(form, row), 1);
        let (g, pool, request) = (d.group.clone(), d.pool.clone(), commit_request(&d.pool.plain, 0));
        let committed = d.all(|i, s| s.commit(&request, &bytes(i))).expect("cells");
        let nonces = d.signers[1..].iter().map(|s| s.plain().nonce(0, 0).expect("a nonce")).collect();
        let mut block = Block::new(&g, &pool, 0, &committed).expect("sums");
        let each = d.reveal(&mut block, M).1;
        d.score(&mut block, &each);
        let proofs = d.prove(&block.prove_requests(0));
        let each = block.answer_requests(&proofs).expect("requests");
        (nonces, block.steer(0), d.all(|i, s| s.answer(&each[i])).expect("responses"))
    };
    let replies: Vec<Vec<Int>> = replies.iter().map(|r| values(r)).collect();
    let sum = |all: &[Vec<Int>], j: usize, i: usize| all.iter().map(|x| x[j][i]).sum::<i64>();
    let left = |j| std::array::from_fn(|i| sum(&replies, j, i) - sum(&nonces, j, i));
    (c.expect("a pick").c, (0..7).map(left).collect())
}

#[test]
fn one_copy_beside_cheaters_answers_twice_on_one_nonce() {
    // One message is approved. The cheaters commit anew beside the copy, so the sum and the challenge change.
    for (name, form, row) in [
        ("plain, 5 of 5", Form::PLAIN, 207),
        ("plain, 7 of 10", Form::PLAIN, 201),
        ("bound, 5 of 5", FORM, 207),
    ] {
        let ((c, z), pk) = (beside_cheaters(form, row, 7, 7), keyed(form, row).0.public.pk.clone());
        for (play, own, expected) in
            [("after Commit", 7, "a forgery"), ("before Commit, on new bytes", 6, "no forgery")]
        {
            let (c2, z2) = beside_cheaters(form, row, own, 5);
            let moved: Vec<Int> = z.iter().zip(&z2).map(|(a, b)| minus(a, b)).collect();
            let outcome =
                if forges(&pk, &over(&moved, &minus(&c, &c2), P)) { "a forgery" } else { "no forgery" };
            report(&format!("{name}, a copy of signer 0 from {play}"), outcome, expected);
        }
    }
}

/// All steps on attempt 0 of block b: the requests to signer 0 after Commit, the replies to Commit and the responses.
struct Run {
    asked: [Vec<u8>; 4],
    committed: Vec<Vec<u8>>,
    responses: Vec<Vec<u8>>,
    c: Int,
    signature: Option<Vec<u8>>,
}

fn run(d: &mut Desk, b: usize, bytes: u8, message: &[u8]) -> Run {
    let (g, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(b, bytes));
    let mut block = Block::new(&g, &pool, b, &committed).expect("sums");
    let score = d.reveal(&mut block, message).1;
    d.score(&mut block, &score);
    let call = block.prove_requests(0);
    let each = block.answer_requests(&d.prove(&call)).expect("requests");
    let responses = d.all(|i, s| s.answer(&each[i])).expect("responses");
    let asked = [block.reveal_request(), score[0].clone(), call[0].clone(), each[0].clone()];
    let (c, signature) = (block.steer(0).expect("a pick").c, block.combine(0, &responses));
    Run { asked, committed, responses, c, signature }
}

#[test]
fn copies_of_all_signers_give_the_key_to_a_reader_of_two_signatures() {
    let set = mldsa::Set::MlDsa87;
    let read = |sig: &[u8]| {
        let (mut z, mut h) = ([[0; 256]; 7], [[false; 256]; 8]);
        assert!(mldsa::encode::sig_decode(set, sig, &mut z, &mut h));
        (mldsa::sample::challenge(set, sig).map(i64::from), z.map(|p| p.map(i64::from)))
    };
    for (play, bytes, expected) in
        [("after Commit", 7, "a forgery"), ("before Commit, on new bytes", 6, "no forgery")]
    {
        let (mut d, mut copy) = (gated(keyed(FORM, 207), 3), gated(keyed(FORM, 207), 3));
        let both = |b| run(&mut d, b, 7, M).signature.zip(run(&mut copy, b, bytes, b"another").signature);
        let (one, two) = (0..3).find_map(both).expect("two signatures");
        let ((c, z), (c2, z2)) = (read(&one), read(&two));
        let moved: Vec<Int> = z.iter().zip(&z2).map(|(a, b)| minus(a, b)).collect();
        let won = forges(&d.group.public.pk, &over(&moved, &minus(&c, &c2), Q));
        report(
            &format!("bound, 5 of 5, copies of all from {play}"),
            if won { "a forgery" } else { "no forgery" },
            expected,
        );
    }
}

/// The response of a copy of signer 0 after its Commit, on the requests and gates of the true run.
fn answer(copy: &mut Signer, r: &Run) -> Vec<Int> {
    bound::reveal(copy, &r.asked[0], M).expect("a seed");
    copy.score(&r.asked[1]).expect("scores");
    copy.prove(&r.asked[2]).expect("a proof");
    values(&copy.answer(&r.asked[3]).expect("a response"))
}

/// What x is, for the judge: the share or the rest of signer 0 up to its sign, on its scale or not.
fn named(x: &[Int], key: &Key) -> &'static str {
    let is =
        |v: &[Int], f: i64| (0..7 * 256).all(|k| (x[k / 256][k % 256] - f * v[k / 256][k % 256]) % P == 0);
    let down = power(key.scale, P - 2, P);
    let any = |v: &[Int]| [1, -1, down, -down].iter().any(|&f| is(v, f));
    match (is(&key.share, 0), any(&key.share), any(&key.tested.rest.x)) {
        (true, ..) => "nothing",
        (_, true, _) => "the share",
        (.., true) => "the rest, not the share",
        _ => "neither share nor rest",
    }
}

#[test]
fn one_flipped_bit_in_the_commit_of_a_copy() {
    // The other signers step once. The copy of signer 0 commits on a thread whose name the variant's fault reads.
    let late = Form { kind: LATE, level: 228 };
    for (name, form, row) in
        [("bound, 5 of 5", FORM, 207), ("late and wide, 5 of 5", late, 207), ("bound, 7 of 10", FORM, 201)]
    {
        let (mut d, mut copy) =
            (gated(keyed(form, row), 1), gated(keyed(form, row), 1).signers.swap_remove(0));
        let r = run(&mut d, 0, 7, M);
        let struck = std::thread::Builder::new().name("struck".into()).stack_size(1 << 23);
        let commit = || copy.commit(&r.asked[0][..HEAD], &[7; 32]).expect("cells");
        let reply = std::thread::scope(|s| {
            struck.spawn_scoped(s, commit).expect("a thread").join().expect("a reply")
        });
        let kept =
            if reply[..64] == r.committed[0][..64] { "the same commitment" } else { "another commitment" };
        let two: Vec<Int> =
            answer(&mut copy, &r).iter().zip(values(&r.responses[0])).map(|(a, b)| minus(a, &b)).collect();
        let outcome = format!("{kept}; the two answers show {}", named(&two, d.signers[0].key()));
        report(
            &format!("{name}, the copy commits"),
            &outcome,
            "the same commitment; the two answers show nothing",
        );
    }
}

#[test]
fn a_copy_with_a_wiped_share() {
    // Open forms a digest of the key, and Start and the taking of the pool test it. So they find a wipe after Open, and
    // not one before it. Here the dealer of the pool forms the digest in place of Open, and only the taking tests it.
    for (name, row) in [("5 of 5", 207), ("7 of 10", 201)] {
        let mut d = gated(keyed(FORM, row), 1);
        let r = run(&mut d, 0, 7, M);
        let plays = [
            ("after the digest of its key is formed", false, "refused: Key"),
            ("before this digest is formed", true, "the two answers show the share"),
        ];
        for (play, early, expected) in plays {
            let (group, mut keys) = keyed(FORM, row);
            let wipe = |k: &mut Key| k.share.iter_mut().for_each(|p| *p = [0; 256]);
            if early {
                wipe(&mut keys[0]);
            }
            let ready =
                dealt(&group, &keys, 1, &[3; 32], &into_window(&group)).expect("a pool").0.swap_remove(0);
            wipe(&mut keys[0]);
            let mut copy = Signer::new(group, keys.swap_remove(0));
            let outcome = match copy.take(ready) {
                Err(why) => format!("refused: {why:?}"),
                Ok(()) => {
                    copy.commit(&r.asked[0][..HEAD], &[7; 32]).expect("cells");
                    let (true_one, other) = (values(&r.responses[0]), answer(&mut copy, &r));
                    let two: Vec<Int> = true_one.iter().zip(&other).map(|(a, b)| minus(a, b)).collect();
                    format!("the two answers show {}", named(&over(&two, &r.c, P), d.signers[0].key()))
                }
            };
            report(&format!("bound, {name}, the share of a copy is wiped {play}"), &outcome, expected);
        }
    }
}

/// A guess that no entry is negative reads 1274.
const DEALT: &str = "30 signatures; of 1792 signs, 518 negative, read 1148 after 10 and 1234 after 30";

#[test]
fn a_share_reduced_modulo_q() {
    // Entries load from stores with a test of their own, so no digest is read. The coordinator alone reads sums of
    // responses, on true coins. An entry in [0, q) for a negative value is off by q, which is -8,167 modulo the prime.
    let key = Listed::passing(&[207], 0, 1).under_reduced();
    let (group, name) = (quick_in(Form::PLAIN, 207, 0, 1).0, glaze::session::key_name(&key.public()));
    for (play, reduced, expected) in
        [("as dealt", false, DEALT), ("reduced into [0, q)", true, "refused at the load")]
    {
        let mut entries = key.entries(207).expect("entries");
        let truth = entries[0].share.clone();
        entries[0].share.as_flattened_mut().iter_mut().filter(|_| reduced).for_each(|x| *x = x.rem_euclid(Q));
        let load = |e| keys::checked(&name, &key.list, e).ok();
        let Some(keys) = entries.into_iter().map(load).collect::<Option<Vec<Key>>>() else {
            report(&format!("5 of 5, a share {play}"), "refused at the load", expected);
            continue;
        };
        let mut d: run::Desk = desk(&group, keys, 50, "attacks-glaze/reduced", false);
        let releases: Vec<_> = (0..50).filter_map(|b| release(&mut d, b, M)).take(30).collect();
        let (mut sums, mut counts) = (vec![[0i64; 256]; 7], Vec::new());
        for (n, r) in releases.iter().enumerate() {
            for j in 0..7 {
                let z: Int = std::array::from_fn(|i| centred(r.responses.iter().map(|x| x[j][i]).sum(), P));
                let back = mul_sparse(&adjoint_int(&r.c), &z);
                (0..256).for_each(|i| sums[j][i] += back[i]);
            }
            // Each release adds about -8,167 times the weight 60 of the challenge at a negative entry.
            let negative = |x: usize| sums[x / 256][x % 256] < -8167 * 30 * (n as i64 + 1);
            let right = (0..1792).filter(|&x| negative(x) == (truth[x / 256][x % 256] < 0)).count();
            counts.extend([9, 29].contains(&n).then(|| format!("{right} after {}", n + 1)));
        }
        let below = truth[..7].as_flattened().iter().filter(|&&x| x < 0).count();
        let signed = releases.iter().filter(|r| r.signed).count();
        let outcome =
            format!("{signed} signatures; of 1792 signs, {below} negative, read {}", counts.join(" and "));
        report(&format!("5 of 5, a share {play}"), &outcome, expected);
    }
}
