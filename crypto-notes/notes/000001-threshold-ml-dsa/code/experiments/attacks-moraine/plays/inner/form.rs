//! The plays. The adversary holds the public keys, the header, the signatures that it asked for and keys of its own.
use super::eng::boolean::transcript::TOLD;
use super::eng::forms::boolean_half::MessageClaim;
use super::eng::forms::boolean_half::opening::TOLD_ROOT;
use super::eng::forms::common::{InnerWitness, inner_words, key_table};
use super::eng::forms::inner::{Leaving, verify_each};
use super::eng::forms::two_layer::{Witness, accumulator, circuit, message_table};
use super::eng::lattice::fq::{P2, Q};
use super::eng::lattice::inner::digest::{DigestSums, LOG_LEN, P, SPARE, WORDS};
use super::eng::lattice::inner::key_table::KeyTable;
use super::eng::lattice::inner::ring_check::{KeyRows, NP};
use super::eng::lattice::inner::system::Parts;
use super::eng::lattice::set::shake256;
use super::eng::outer::context::{Ctx, Native};
use super::eng::outer::field::{E, eq_table};
use super::eng::outer::fold::{Begun, begin_salted, fold_acc_fixed};
use super::eng::outer::hash::{NO_SALT, OUTER_LEVEL, call, call_input, dom, hash, hash_salted, iv_hash};
use super::eng::outer::simd::K8;
use super::eng::outer::system::{Claim, Format, SystemProve};
use super::spy::Spy;
use super::world::*;
use super::{MODULE, eng};
use crate::trapdoor;
use aggregate_verify::prover as read;
use aggregate_verify::{Message, Salt};
use attacks_moraine::{Pool, sum_to};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Mutex, OnceLock};

pub const SIGNED: &str = "the keys approve this text";
pub const WANTED: &str = "no key approves this text";
pub type Told = BTreeMap<usize, u64>;

/// Runs a play after the list is registered and its keys have signed one message.
fn start(play: impl FnOnce(&Signers, &List, &Message, &[Sig]) + Send) {
    pooled(|| {
        let (log, m) = (Signers::new(), message(SIGNED));
        let (l, sigs) = (List::register(log.public(), drawn(1)), log.sign_all(&m));
        print("the system has its pinned key", &built().pinned.to_string());
        let proof = l.honest(&m, &sigs);
        submit(&log, &l, "an honest proof", &m, &proof);
        play(&log, &l, &m, &sigs)
    })
}
pub fn pooled(run: impl FnOnce() + Send) {
    rayon::ThreadPoolBuilder::new().stack_size(64 << 20).build().unwrap().install(run)
}
fn drawn(seed: u8) -> Salt {
    Salt::Drawn(shake256::<56>(&[b"salt", &[seed]]))
}
/// Hands in an inner proof, and an aggregate over it with the true value of the message table.
fn submit(log: &Signers, l: &List, play: &str, m: &Message, proof: &[u64]) {
    hand_in(log, l, play, [m, m], &l.witness(m, spied(l, m, proof, [0; 4]).2.value, proof), [0; 4])
}
/// Hands in this witness on the named message. The fold runs on the table of the held one, and the outer prover adds
/// root to the last square root. Each refusal comes with the tests that fail.
fn hand_in(
    log: &Signers,
    l: &List,
    play: &str,
    [named, held]: [&Message; 2],
    w: &InnerWitness,
    root: [u64; 4],
) {
    TOLD_ROOT.set(root);
    let whole = l.aggregate(held, w);
    TOLD_ROOT.set([0; 4]);
    let (inner, whole) = (l.check_inner(named, &w.proof), l.verify(named, &whole));
    let whole = whole.map_err(|e| format!("{e}; false rows: {}", failed(&folded(l, held, w, root).3)));
    print(play, &format!("CheckInner {}; Verify {}", log.read(named, inner), log.read(named, whole)))
}

/// A run of the inner verifier.
fn spied(l: &List, m: &Message, proof: &[u64], root: [u64; 4]) -> (Spy, Leaving<E>, MessageClaim<E>) {
    let (mut c, w) = (Spy::default(), l.witness(m, E::ZERO, &[]));
    c.root = root;
    c.set_salt(l.base.salt.map(E::from_k));
    let [md, com, bits] =
        [&w.lanes[..7], &w.com, &w.bits].map(|x| x.iter().map(|y| E::from_k(*y)).collect::<Vec<_>>());
    let value = |slot: &[E], row: &[E]| table_value(m, slot, row);
    let (left, claim) = verify_each(&l.base, &mut c, &md, &com, &bits, (SPARE + N) as u64, proof, value);
    (c, left, claim)
}
/// A run of the outer circuit. It gives the claims that the fold takes, the fold's first draw and the accumulator.
fn folded(l: &List, m: &Message, inner: &InnerWitness, root: [u64; 4]) -> (Vec<Claim<E>>, E, Claim<E>, Spy) {
    let (q, mut c, mut seen, held) = (&built().q, Spy::default(), None, rows(m));
    let (w, tables) = (Witness::filled(1, &l.base.salt, vec![inner.clone()]), [&held[..]]);
    c.root = root;
    let fold = |x: &[Claim<E>], mut b: Begun| {
        seen = Some((x.to_vec(), b.tr.d.clone().chal()));
        q.sys.fold_plan().prove_with(x, b.fixed, Some(&message_table(&q.base.sys, &tables)), &mut b.tr);
        b.tr.out
    };
    circuit(&mut c, q.form.class, 1, &q.base, &q.sys.key, &w, fold);
    let (claims, gamma) = seen.unwrap();
    (claims, gamma, accumulated(&c), c)
}
fn accumulated(c: &Spy) -> Claim<E> {
    let n = built().q.sys.st.vars();
    let element = |i: usize| E(core::array::from_fn(|k| c.stated[&(Format::acc_word(i) + k)]));
    ((0..n).rev().map(element).collect(), element(n))
}
/// The names of the tests that failed.
pub fn failed(c: &Spy) -> String {
    let names: BTreeSet<_> = c.gaps.iter().map(|g| g.0).collect();
    match names.len() {
        0 => "none".into(),
        1..4 => Vec::from_iter(names).join(", "),
        n => format!("{} and {} more", c.gaps[0].0, n - 1),
    }
}
fn element(proof: &[u64], at: usize) -> E {
    E(proof[at..at + 4].try_into().unwrap())
}

/// Where the parts of an inner proof lie: a run on a proof whose words are their own places.
pub struct Places {
    /// The salt from which the verifier starts the trees of the opening.
    salt: [u64; 7],
    key_rows: Vec<usize>,
    /// For each tree: its cap with its count of words, the length of a row, and the openings with their length.
    trees: Vec<((usize, usize), usize, Vec<usize>, usize)>,
    /// The limbs of the value on the wiring beta, of the carried value of link 3, of the value on O1 and of the
    /// first of the 64 sums of each group.
    beta: [usize; 4],
    pub carried: [usize; 4],
    pub value: [usize; 4],
    pub sums: [[usize; 4]; 2],
    /// The values on the slot circuit's tables.
    tables: usize,
}
fn places(l: &List) -> Places {
    places_in(&spied(l, &message(""), &(0..inner_words(&l.base) as u64).collect::<Vec<_>>(), [0; 4]).0)
}
pub fn places_in(c: &Spy) -> Places {
    let rows = c.spans("leaf").into_iter().zip(c.starts.chunks(8));
    let (mut opened, keyed): (Vec<_>, Vec<_>) = rows.partition(|r| r.1[6] >> 16 & 0xff_ffff == dom::LEAF);
    opened.sort();
    let step = |x: &[((usize, usize), &[u64])]| x[1].0.0 - x[0].0.0;
    let (mut trees, mut rest, caps) = (Vec::new(), &opened[..], c.spans("digests"));
    // The openings come in the order O1, level 0, O2, O3, level 1, and the caps in the order of their commitment.
    for cap in [0, 3, 1, 2, 4] {
        let same = |w: &&[_]| step(w) == step(rest) && w[1].0.1 == rest[0].0.1;
        let (tree, more) = rest.split_at(1 + rest.windows(2).take_while(same).count());
        trees.push((caps[cap], tree[0].0.1, tree.iter().map(|r| r.0.0).collect(), step(tree)));
        rest = more
    }
    assert!(rest.is_empty());
    let after =
        |name, by| c.spans(name).first().map(|x| core::array::from_fn(|i| x.0 + x.1 + by + i)).unwrap();
    let sums: Vec<_> = c.spans("limb").into_iter().filter(|x| x.1 == 256).collect();
    Places {
        salt: [0, 1, 2, 3, 4, 5, 7].map(|lane| opened[0].1[lane]),
        key_rows: keyed.into_iter().map(|r| r.0.0).collect(),
        trees,
        beta: after("bases round", 0),
        carried: after("zerocheck slot round", 16),
        value: core::array::from_fn(|i| c.spans("closing rounds")[0].0 - 4 + i),
        sums: [0, 1].map(|g| core::array::from_fn(|i| sums[g].0 + 64 * i)),
        tables: c.read.iter().find(|r| r.0 == "closing rounds").unwrap().1 as usize,
    }
}
/// A run of the inner prover that sends these words at these places.
pub fn telling(told: &Told, prove: impl FnOnce() -> Vec<u64>) -> Vec<u64> {
    *TOLD.write().unwrap() = told.iter().map(|(place, word)| (place - WORDS, *word)).collect();
    let proof = prove();
    TOLD.write().unwrap().clear();
    proof
}
/// The change of the element with these limbs that closes a test, whose gap is affine in it.
pub fn closing(proof: &[u64], gap: impl Fn(&[u64]) -> E, limbs: [usize; 4], told: &mut Told) -> E {
    let mut moved = proof.to_vec();
    moved[limbs[0]] ^= 1;
    let [gap, other] = [proof, &moved].map(gap);
    let by = gap * (gap + other).inv();
    told.extend(limbs.into_iter().zip(by.0).map(|(at, x)| (at, proof[at] ^ x)));
    by
}

/// A message that begins with the wanted text, and whose last 40 bytes give its table the value of m's table.
fn solved(m: &Message, slot: &[E], row: &[E]) -> Message {
    let with = |bits: &[usize]| {
        let mut body = format!("{WANTED:<114}").into_bytes();
        bits.iter().for_each(|b| body[74 + b / 8] ^= 1 << (b % 8));
        Message::new(CTX, &body).unwrap()
    };
    let at = |x: &Message| table_value(x, slot, row);
    let moves: Vec<_> =
        (0..320).into_par_iter().map(|b| (at(&with(&[b])) + at(&with(&[]))).0.to_vec()).collect();
    with(&sum_to(&(at(&with(&[])) + at(m)).0, moves).unwrap())
}

#[test]
fn messages_after_the_point() {
    start(|log, l, m, sigs| {
        let claim = spied(l, m, &l.honest(m, sigs), [0; 4]).2;
        let again =
            |play, x: Message| submit(log, l, play, &x, &l.prove(&l.table, &x, m, sigs, &plain(&l.table)));
        again(
            "the slots proved again, on a message solved at the table's point",
            solved(m, &claim.slot, &claim.row),
        );
        again("control, the wanted text with no solved bytes", message(WANTED))
    })
}

#[test]
fn messages_after_the_fold() {
    start(|log, l, m, sigs| {
        let proof = l.honest(m, sigs);
        let value = spied(l, m, &proof, [0; 4]).2.value;
        let (claims, gamma, (at, _), c) = folded(l, m, &l.witness(m, value, &proof), [0; 4]);
        // The circuit absorbs the count of claims, the system's key and seven more words.
        let (sys, md, key) = (&built().q.sys, l.digest(m), &c.keyed[1..15]);
        let draw = |key: &[u64]| begin_salted(OUTER_LEVEL ^ 1, &l.base.salt, key, &claims).chal();
        let moves = |i: usize| draw(&[&key[..i], &[!key[i]], &key[i + 1..]].concat()) != gamma;
        assert_eq!(draw(key), gamma);
        let count = (0..7).filter(|&i| key[7 + i] == md[i] && moves(7 + i)).count();
        print("words of md that the fold absorbs, each of which moves its draw", &count.to_string());
        let (row, sel) = (&at[sys.st.mu..], &at[sys.st.mu + sys.st.m..]);
        let other = solved(m, &at[2..10], &[&row[..4], &sel[..2], &row[4..18]].concat());
        let proof = l.prove(&l.table, &other, m, sigs, &plain(&l.table));
        let claim = spied(l, &other, &proof, [0; 4]).2;
        let w = l.witness(&other, table_value(m, &claim.slot, &claim.row), &proof);
        hand_in(
            log,
            l,
            "slots and fold proved again, on a message solved at the fold's point",
            [&other, m],
            &w,
            [0; 4],
        )
    })
}

/// Key rows that hold the adversary's key under the hash of each listed key, and its signatures under these hashes.
fn stolen(l: &List, m: &Message) -> (Vec<KeyRows>, Vec<Sig>) {
    let thief = keys(2, 1).remove(0);
    let one = |i: usize| {
        let mut rows = KeyRows::from_pk(&thief.0).p;
        rows[NP - 1] = l.table.keys[i].p[NP - 1];
        (KeyRows::with_polys(rows), sign(&thief.1, &l.pks[i], read::bytes_of(m)))
    };
    (0..N).map(one).unzip()
}

/// Sets the values on the slot circuit's tables and on the message table once the fold's draw is known. The first two
/// move in step, so that the draw after them drops out. The closing test then holds, and the false claims cancel in
/// the fold. beta is the change already made to the value on that wiring.
fn cancelled(
    l: &List,
    at: &Places,
    [named, held]: [&Message; 2],
    (mut told, beta): (Told, E),
    prove: &dyn Fn() -> Vec<u64>,
) -> InnerWitness {
    let proof = telling(&told, prove);
    let (_, left, claim) = spied(l, named, &proof, [0; 4]);
    let own = table_value(held, &claim.slot, &claim.row);
    let gamma = folded(l, named, &l.witness(named, own, &proof), [0; 4]).1;
    let e0 = left.table.col.iter().fold(E::ONE, |p, x| p * (E::ONE + *x));
    let sel: E = eq_table(&claim.slot)[..SPARE + N].iter().copied().sum();
    let slope = (element(&proof, at.value[0]) + sel) * e0.inv();
    let g5 = gamma.pow(5);
    let by = (g5 * (own + claim.value) + gamma.sq() * beta) * (E::ONE + g5 * slope).inv();
    let moved = [element(&proof, at.tables) + by, element(&proof, at.tables + 4) + by * e0.inv()];
    told.extend((at.tables..).zip(moved.iter().flat_map(|x| x.0)));
    l.witness(named, own + by * slope, &telling(&told, prove))
}

#[test]
fn values_after_the_draw() {
    start(|log, l, m, sigs| {
        let (at, other) = (places(l), message(WANTED));
        let hand_in = |play, w: &InnerWitness| hand_in(log, l, play, [&other, &other], w, [0; 4]);
        let old = || l.prove(&l.table, &other, m, sigs, &plain(&l.table));
        let w = cancelled(l, &at, [&other, m], (Told::new(), E::ZERO), &old);
        hand_in("slots on the signed message, values set after the draw", &w);
        let (proof, mut told) = (old(), Told::new());
        let claim = spied(l, &other, &proof, [0; 4]).2;
        let w = l.witness(&other, table_value(m, &claim.slot, &claim.row), &proof);
        hand_in("control, one false value and none to cancel it", &w);

        let (rows, own) = stolen(l, &other);
        let none = || l.prove(&l.table, &other, &other, &own, &Parts { keys: &rows, ..plain(&l.table) });
        let beta = closing(&none(), |p| spied(l, &other, p, [0; 4]).0.gap("rows: bases"), at.beta, &mut told);
        let w = cancelled(l, &at, [&other, &other], (told, beta), &none);
        hand_in("slots under the adversary's key, values set after the draw", &w);

        // The fold alone, on five true claims of which the second is made false. It goes to neither check: its own
        // tests and the value of the tables judge it.
        let proof = l.honest(m, sigs);
        let value = spied(l, m, &proof, [0; 4]).2.value;
        let (mut claims, q) = (folded(l, m, &l.witness(m, value, &proof), [0; 4]).0, &built().q);
        claims.pop();
        let run = |claims: &[Claim<E>]| {
            let (mut c, mut gamma, key) = (Spy::default(), E::ZERO, q.sys.key.map(E::from_k));
            c.set_salt(l.base.salt.map(E::from_k));
            let fold = |x: &[Claim<E>], mut b: Begun| {
                gamma = b.tr.d.clone().chal();
                q.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
                b.tr.out
            };
            fold_acc_fixed(&q.sys.st, &mut c, &E::from_k(OUTER_LEVEL), accumulator(8), &key, claims, fold);
            let (point, value) = accumulated(&c);
            (gamma, if c.gaps.is_empty() && q.sys.table_value(&point) == value { "passes" } else { "fails" })
        };
        print("the fold alone, true claims", run(&claims).1);
        claims[1].1 += E::ONE;
        let (gamma, verdict) = run(&claims);
        print("the fold alone, a false claim", verdict);
        claims[4].1 += gamma.pow(3).inv();
        print("the fold alone, a false claim and a value set after the draw", run(&claims).1)
    })
}

/// The key, and the slot of the table for unregistered keys, at which the judge plants its trapdoor.
pub const MARKED: usize = 5;
pub fn plant() {
    trapdoor::plant(&keys(1, N)[MARKED].0, 16 + MARKED as u64)
}
/// Hands in a proof on the signed message, and decodes its digest words.
fn decode(log: &Signers, l: &List, play: &str, m: &Message, proof: &[u64]) {
    submit(log, l, play, m, proof);
    let (words, at): (_, Vec<_>) = (&proof[..WORDS], l.pks.iter().map(|pk| trapdoor::address(pk)).collect());
    let digits = match MODULE {
        true => trapdoor::of_module(&at, MARKED, words),
        false => trapdoor::of_ring(&read::ring_pairs(&at, &Pool).unwrap(), words),
    };
    print(play, trapdoor::verdict(&l.pks[MARKED], CTX, read::bytes_of(m), &digits))
}
/// Other digest words of the same value at the link's point, and the same but for one bit. The link's
/// slot point begins with a power of its draw, and the six words hold top bits of the digest.
pub fn other_words(c: &Spy, nu: usize, proof: &[u64]) -> [Vec<u64>; 2] {
    use eng::forms::inner::digest::{point, value};
    let (u, first) = (c.linked[nu + 2].frob(256 - LOG_LEN), if MODULE { 80 } else { 112 });
    let moves = (0..384).into_par_iter().map(|b| {
        let (mut c, mut words) = (Native::new(), vec![E::ZERO; WORDS]);
        words[first + b / 64] = E::from_k(1 << (b % 64));
        let p = point(&mut c, &u, nu);
        value(&mut c, &words, &p).0.to_vec()
    });
    let bits = sum_to(&[0; 4], moves.collect::<Vec<_>>()).unwrap();
    [&bits[..], &bits[1..]].map(|bits| {
        let mut other = proof[..WORDS].to_vec();
        bits.iter().for_each(|b| other[first + b / 64] ^= 1 << (b % 64));
        other
    })
}
/// Changes of one coefficient of the digest, each with the primes modulo which it vanishes.
pub fn changes() -> [(u64, String); 3] {
    let (q, p) = (u64::from(Q), u64::from(P2));
    let by = [(q * (p / 2), "the first prime alone"), (p * (q / 2), "the second alone"), (P / 2, "neither")];
    by.map(|(by, name)| (by, format!("a digest that is true modulo {name}")))
}

#[test]
fn digest_words_after_the_point() {
    plant();
    start(|log, l, m, sigs| {
        let proof = l.honest(m, sigs);
        decode(log, l, "the honest proof, decoded", m, &proof);
        let [solved, control] = other_words(&spied(l, m, &proof, [0; 4]).0, 8, &proof);
        let showing = |x: Vec<u64>| {
            l.prove(&l.table, m, m, sigs, &Parts { words: &|w| w.copy_from_slice(&x), ..plain(&l.table) })
        };
        decode(
            log,
            l,
            "the slots proved again, on digest words solved at the link's point",
            m,
            &showing(solved),
        );
        decode(log, l, "control, one bit not as solved", m, &showing(control))
    })
}

#[test]
fn one_prime() {
    plant();
    start(|log, l, m, sigs| {
        decode(log, l, "the honest proof, decoded", m, &l.honest(m, sigs));
        for (by, play) in changes() {
            let sums = move |s: &mut DigestSums| s.c[300] = (s.c[300] + by) % P;
            decode(
                log,
                l,
                &play,
                m,
                &l.prove(&l.table, m, m, sigs, &Parts { sums: &sums, ..plain(&l.table) }),
            )
        }
        let other = message(WANTED);
        let (rows, own) = stolen(l, &other);
        let proof = l.prove(&l.table, &other, &other, &own, &Parts { keys: &rows, ..plain(&l.table) });
        submit(log, l, "slots under the adversary's key", &other, &proof)
    })
}

/// A proof with no signature of a listed key. The prover runs on a table of its own keys under the list's cap, shows
/// the list's rows where the table is opened, and shifts one sum. Then the last test of the opening alone fails.
fn unsigned(l: &List, at: &Places, m: &Message, mut told: Told) -> Vec<u64> {
    let own = keys(2, N);
    let pks: Vec<_> = own.iter().map(|k| &k.0).chain(&l.pks[N..]).collect();
    let mut table = key_table(&l.base, &pks, &read::sigma(&l.header)).unwrap();
    table.cap = l.table.cap.clone();
    let sigs: Vec<_> = own.iter().map(|k| sign(&k.1, &k.0, read::bytes_of(m))).collect();
    let run = |told: &Told| {
        let mut proof = telling(told, || l.prove(&table, m, m, &sigs, &plain(&table)));
        let mut words = spied(l, m, &proof, [0; 4]).0.drawn.into_iter();
        let rows = l.table.open(&KeyTable::queries(&l.table.p, || words.next().unwrap()));
        at.key_rows.iter().zip(rows).for_each(|(x, row)| proof[*x..*x + row.len()].copy_from_slice(&row));
        proof
    };
    closing(&run(&told), |p| spied(l, m, p, [0; 4]).0.gap("alignment"), at.sums[1], &mut told);
    run(&told)
}

#[test]
fn a_free_root() {
    start(|log, l, _, _| {
        let other = message(WANTED);
        let proof = unsigned(l, &places(l), &other, Told::new());
        let (c, _, claim) = spied(l, &other, &proof, [0; 4]);
        let root = |bits: &[usize]| {
            let mut x = [0; 4];
            bits.iter().for_each(|b| x[b / 64] ^= 1 << (b % 64));
            x
        };
        let gap = |bits: &[usize]| spied(l, &other, &proof, root(bits)).0.gap("final evaluation");
        let moves: Vec<_> = (0..256).into_par_iter().map(|b| (gap(&[b]) + c.gaps[0].1).0.to_vec()).collect();
        let bits = sum_to(&c.gaps[0].1.0, moves).unwrap();
        for (play, bits) in [
            ("no signature of a listed key, one square root set", &bits[..]),
            ("control, one bit of the root not as solved", &bits[1..]),
        ] {
            hand_in(log, l, play, [&other, &other], &l.witness(&other, claim.value, &proof), root(bits))
        }
    })
}

/// The stored string: for each length, two last words with which rows of zeros share the first word of their digest under no salt.
fn pairs() -> HashMap<usize, [u64; 2]> {
    let line = |l: &str| {
        let x: Vec<_> = l.split(' ').collect();
        (x[0].parse().unwrap(), [x[1], x[2]].map(|w| u64::from_str_radix(w, 16).unwrap()))
    };
    include_str!("../../data/inner-pairs.txt").lines().filter(|l| !l.starts_with('#')).map(line).collect()
}
fn row(len: usize, last: u64) -> Vec<u64> {
    [vec![0; len - 1], vec![last]].concat()
}
/// The count of stored pairs of these lengths, and of the openings in trees with such rows.
pub fn freed(at: &Places, lengths: &[usize]) -> String {
    let digest = |len: usize, i: usize| hash(&row(len, pairs()[&len][i]), dom::LEAF, 1)[0];
    let stored =
        lengths.iter().filter(|&&n| digest(n, 0) == digest(n, 1) && pairs()[&n][0] != pairs()[&n][1]);
    let openings = at.trees.iter().filter(|t| lengths.contains(&t.1)).map(|t| t.2.len());
    format!("{}, {}", stored.count(), openings.sum::<usize>())
}
/// Commits each tree with rows of these lengths to the rows of a stored pair, and picks the rows after all draws. forge
/// gives a proof under these caps whose last test alone fails. The control leaves one row as it was.
pub fn opened_late(
    at: &Places,
    lengths: &[usize],
    forge: impl FnOnce(Told) -> Vec<u64>,
    gap: impl Fn(&[u64]) -> E + Sync,
) -> [Vec<u64>; 2] {
    let (pairs, mut told, mut openings) = (pairs(), Told::new(), Vec::new());
    for ((cap, words), len, rows, step) in at.trees.iter().filter(|t| lengths.contains(&t.1)) {
        let mut path = row(*len, pairs[len][0]);
        let mut d = [hash_salted(&path, dom::LEAF, 1, &at.salt)[0], 0, 0, 0, 0, 0, 0];
        while path.len() < *step {
            path.extend(d);
            d = hash_salted(&[d, d].concat(), dom::NODE, 1, &at.salt)
        }
        told.extend((*cap..cap + words).zip(d.into_iter().cycle()));
        openings.extend(rows.iter().map(|x| (*x, path.clone(), x + len - 1, pairs[len][1])))
    }
    let mut proof = forge(told);
    openings.iter().for_each(|(x, path, ..)| proof[*x..*x + path.len()].copy_from_slice(path));
    let first = gap(&proof);
    let swapped = |&(_, _, last, word): &(usize, Vec<u64>, usize, u64)| {
        let mut other = proof.clone();
        other[last] = word;
        (gap(&other) + first).0.to_vec()
    };
    let moves: Vec<_> = openings.par_iter().map(swapped).collect();
    let picked = sum_to(&first.0, moves).unwrap();
    [&picked[..], &picked[1..]].map(|picked| {
        let mut proof = proof.clone();
        picked.iter().for_each(|&q| proof[openings[q].2] = openings[q].3);
        proof
    })
}
/// The count of tries after which a 25th key, the adversary's, gives the list a hashed salt with these many zero bits, and that key.
fn steered(pks: &[Pk], bits: u32, seed: u8) -> (u64, Pk) {
    let trs: Vec<_> = pks.iter().map(|pk| mldsa::hash::tr(pk)).collect();
    let key = |i: u64| {
        let mut pk = [seed; 1952];
        pk[1944..].copy_from_slice(&i.to_le_bytes());
        pk
    };
    let salt =
        |i| aggregate_reference::register::salt_of_list(&[&trs[..], &[mldsa::hash::tr(&key(i))]].concat());
    let hit = |i: &u64| u32::from_le_bytes(salt(*i)[..4].try_into().unwrap()).trailing_zeros() >= bits;
    let i =
        (0..1usize << 30).into_par_iter().by_exponential_blocks().map(|i| i as u64).find_first(hit).unwrap();
    (i + 1, key(i))
}

#[test]
fn work_before_the_salt() {
    start(|log, l, m, sigs| {
        let (other, lengths) = (message(WANTED), [28, 32, 63, 64]);
        let forged = |l: &List| {
            let (at, gap) = (places(l), |p: &[u64]| spied(l, &other, p, [0; 4]).0.gap("final evaluation"));
            opened_late(&at, &lengths, |told| unsigned(l, &at, &other, told), gap)
        };
        print("stored pairs, and openings in trees with rows of their lengths", &freed(&places(l), &lengths));
        let known = List::register(log.public(), Salt::Drawn([0; 56]));
        let (earlier, [kept, _]) = (l.honest(m, sigs), forged(&known));
        submit(log, &known, "stored pairs, under a salt known ahead", &other, &kept);
        let l = &List::register(log.public(), drawn(2));
        submit(log, l, "the same false proof, under a salt drawn after it", &other, &kept);
        submit(log, l, "an honest proof made under an earlier drawn salt", m, &earlier);
        let [proof, control] = forged(l);
        submit(log, l, "stored pairs, under a salt drawn after them", &other, &proof);
        submit(log, l, "control, one row not as picked", &other, &control);
        if MODULE {
            let mean = |bits| {
                (0..32).map(|s| steered(&l.pks, bits, s).0).sum::<u64>() as f64 / f64::from(32 << bits)
            };
            let means = format!("{:.2}, {:.2}", mean(8), mean(12));
            print("tries to steer 8 and 12 bits of a hashed salt, over 2^bits", &means);
            let (tries, last) = steered(&l.pks, 20, 0);
            let l = &List::register([&l.pks[..], &[last]].concat(), Salt::Hashed);
            let play = format!(
                "stored pairs, a hashed salt steered in 20 bits by 2^{:.1} tries",
                (tries as f64).log2()
            );
            submit(log, l, &play, &other, &forged(l)[0])
        }
    })
}

/// Finds the stored pairs by walks to distinguished points, in about 2^32 calls each.
#[test]
#[ignore]
fn find_pairs() {
    for len in [14, 28, 32, 63, 64, 119, 128] {
        let mut state = iv_hash(1, dom::LEAF, len, &NO_SALT);
        (0..(len - 1) / 16).for_each(|_| state = call(&state, &[0; 16]));
        let (input, lane) = (call_input(&state, &[]), (len - 1) % 16);
        let step = |x: u64| hash(&row(len, x), dom::LEAF, 1)[0];
        let (ends, found) = (Mutex::new(HashMap::new()), OnceLock::new());
        let walk = |start: u64| {
            let chain = core::iter::successors(Some(start), |x| {
                (*x == start || x % (1 << 18) != 0).then(|| step(*x))
            });
            chain.collect::<Vec<_>>()
        };
        rayon::broadcast(|me| {
            let mut next = (me.index() as u64) << 40 | 1;
            let mut fresh = || {
                next += 2;
                next
            };
            let mut starts: [u64; 8] = core::array::from_fn(|_| fresh());
            let (mut at, mut s) = (starts, input.map(K8::splat));
            while found.get().is_none() {
                s[lane] = K8::from_array(at);
                at = eng::outer::keccak8::p12x8(s)[0].to_array();
                for i in 0..8 {
                    if at[i] % (1 << 18) != 0 {
                        continue;
                    }
                    if let Some(other) = ends.lock().unwrap().insert(at[i], starts[i]) {
                        let [a, b] = [starts[i], other].map(walk);
                        let apart = a.iter().rev().zip(b.iter().rev()).find(|(x, y)| x != y);
                        let _ = apart.map(|(x, y)| found.set([*x, *y]));
                    }
                    starts[i] = fresh();
                    at[i] = starts[i]
                }
            }
        });
        println!("{len} {:016x} {:016x}", found.get().unwrap()[0], found.get().unwrap()[1])
    }
}
