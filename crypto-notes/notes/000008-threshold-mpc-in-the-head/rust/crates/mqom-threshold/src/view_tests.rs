//! What the parties open and send, compared with Figure 1 and section 4 of the paper.
//!
//! A missing mask, pad or input of a hash leaves all results correct, so these tests recompute each
//! message from the secrets. The programs run in the clear.

mod edges;

use crate::record::{Record, Seed};
use crate::session::{agree_on_name, compare};
use crate::sharing::weight;
use crate::sign::Digests;
use crate::{KeyShare, MemoryStore, Order, PartySet, Presignature, Request, RoundPrice, Rule, Store, Ticket};
use crate::{confirm, encode, generate, presign, round1, round2, sign, split};
use mqom::challenge::Challenge;
use mqom::{FAST, PublicKey, SHORT, SecretKey, hash, tree};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use tf_core::{BitMatrix, Gf128, prg::os_random, shake::tagged_hash};
use tf_mpc::{Abb, Input, Product, Shared, clear::Clear};
use tf_net::adversary::{Attack, Damage, Fault, simulate};
use tf_net::{Error, Net, Result, cheat, memory};

/// The allocator of `tmqom`, for all unit tests.
#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

thread_local! {
    /// Makes the party on this thread act as if it had been built from other sources.
    pub static OTHER_SOURCES: Cell<Option<[&'static [u8]; 2]>> = const { Cell::new(None) };
    /// What the party on this thread has drawn from the operating system.
    pub static DRAWN: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// A box without secrecy that keeps its coins and its openings.
struct Recorder {
    inner: Clear,
    inputs: usize,
    masked_products: usize,
    coins: Vec<BitMatrix>,
    opened: Vec<Vec<BitMatrix>>,
    /// The receivers of private openings.
    receivers: Vec<usize>,
    /// An opening, a value in it and a row of that, which this party gets wrong.
    misread: Option<[usize; 3]>,
    /// The opening that fails.
    stop: Option<usize>,
    /// See [`DRAWN`].
    drawn: Vec<Vec<u8>>,
}

impl Abb for Recorder {
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.inner.random(rows, lanes).inspect(|coins| self.coins.push(coins.planes()[0].clone()))
    }
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }
    fn corruptions(&self) -> usize {
        self.inner.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.inner.one()
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.inputs += 1;
        self.inner.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.inner.mul(products)
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.masked_products += 1;
        self.inner.mul_masked(product, mask)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        if self.stop == Some(self.opened.len()) {
            return Err(Error::Abort("stopped"));
        }
        let mut values = self.inner.open(values)?;
        if let Some([_, value, row]) = self.misread.filter(|at| at[0] == self.opened.len()) {
            values[value].row_mut(row)[0] ^= 1;
        }
        self.opened.push(values.clone());
        Ok(values)
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.receivers.push(receiver);
        self.inner.open_to(receiver, value)
    }
}

impl Recorder {
    /// The draws of this many elements.
    fn draws(&self, rows: usize) -> Vec<Vec<Gf128>> {
        let fits = |coins: &&BitMatrix| (coins.rows(), coins.lanes()) == (rows, 128);
        self.coins.iter().filter(fits).map(BitMatrix::to_elements).collect()
    }

    fn shapes(&self) -> Vec<Vec<(usize, usize)>> {
        let shape = |value: &BitMatrix| (value.rows(), value.lanes());
        self.opened.iter().map(|values| values.iter().map(shape).collect()).collect()
    }
}

fn run<T: Send>(parties: usize, protocol: impl Fn(&mut Recorder) -> T + Sync) -> Vec<(T, Recorder)> {
    run_on(os_random(), parties, protocol)
}

/// [`run`] with given coins of the box.
fn run_on<T: Send>(
    seed: [u8; 32],
    parties: usize,
    protocol: impl Fn(&mut Recorder) -> T + Sync,
) -> Vec<(T, Recorder)> {
    memory::run(parties, |net| {
        let (inputs, masked_products, coins, opened, receivers, misread, stop, drawn) = Default::default();
        let inner = Clear::new(net, seed);
        let mut abb =
            Recorder { inner, inputs, masked_products, coins, opened, receivers, misread, stop, drawn };
        let output = protocol(&mut abb);
        // Closing the channels releases parties that wait for this one.
        (abb.inner, abb.drawn) = (Clear::alone(seed), DRAWN.take());
        (output, abb)
    })
}

type Prepared = (MemoryStore, Vec<Presignature>);

fn prepare(abb: &mut Recorder, keys: &[KeyShare], request: &Request) -> Result<Prepared> {
    let key = &keys[abb.net().me()];
    let store = MemoryStore::new(key);
    presign(abb, key, &store, request).map(|batch| (store, batch))
}

fn request(signers: PartySet, count: usize) -> Request {
    Request { signers, rule: Rule::External, count, round_price: RoundPrice::ZERO }
}

fn fails<T>(result: &Result<T>, check: &str) -> bool {
    matches!(result, Err(Error::Abort(failed)) if *failed == check)
}

fn refused<T>(result: Result<T>) -> bool {
    matches!(result, Err(Error::Refused(_)))
}

/// Adds a value at a [`cheat::point`], or clears it.
struct Alter(&'static str, Option<Vec<u8>>);

impl cheat::Script for Alter {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        match &self.1 {
            _ if site != self.0 => {}
            Some(shift) => value.iter_mut().zip(shift).for_each(|(byte, shift)| *byte ^= shift),
            None => value.fill(0),
        }
    }
    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed
    }
}

fn random() -> Gf128 {
    Gf128::from_bytes(os_random())
}

fn blocks(bytes: &[u8]) -> Vec<Gf128> {
    bytes.as_chunks().0.iter().map(|&block| Gf128::from_bytes(block)).collect()
}

fn set(elements: impl IntoIterator<Item = Gf128>) -> BTreeSet<u128> {
    elements.into_iter().map(Gf128::to_u128).collect()
}

/// Whether no element is zero and no two are equal.
fn all_distinct(elements: &[Gf128]) -> bool {
    set(elements.iter().copied().chain([Gf128::ZERO])).len() == elements.len() + 1
}

fn add(a: &[Gf128], b: &[Gf128]) -> Vec<Gf128> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&a, &b)| a ^ b).collect()
}

fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(Gf128::ZERO, |sum, (&a, &b)| sum ^ (a * b))
}

/// The subsets of `holders` with `size` members.
fn subsets(holders: PartySet, size: usize) -> impl Iterator<Item = PartySet> {
    let all = (0..64u32).map(|bits| PartySet::from_bytes(bits.to_le_bytes()));
    all.filter(move |subset| subset.is_subset(holders) && subset.len() == size)
}

/// Asserts that `shares` are Shamir shares of `secret` of degree exactly `threshold - 1`, with other
/// coefficients for each entry.
fn assert_sharing(holders: PartySet, threshold: usize, shares: &[Vec<Gf128>], secret: &[Gf128]) {
    let interpolate = |subset: PartySet| {
        let terms = holders.iter().zip(shares).filter(|&(holder, _)| subset.contains(holder));
        terms.fold(vec![Gf128::ZERO; secret.len()], |sum, (holder, share)| {
            add(&sum, &share.iter().map(|&value| weight(subset, holder) * value).collect::<Vec<_>>())
        })
    };
    assert!(subsets(holders, threshold).all(|subset| interpolate(subset) == secret));
    assert!(subsets(holders, threshold - 1).all(|subset| all_distinct(&add(&interpolate(subset), secret))));
}

fn power(x: Gf128, exponent: usize) -> Gf128 {
    (0..exponent).fold(Gf128::ONE, |product, _| product * x)
}

fn tag([w1, w2, xi]: [Gf128; 3]) -> Gf128 {
    power(xi, 5) ^ (w2 * power(xi, 2)) ^ (w1 * xi)
}

/// The two halves of the key, `xi` and the tag.
fn secrets(keys: &[KeyShare]) -> [Gf128; 4] {
    let term = |key: &KeyShare| key.summands(key.parties());
    keys.iter().map(term).fold([Gf128::ZERO; 4], |sum, term| std::array::from_fn(|i| sum[i] ^ term[i]))
}

fn assert_key_shares(keys: &[KeyShare]) {
    let [w1, w2, xi, theta] = secrets(keys);
    assert!(theta == tag([w1, w2, xi]) && all_distinct(&[w1, w2, xi, theta]));
    let shares: Vec<_> = keys.iter().map(|key| key.secrets.to_vec()).collect();
    assert_sharing(keys[0].parties(), keys[0].threshold(), &shares, &[w1, w2, xi, theta]);
    let pairs = (0..keys.len()).flat_map(|i| (0..i).map(move |j| (i, j)));
    assert!(pairs.clone().all(|(i, j)| keys[i].pair_keys[j] == keys[j].pair_keys[i]));
    // A third party must not be able to compute a pair key from its own two.
    let [ab, ac, bc] = [(0, 1), (0, 2), (1, 2)].map(|(i, j)| blocks(&keys[i].pair_keys[j]));
    assert!(all_distinct(&add(&ab, &add(&ac, &bc))));
    assert!(all_distinct(&pairs.flat_map(|(i, j)| blocks(&keys[i].pair_keys[j])).collect::<Vec<_>>()));
}

#[test]
fn key_generation_opens_only_the_public_key() {
    for (threshold, parties) in [(2, 3), (3, 5)] {
        let (keys, boxes): (Vec<_>, Vec<_>) =
            run(parties, |abb| generate(abb, &FAST, threshold).unwrap()).into_iter().unzip();
        let opened: Vec<_> = boxes[0].opened.iter().flatten().flat_map(BitMatrix::to_bytes).collect();
        assert_eq!(opened, keys[0].public_key().to_bytes());
        assert!(boxes[0].receivers.iter().copied().eq(0..parties));
        assert_key_shares(&keys);
        assert_eq!(boxes[0].draws(3)[0], secrets(&keys)[..3]);
        assert!(set(blocks(&opened)).is_disjoint(&set(secrets(&keys))));
        assert_eq!(boxes[0].coins[0].to_bytes(), keys[0].public_key().seed);
        // After its nonce, a party draws a part of each pair key.
        let part = |i: usize, j: usize| blocks(&boxes[i].drawn[1 + j]);
        for (i, j) in (0..parties).flat_map(|i| (0..i).map(move |j| (i, j))) {
            assert_eq!(blocks(&keys[i].pair_keys[j]), add(&part(i, j), &part(j, i)));
        }

        let again = run(parties, |abb| generate(abb, &FAST, threshold).unwrap());
        assert!(again[0].0.pair_keys.iter().all(|key| !keys[0].pair_keys.contains(key)));
        assert_ne!(again[0].0.group, keys[0].group);
    }
}

#[test]
fn a_split_key_is_shared_in_the_same_way() {
    let secret = SecretKey::generate(&FAST);
    let [keys, again] = [(); 2].map(|()| split(&secret, 3, 5).unwrap());
    assert_key_shares(&keys);
    assert_eq!(encode(&secrets(&keys)[..2]), secret.solution());
    assert!(secrets(&keys)[2] != secrets(&again)[2] && keys[0].fingerprint() != again[0].fingerprint());
    // The draws are xi, the coefficients, the name of the sharing and the pair keys.
    DRAWN.take();
    let (keys, drawn) = (split(&secret, 2, 3).unwrap(), blocks(&DRAWN.take().concat()));
    assert!(secrets(&keys)[2] == drawn[0] && add(&*keys[0].secrets, &secrets(&keys)) == drawn[1..5]);
    assert!(blocks(&keys[0].group) == drawn[5..7] && drawn.contains(&blocks(&keys[0].pair_keys[1])[1]));
    for (threshold, parties) in [(1, 3), (4, 3), (2, 33)] {
        assert!(refused(split(&secret, threshold, parties)));
    }
    assert!(run(3, |abb| refused(generate(abb, &FAST, 1))).iter().all(|run| run.0));
}

/// All nodes of a tree below the root, given its leaves.
fn nodes(leaves: Vec<Gf128>) -> Vec<Gf128> {
    let parents = |level: &Vec<Gf128>| Some(level.as_chunks().0.iter().map(|&[a, b]| a ^ b).collect());
    std::iter::successors(Some(leaves), |level| parents(level).filter(|_| level.len() > 2))
        .flatten()
        .collect()
}

fn follows_the_figure(threshold: usize, parties: usize, signers: PartySet, quorum: PartySet) {
    let (secret, count, m, tau) = (SecretKey::generate(&FAST), 2, signers.len(), FAST.tau);
    let keys = split(&secret, threshold, parties).unwrap();
    let (prepared, boxes): (Vec<_>, Vec<_>) =
        run(parties, |abb| prepare(abb, &keys, &request(signers, count)).unwrap()).into_iter().unzip();
    let (abb, corrected, trees) = (&boxes[0], m + 1 - threshold, tau * count);

    // The salts, the key check, the commitments, the answers and the padded shares, in this order.
    let outputs = [(corrected * (4 + 3 * m), 128), (corrected * 137, 128)];
    let shapes = [
        vec![(count, 128)],
        vec![(1, 128)],
        vec![(256 * trees, 256), (trees, 128)],
        vec![((2 * tau - 4) * count, 128), (4 * count, 128)],
        outputs.repeat(count),
    ];
    assert_eq!(abb.shapes(), shapes);
    assert!(abb.inputs == 1 && abb.receivers.is_empty());
    let (salts, roots) = (abb.opened[0][0].to_elements(), abb.draws(trees).remove(0));
    let (p, omega) = (abb.draws(4 * count).remove(0), abb.draws(1).remove(0));
    assert_eq!(abb.draws(count).concat(), salts);

    let (mut hidden, mut inputs, mut seeds) = (secrets(&keys).to_vec(), Vec::new(), Vec::new());
    hidden.extend(keys.iter().flat_map(|key| *key.secrets).chain(p.clone()).chain(omega));
    for i in 0..count {
        let (sid, single) = (prepared[0].1[i].sid, secret.presign(&roots[tau * i..][..tau], salts[i]));
        let (presignature, a) = (&prepared[0].1[i], single.hidden);
        assert_eq!(presignature.public, single.public);
        assert_eq!(abb.opened[3][1].to_elements()[4 * i..][..4], add(&a, &p[4 * i..][..4]));

        // Each signer's input is its MAC key, its pads for the ticket and its pads for the table.
        let record = |j: u8| {
            Record::load(&keys[usize::from(j)], &prepared[usize::from(j)].0, &crate::sources(), sid).unwrap()
        };
        let input = |j: u8| record(j).seed.expand(&keys[usize::from(j)], &sid, 0..7 + 4 + 3 * m + 137);
        let rows: Vec<_> = signers.iter().map(input).collect();
        let (ticket_pads, table_pads) = (7..7 + 4 + 3 * m, 7 + 4 + 3 * m..7 + 4 + 3 * m + 137);
        let mac = |key: &Vec<Gf128>| [key[6] ^ dot(&key[..4], &a), key[4], key[5]];
        let ticket: Vec<_> = a.into_iter().chain(rows.iter().flat_map(mac)).collect();
        for (secret, pads, padded) in [
            (&ticket, &ticket_pads, &presignature.shared_ticket),
            (&single.table, &table_pads, &presignature.shared_table),
        ] {
            let zero = vec![Gf128::ZERO; secret.len()];
            let padded = std::iter::repeat_n(&zero[..], threshold - 1).chain(padded.chunks(secret.len()));
            let shares: Vec<_> =
                padded.zip(&rows).map(|(padded, row)| add(padded, &row[pads.clone()])).collect();
            assert_sharing(signers, threshold, &shares, secret);
            hidden.extend(shares.concat());
        }

        // Round 1.
        let digest = Digests::new(secret.public_key(), b"m").bound;
        let at_digest = |values: &[Gf128]| -> Vec<_> {
            let mac =
                |&[constant, first, second]: &[_; 3]| constant ^ dot(&[first, second], &blocks(&digest));
            values[..4].iter().copied().chain(values[4..].as_chunks().0.iter().map(mac)).collect()
        };
        let mut masks = Vec::new();
        for j in quorum.iter() {
            let (key, row) = (&keys[usize::from(j)], &rows[signers.position(j).unwrap()]);
            let weigh = |value| weight(quorum, j) * value;
            let mut expected: Vec<_> = at_digest(&row[ticket_pads.clone()]).into_iter().map(weigh).collect();
            for other in quorum.iter().filter(|&other| other != j) {
                let mask = blocks(
                    &key.mask(other, &sid, &crate::members(signers), quorum, &digest).bytes::<160>()
                        [..16 * (4 + m)],
                );
                expected = add(&expected, &mask);
                masks.extend(mask.into_iter().filter(|_| j < other));
            }
            let order = Order { sid, quorum, message: b"m" };
            assert_eq!(round1(key, &prepared[usize::from(j)].0, &order).unwrap().values, expected);
        }
        assert!(all_distinct(&masks));

        // Round 2.
        let id = single.public.states().signature_id(&a, &hash::message(b"m"));
        let challenge = Challenge::find(&FAST, id).unwrap();
        assert!((0..challenge.nonce).all(|nonce| Challenge::derive(&FAST, id, nonce).is_none()));
        for ((j, row), &mac) in signers.iter().zip(&rows).zip(&at_digest(&ticket)[4..]) {
            let ticket = Ticket::from_bytes(&encode(&[&a[..], &[mac]].concat())).unwrap();
            let share = round2(&keys[usize::from(j)], &prepared[usize::from(j)].0, sid, b"m", &ticket);
            assert_eq!(
                share.unwrap().values,
                tree::select(&FAST, &challenge.hidden, &row[table_pads.clone()])
            );
        }

        let delta = single.table[136];
        let leaves = |e| tree::expand(&FAST, salts[i], e, roots[tau * i + e], delta).0;
        hidden.extend((0..tau).flat_map(|e| tree::streams(salts[i], e, &leaves(e)).concat()));
        hidden.extend((0..tau).map(leaves).flat_map(nodes).chain(ticket).chain(single.table.clone()));
        assert!(signers.iter().all(|j| boxes[usize::from(j)].drawn[1 + i] == record(j).seed.0));
        seeds.extend(signers.iter().flat_map(|j| blocks(&record(j).seed.0)));
        inputs.extend(rows.concat());
    }
    assert!(all_distinct(&[inputs.clone(), seeds, salts, roots, p].concat()));
    let opened = set(abb.opened.iter().flatten().flat_map(|value| blocks(&value.to_bytes())));
    assert!(opened.is_disjoint(&set(hidden.into_iter().chain(inputs))));
}

#[test]
fn presigning_and_signing_follow_the_figure() {
    follows_the_figure(2, 3, PartySet::all(3), PartySet::new([0, 2]));
    follows_the_figure(3, 5, PartySet::new([0, 1, 3, 4]), PartySet::new([0, 1, 3, 4]));
}

#[test]
fn the_key_check_opens_a_fresh_multiple_of_the_error_and_nothing_else() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let [w1, w2, xi, theta] = secrets(&keys);
    for pattern in 1..16 {
        let e: [_; 4] = std::array::from_fn(|i| random().times_bit(pattern >> i & 1 == 1));
        let results = run(3, |abb| {
            if abb.net().me() == 1 {
                cheat::follow(Alter("key share", Some(encode(&e))));
            }
            prepare(abb, &keys, &request(PartySet::all(3), 2))
        });
        let error = tag([w1 ^ e[0], w2 ^ e[1], xi ^ e[2]]) ^ theta ^ e[3];
        for (result, abb) in results {
            assert!(fails(&result, "the tag of the key shares"));
            assert_eq!(abb.shapes(), [[(2, 128)], [(1, 128)]]);
            assert_eq!(abb.opened[1][0].to_elements(), [abb.draws(1)[0][0] * error]);
        }
    }
}

#[test]
fn the_key_check_tests_every_bit() {
    let (keys, request) = (split(&SecretKey::generate(&FAST), 2, 3).unwrap(), request(PartySet::all(3), 2));
    let omega = run_on([1; 32], 3, |abb| prepare(abb, &keys, &request).unwrap())[0].1.draws(1)[0][0];
    for value in (0..128).map(|bit| Gf128::new(1 << bit)) {
        let shift = [Gf128::ZERO, Gf128::ZERO, Gf128::ZERO, value * omega.inverse()];
        let results = run_on([1; 32], 3, |abb| {
            if abb.net().me() == 0 {
                cheat::follow(Alter("key share", Some(encode(&shift))));
            }
            prepare(abb, &keys, &request)
        });
        assert!(
            results.iter().all(|(result, abb)| result.is_err() && abb.opened[1][0].to_elements() == [value])
        );
    }
}

#[test]
fn nothing_more_is_opened_once_the_parties_differ_on_a_hash() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let checks = ["agreement on the commitments", "agreement on the stored hash states"];
    // The first and the last row of the leaf commitments, the corrections and the answers.
    for [opening, value, rows] in [[2, 0, 2 * 17 * 256], [2, 1, 2 * 17], [3, 0, 2 * 30]] {
        for (party, row) in (0..3).flat_map(|party| [(party, 0), (party, rows - 1)]) {
            let results = run(3, |abb| {
                abb.misread = (abb.net().me() == party).then_some([opening, value, row]);
                prepare(abb, &keys, &request(PartySet::all(3), 2))
            });
            let stopped = |abb: &Recorder| abb.opened.len() == opening + 1;
            assert!(results.iter().all(|(result, abb)| fails(result, checks[opening - 2]) && stopped(abb)));
        }
    }
}

#[test]
fn nothing_is_stored_unless_all_openings_succeed() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    for opening in 0..5 {
        let results = run(3, |abb| {
            let key = &keys[abb.net().me()];
            let store = MemoryStore::new(key);
            abb.stop = Some(opening);
            fails(&presign(abb, key, &store, &request(PartySet::all(3), 1)), "stopped")
                && store.unused().unwrap() == 0
        });
        assert!(results.iter().all(|result| result.0));
    }
}

#[test]
fn comparisons_cover_every_bit_from_every_peer() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    type Step<'a> = &'a (dyn Fn(&mut Net) -> bool + Sync);
    let steps: [(usize, Step); 3] = [
        (0, &|net| compare(net, b"value", "a check").is_ok()),
        (1, &|net| agree_on_name(net, &[]).is_ok()),
        (0, &|net| confirm(net, &keys[net.me()]).is_ok()),
    ];
    for (message, step) in steps {
        for (sender, receiver) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
            for bit in (0..256).step_by(7) {
                let fault = Fault::Wire(vec![(receiver, message)], Damage::Flip(bit));
                let run = simulate(3, &Attack { corrupt: vec![sender], fault }, |mut net, _| step(&mut net));
                assert!(run.honest.iter().all(|&(party, passed)| passed == (party != receiver)));
            }
        }
    }
}

/// Party 2 runs `other` and the others run `usual`. All must stop before the first call to the box.
fn assert_disagreement<T: Send>(
    usual: impl Fn(&mut Recorder) -> Result<T> + Sync,
    other: impl Fn(&mut Recorder) -> Result<T> + Sync,
) {
    for (result, abb) in run(3, |abb| if abb.net().me() == 2 { other(abb) } else { usual(abb) }) {
        assert!(fails(&result, "agreement on the session") && abb.inputs + abb.coins.len() == 0);
    }
}

#[test]
fn the_parties_agree_on_all_terms_before_the_box_starts() {
    let secret = SecretKey::generate(&FAST);
    let (keys, usual) = (split(&secret, 2, 3).unwrap(), request(PartySet::all(3), 1));
    let presign = |abb: &mut Recorder| prepare(abb, &keys, &usual);
    for other in [
        Request { signers: PartySet::new([0, 2]), ..usual },
        Request { rule: Rule::Allot, ..usual },
        Request { rule: Rule::Overlap, ..usual },
        Request { count: 2, ..usual },
        Request { round_price: RoundPrice::LOW, ..usual },
    ] {
        assert_disagreement(presign, |abb| prepare(abb, &keys, &other));
    }
    let another_sharing = split(&secret, 2, 3).unwrap();
    assert_disagreement(presign, |abb| prepare(abb, &another_sharing, &usual));
    assert_disagreement(presign, |abb| {
        abb.net().bind(b"other members");
        presign(abb)
    });
    for part in 0..2 {
        let mut sources = crate::sources();
        sources[part] = b"0123456789abcdef";
        assert_disagreement(presign, |abb| {
            OTHER_SOURCES.set(Some(sources));
            presign(abb)
        });
    }
    let usual = |abb: &mut Recorder| generate(abb, &FAST, 2);
    assert_disagreement(usual, |abb| generate(abb, &SHORT, 2));
    assert_disagreement(usual, |abb| generate(abb, &FAST, 3));
}

#[test]
fn names_are_new_even_if_all_other_parties_repeat_their_nonces() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let mut names = BTreeSet::new();
    for honest in [0, 0, 1, 1, 2, 2] {
        let results = run(3, |abb| {
            let me = abb.net().me();
            if me != honest {
                cheat::follow(Alter("session nonce", None));
            }
            (request(PartySet::all(3), 2).agree(abb, &keys[me]).unwrap(), abb.net().name())
        });
        let (sids, channels) = &results[honest].0;
        assert!(sids.iter().chain([channels]).all(|&name| names.insert(name)));
    }
}

#[test]
fn names_and_digests_have_the_stated_form() {
    let keys = split(&SecretKey::generate(&FAST), 2, 32).unwrap();
    let (signers, round_price) = (PartySet::new([1, 9, 17, 31]), RoundPrice(0x0403_0201));
    let request = Request { signers, rule: Rule::Allot, count: 1000, round_price };
    let results = run(32, |abb| {
        let (me, channels) = (abb.net().me(), abb.net().name());
        (channels, request.agree(abb, &keys[me]).unwrap())
    });
    let hash = |domain, fields: &[&[u8]]| tagged_hash(domain, fields).bytes::<32>();
    let label = hash("tmqom key", &[b"gf16-fast-ct", &keys[0].public_key().to_bytes()]);
    let group = hash("tmqom group", &[&label, &keys[0].group, &[32, 2]]);
    let nonces: Vec<_> = results.iter().flat_map(|(_, abb)| abb.drawn.concat()).collect();
    let ((channels, sids), sources) = (&results[0].0, crate::sources());
    let terms = [&b"presign"[..], &group, &[2, 2, 2, 128], &[1], &1000u32.to_le_bytes(), &[1, 2, 3, 4]];
    let name = hash("tmqom session", &[&terms[..], &[channels, sources[0], sources[1], &nonces]].concat());
    assert!(nonces.len() == 32 * 32 && sids[999] == hash("tmqom sid", &[&name, &999u32.to_le_bytes()]));
    assert_eq!(keys[5].fingerprint(), hash("tmqom share", &[&group, &[5]]));
    let digest = hash("tmqom message", &[&label, &hash::message(b"m")]);
    assert_eq!(Digests::new(keys[0].public_key(), b"m").bound, digest);
}

/// The strings with one byte set.
fn variants<const N: usize>() -> impl Iterator<Item = [u8; N]> {
    (0..N).map(|at| std::array::from_fn(|i| u8::from(i == at)))
}

#[test]
fn pads_and_masks_depend_on_every_byte_of_their_inputs() {
    let mut key = split(&SecretKey::generate(&FAST), 2, 4).unwrap().remove(0);
    (key.public_key, key.pair_keys) = (PublicKey::from_bytes(&FAST, &[0; 64]), vec![[0; 32]; 4]);
    let changed = |change: &dyn Fn(&mut KeyShare)| {
        let mut key = key.clone();
        change(&mut key);
        key
    };
    let mut others: Vec<_> = variants()
        .map(|other| changed(&|key| key.public_key = PublicKey::from_bytes(&FAST, &other)))
        .collect();
    others.extend([changed(&|key| key.public_key.params = SHORT), changed(&|key| key.me = 2)]);

    let pads = |key: &KeyShare, seed, sid| Seed(seed).expand(key, &sid, 0..40);
    let mut all = pads(&key, [0; 32], [0; 32]);
    assert_eq!(Seed([0; 32]).expand(&key, &[0; 32], 13..29), all[13..29]);
    all.extend(variants().flat_map(|x| [pads(&key, x, [0; 32]), pads(&key, [0; 32], x)].concat()));
    all.extend(others.iter().flat_map(|key| pads(key, [0; 32], [0; 32])));
    assert!(all_distinct(&all));

    let among = |signers: &[u8], key: &KeyShare, sid, quorum, digest| {
        blocks(&key.mask(1, &sid, signers, PartySet::from_bytes(quorum), &digest).bytes::<160>())
    };
    let mask = |key: &KeyShare, sid, quorum, digest| among(&[0, 1], key, sid, quorum, digest);
    let mut all = mask(&key, [0; 32], [0; 4], [0; 32]);
    all.extend([&[0, 2][..], &[1, 1], &[0, 1, 2]].map(|x| among(x, &key, [0; 32], [0; 4], [0; 32])).concat());
    // Both ends of a pair compute the same mask.
    others.pop();
    all.extend(
        variants().flat_map(|x| [mask(&key, x, [0; 4], [0; 32]), mask(&key, [0; 32], [0; 4], x)].concat()),
    );
    all.extend(variants().flat_map(|x| mask(&key, [0; 32], x, [0; 32])));
    others.extend(variants().map(|x| changed(&|key| key.pair_keys[1] = x)));
    all.extend(others.iter().flat_map(|key| mask(key, [0; 32], [0; 4], [0; 32])));
    assert!(all_distinct(&all));
}

#[test]
fn a_memory_store_compares_whole_digests_and_stays_in_its_process() {
    unsafe extern "C" {
        fn fork() -> i32;
        safe fn _exit(status: i32) -> !;
        safe fn waitpid(child: i32, status: &mut i32, options: i32) -> i32;
    }
    let store = MemoryStore::new(&split(&SecretKey::generate(&FAST), 2, 3).unwrap()[0]);
    store.insert(&[([0; 32], vec![1].into())]).unwrap();
    store.bind([0; 32], [0; 32]).unwrap();
    assert!(variants().all(|digest| refused(store.bind([0; 32], digest))));
    // SAFETY: the child takes no lock but the allocator's, which glibc resets, and then exits.
    let (child, mut status) = (unsafe { fork() }, -1);
    if child == 0 {
        _exit(store.owner().is_ok().into());
    }
    assert_eq!((waitpid(child, &mut status, 0), status), (child, 0));
}

#[test]
fn records_of_other_sources_and_damaged_key_files_are_refused() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let (store, batch) =
        run(3, |abb| prepare(abb, &keys, &request(PartySet::all(3), 1)).unwrap()).remove(0).0;
    let own = crate::sources();
    for other in [[own[0], b"0123456789abcdef"], [b"0123456789abcdef", own[1]]] {
        OTHER_SOURCES.set(Some(other));
        assert!(refused(Record::load(&keys[0], &store, &crate::sources(), batch[0].sid)));
    }
    OTHER_SOURCES.set(None);
    assert!(Record::load(&keys[0], &store, &crate::sources(), batch[0].sid).is_ok());
    let record = || store.read(batch[0].sid).unwrap();
    assert!(refused(store.insert(&[(batch[0].sid, record())])));
    assert!(refused(store.insert(&[([1; 32], record()), ([1; 32], record())])));

    let file = keys[0].to_bytes();
    for position in 0..file.len() {
        let mut damaged = file.to_vec();
        damaged[position] ^= 1;
        assert!(KeyShare::from_bytes(&damaged).is_err() && KeyShare::from_bytes(&file[..position]).is_err());
    }
}

#[test]
fn keys_stores_and_channels_must_belong_together() {
    let secret = SecretKey::generate(&FAST);
    let [keys, others] = [(); 2].map(|()| split(&secret, 2, 3).unwrap());
    let request = request(PartySet::all(3), 1);
    let all_refuse = |parties, protocol: &(dyn Fn(&mut Recorder, usize) -> bool + Sync)| {
        let results = run(parties, |abb| {
            let me = abb.net().me();
            protocol(abb, me)
        });
        assert!(results.iter().all(|result| result.0));
    };
    let own_store = |abb: &mut Recorder, key| refused(presign(abb, key, &MemoryStore::new(key), &request));
    all_refuse(3, &|abb, me| own_store(abb, &keys[(me + 1) % 3]));
    all_refuse(2, &|abb, me| own_store(abb, &keys[me]));
    all_refuse(3, &|abb, me| refused(presign(abb, &keys[me], &MemoryStore::new(&others[me]), &request)));
    all_refuse(3, &|abb, me| refused(confirm(abb.net(), &keys[(me + 1) % 3])));
    all_refuse(3, &|abb, me| {
        let share = if me == 2 { &others[me] } else { &keys[me] };
        fails(&confirm(abb.net(), share), "confirmation of the public key")
    });

    let prepared = run(3, |abb| prepare(abb, &keys, &Request { count: 2, ..request }).unwrap());
    let prepared: Vec<_> = prepared.into_iter().map(|run| run.0).collect();
    let order = Order { sid: prepared[0].1[0].sid, quorum: PartySet::all(2), message: b"m" };
    let attempt = |abb: &mut Recorder, party: usize, index: usize| {
        let (store, batch) = &prepared[party];
        refused(sign(abb.net(), &keys[party], store, &batch[index], &order)) && store.unused().unwrap() == 2
    };
    all_refuse(3, &|abb, me| attempt(abb, me, 0));
    all_refuse(2, &|abb, me| attempt(abb, 1 - me, 0));
    all_refuse(2, &|abb, me| attempt(abb, me, 1));
}

/// The sizes and the default setting that the paper quotes.
#[test]
fn stored_sizes_and_masked_levels() {
    for (params, public) in [(&FAST, 6309), (&SHORT, 5861)] {
        let keys = split(&SecretKey::generate(params), 2, 3).unwrap();
        let request = Request { round_price: RoundPrice::LOW, ..request(PartySet::all(3), 1) };
        let ((store, batch), abb) = run(3, |abb| prepare(abb, &keys, &request).unwrap()).remove(0);
        assert_eq!((store.read(batch[0].sid).unwrap().len(), batch[0].to_bytes().len()), (453, public));
        // Seven levels of inner nodes, each with ten layers of S-boxes.
        assert_eq!(abb.masked_products, 70);
    }
}
