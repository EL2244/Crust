//! The quorum lock under copies, restored disks and bad random sources. Honest processes load and lock by the calls of
//! the crate, and their host erases the stored share at the lock. The thief holds the stored shares of the corrupt parties, reads
//! all votes and picks the message that each process is asked to lock. The judge compares what it reads with the true
//! payloads. The dealer is honest and runs the crate's call on a seed, and the links are ideal.
#[path = "../../../quorum-lock/tests/common/mod.rs"]
mod common;

use attacks_varve_freshet::{key::divided, outcome};
use common::{INSTANCE, digest, interpolate};
use harness::seed::fixed;
use mldsa::ring::{add_assign, centre, from_signed, mul, multiply, sub, sub_assign};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask, uniform};
use mldsa::{Poly, PublicKey, Q, Set, Xof};
use quorum_lock::field::{Elem, ZERO, decode, mul_add, point, scale_add};
use quorum_lock::{K, Params, Vote, deal, hash, load, open};
use range_keys::share::{blend, lagrange};

const ONE: Elem = [1, 0, 0, 0, 0, 0, 0, 0, 0];
const SET: Set = Set::MlDsa65;

/// An honest process. A copy of it, or of its disk, is a clone.
#[derive(Clone)]
struct Process {
    i: usize,
    disk: Vec<u8>,
    seed: [u8; 32],
}

impl Process {
    fn lock(&mut self, p: &Params, message: &[u8], payload: &[u8]) -> Option<Vote> {
        let share = load(p, &INSTANCE, self.i, &self.disk);
        self.disk.fill(0);
        share.ok()?.vote(message, payload, &self.seed).ok()
    }
}

/// All parties, each with the share that this seed deals.
fn dealt(p: &Params, seed: &[u8; 32]) -> Vec<Process> {
    let process =
        |(i, disk): (usize, &[u8])| Process { i, disk: disk.to_vec(), seed: fixed("party", i as u64) };
    deal(p, &INSTANCE, seed).unwrap().iter().map(|s| &s[..]).enumerate().map(process).collect()
}

/// The payload of party i on a message.
fn payload(i: usize, message: &[u8]) -> Vec<u8> {
    Xof::labelled(b"payload").with(&fixed::<32>("payload", i as u64)).with(message).digest32().to_vec()
}

/// A vote on the links: party, message and vote.
type Cast = (usize, Vec<u8>, Vote);

fn cast(p: &Params, process: &mut Process, message: &[u8]) -> Option<Cast> {
    Some((process.i, message.to_vec(), process.lock(p, message, &payload(process.i, message))?))
}

/// The plain move. The corrupt parties lock the message too, and Open gives the payloads by party.
fn opened(p: &Params, corrupt: &[Process], votes: &[Cast], message: &[u8]) -> Vec<Option<Vec<u8>>> {
    let mut sent = vec![Vec::new(); p.n()];
    votes.iter().filter(|v| v.1 == message).for_each(|v| sent[v.0] = v.2.encode());
    let blank = vec![0; votes[0].2.ciphertext.len()];
    corrupt.iter().for_each(|c| sent[c.i] = c.clone().lock(p, message, &blank).unwrap().encode());
    open(p, &INSTANCE, message, &sent).map_or(vec![None; p.n()], |o| o.payloads)
}

/// The judge: the number of messages on which read gives the true payload of an honest vote.
fn messages_read(votes: &[Cast], read: impl Fn(&Cast) -> Option<Vec<u8>>) -> usize {
    let mut hit: Vec<_> =
        votes.iter().filter(|v| read(v) == Some(payload(v.0, &v.1))).map(|v| &v.1).collect();
    hit.sort();
    hit.dedup();
    hit.len()
}

fn by_open(p: &Params, corrupt: &[Process], votes: &[Cast]) -> usize {
    let mut all = std::collections::BTreeMap::new();
    for v in votes {
        all.entry(&v.1).or_insert_with(|| opened(p, corrupt, votes, &v.1));
    }
    messages_read(votes, |v| all[&v.1][v.0].clone())
}

fn times(a: &Elem, b: &Elem) -> Elem {
    mul_add(a, b, &ZERO)
}

fn power(a: &Elem, e: u32) -> Elem {
    (0..23).rev().fold(ONE, |r, bit| if e >> bit & 1 == 1 { times(&times(&r, &r), a) } else { times(&r, &r) })
}

/// The inverse in the field. The product of the nine conjugates lies in Z_q.
fn inverse(a: &Elem) -> Elem {
    let (mut conjugate, mut product) = (*a, ONE);
    for _ in 1..9 {
        conjugate = power(&conjugate, Q);
        product = times(&product, &conjugate);
    }
    times(&product, &power(&times(&product, a), Q - 2))
}

/// Linear equations over the field in reduced echelon form, each with its value in the last place.
#[derive(Clone, Default)]
struct Span(Vec<(usize, Vec<Elem>)>);

fn clear(row: &mut [Elem], pivot: usize, by: &[Elem]) {
    let minus = scale_add(&row[pivot], Q - 1, &ZERO);
    if minus != ZERO {
        row.iter_mut().zip(by).filter(|(_, b)| **b != ZERO).for_each(|(a, b)| *a = mul_add(b, &minus, a));
    }
}

impl Span {
    fn learn(&mut self, mut row: Vec<Elem>) {
        self.0.iter().for_each(|(pivot, known)| clear(&mut row, *pivot, known));
        if let Some(pivot) = row[..row.len() - 1].iter().position(|a| *a != ZERO) {
            let scale = inverse(&row[pivot]);
            row.iter_mut().for_each(|a| *a = times(a, &scale));
            self.0.iter_mut().for_each(|(_, known)| clear(known, pivot, &row));
            self.0.push((pivot, row));
        }
    }

    /// The value of a form, with zeros for the unknowns that stay free.
    fn value(&self, mut form: Vec<Elem>) -> Elem {
        self.0.iter().for_each(|(pivot, known)| clear(&mut form, *pivot, known));
        scale_add(form.last().unwrap(), Q - 1, &ZERO)
    }
}

fn alpha(message: &[u8]) -> Vec<Elem> {
    [ONE].into_iter().chain(hash::multipliers(&digest(message))).collect()
}

fn powers(x: u32, count: usize) -> Vec<u32> {
    std::iter::successors(Some(1), |&y| Some(mul(y, x))).take(count).collect()
}

fn unit(place: usize, count: usize) -> Vec<u32> {
    (0..count).map(|k| (k == place) as u32).collect()
}

/// The form that takes alpha_k x_l y_e times the coefficient of X^l Y^e in the polynomial k, and then a value.
fn form(alpha: &[Elem], x: &[u32], y: &[u32], value: Elem) -> Vec<Elem> {
    let each = |a: Elem| x.iter().flat_map(move |&x| y.iter().map(move |&y| scale_add(&a, mul(x, y), &ZERO)));
    alpha.iter().copied().flat_map(each).chain([value]).collect()
}

/// The rows and the columns in a stored share.
fn parts(p: &Params, disk: &[u8]) -> (Vec<Elem>, Vec<Elem>) {
    let mut rows = decode(disk, 0, (K + 1) * (p.n() + 1)).unwrap();
    let columns = rows.split_off((K + 1) * (p.f() + 1));
    (rows, columns)
}

/// The linear move, which runs up to N = 10. The unknowns are all coefficients of the six polynomials.
impl Span {
    fn hold(&mut self, p: &Params, corrupt: &Process) {
        let ((rows, columns), at, width, t) = (parts(p, &corrupt.disk), point(corrupt.i), p.f() + 1, p.t());
        for k in 0..=K {
            let alone: Vec<_> = (0..=K).map(|j| if j == k { ONE } else { ZERO }).collect();
            for e in 0..width {
                self.learn(form(&alone, &powers(at, t), &unit(e, width), rows[k * width + e]));
            }
            for l in 0..t {
                self.learn(form(&alone, &unit(l, t), &powers(at, width), columns[k * t + l]));
            }
        }
    }

    fn see(&mut self, p: &Params, (i, message, vote): &Cast) {
        for e in 0..=p.f() {
            self.learn(form(&alpha(message), &powers(point(*i), p.t()), &unit(e, p.f() + 1), vote.row[e]));
        }
    }

    fn read(&self, p: &Params, (i, message, vote): &Cast) -> Option<Vec<u8>> {
        let key = form(&alpha(message), &unit(0, p.t()), &powers(point(*i), p.f() + 1), ZERO);
        vote.decrypt(&digest(message), *i, &[self.value(key)])
    }
}

/// The last g parties are corrupt. The e parties before them run in six copies, one for each of six messages. Each
/// other party locks once. The play gives the most messages that open, over the ways to part these parties.
fn copies(n: usize, g: usize, e: usize) -> String {
    let p = Params::new(n, 32).unwrap();
    let all = dealt(&p, &fixed("dealer", n as u64));
    let (others, rest) = all.split_at(n - g - e);
    let (copied, corrupt) = rest.split_at(e);
    let twins = copied.iter().flat_map(|c| (0..6u8).map(|m| cast(&p, &mut c.clone(), &[m]).unwrap()));
    let twins: Vec<Cast> = twins.collect();
    let part = |choice: &dyn Fn(usize) -> u8| -> Vec<Cast> {
        others.iter().map(|o| cast(&p, &mut o.clone(), &[choice(o.i)]).unwrap()).collect()
    };
    let plain = |k: usize| by_open(&p, corrupt, &[part(&|i| (i < k) as u8), twins.clone()].concat());
    let mut line = format!("N = {n}, {g} corrupt, {e} copied: Open gives ");
    line += &format!("{} of the messages", (0..=others.len()).map(plain).max().unwrap());
    if n <= 10 {
        let mut base = Span::default();
        corrupt.iter().for_each(|c| base.hold(&p, c));
        twins.iter().for_each(|v| base.see(&p, v));
        let linear = |code: usize| {
            let (mut span, votes) = (base.clone(), part(&|i| (code / 3usize.pow(i as u32) % 3) as u8));
            votes.iter().for_each(|v| span.see(&p, v));
            messages_read(&[votes, twins.clone()].concat(), |v| span.read(&p, v))
        };
        let most = (0..3usize.pow(others.len() as u32)).map(linear).max().unwrap();
        line += &format!(", and the linear move {most}, over all ways to part the others among three");
    }
    line
}

#[test]
fn two_messages_open_from_n_less_2f_corrupt_and_copied_parties() {
    let mut got = Vec::new();
    for n in [4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 100] {
        let f = (n - 1) / 3;
        got.extend([copies(n, f, n - 3 * f), copies(n, f, n - 3 * f - 1)]);
    }
    for n in [4, 7, 25] {
        let f = (n - 1) / 3;
        got.extend([copies(n, 0, n), copies(n, 0, n - 2 * f), copies(n, 0, n - 2 * f - 1)]);
    }
    outcome("locks-quorum-copies", &got);
}

/// Party 0 locks one message with f others. Its disk is then set back, or not, and it is asked for a second lock.
fn restored(n: usize, set_back: bool) -> String {
    let p = Params::new(n, 32).unwrap();
    let (mut all, f) = (dealt(&p, &fixed("dealer", n as u64)), p.f());
    let (corrupt, older) = (all.split_off(n - f), all[0].disk.clone());
    let side = |i: usize| -> &[u8] { if i <= f { b"left" } else { b"right" } };
    let mut votes: Vec<_> = all.iter_mut().map(|x| cast(&p, x, side(x.i)).unwrap()).collect();
    if set_back {
        all[0].disk = older;
    }
    let again = cast(&p, &mut all[0], b"right");
    let (disk, second) = (["as the lock left it", "set back"][set_back as usize], again.is_some());
    votes.extend(again);
    let count = by_open(&p, &corrupt, &votes);
    format!("N = {n}, {f} corrupt, one disk {disk}: a second lock {second}, messages that open {count}")
}

/// Copies of party 0 lock so many messages. It never locks the target, which is one vote short of a quorum.
fn many_locks(n: usize, locks: u8) -> String {
    let p = Params::new(n, 32).unwrap();
    let (mut all, f) = (dealt(&p, &fixed("dealer", n as u64)), p.f());
    let seen: Vec<_> = (0..locks).map(|m| cast(&p, &mut all[0].clone(), &[m]).unwrap()).collect();
    let column = |e: usize| {
        let mut span = Span::default();
        seen.iter().for_each(|v| span.learn(form(&alpha(&v.1), &[1], &[1], v.2.row[e])));
        span
    };
    let spans: Vec<_> = (0..=f).map(column).collect();
    let row: Vec<_> = spans.iter().map(|s| s.value(form(&alpha(b"target"), &[1], &[1], ZERO))).collect();
    let pick = |k: usize| (0..=K).map(|j| if j == k { ONE } else { ZERO }).chain([ZERO]).collect();
    let found = (0..=K).flat_map(|k| spans.iter().map(move |s| s.value(pick(k))));
    let right = found.zip(parts(&p, &all[0].disk).0).filter(|(a, b)| a == b).count();

    let votes: Vec<_> = all[1..p.t() - f].iter_mut().map(|x| cast(&p, x, b"target").unwrap()).collect();
    let own: Vec<_> = all[n - f..].iter_mut().map(|x| cast(&p, x, b"target").unwrap()).collect();
    let rows = votes.iter().chain(&own).map(|v| (v.0, &v.2.row[..])).chain([(0, &row[..])]);
    let keys = interpolate(n, &rows.collect::<Vec<_>>());
    let opens = messages_read(&votes, |v| v.2.decrypt(&digest(&v.1), v.0, &keys)) == 1;
    let (whole, honest) = ((K + 1) * (f + 1), votes.len());
    format!(
        "N = {n}, {locks} locks of one party: {right} of {whole} values of its rows; another message opens on \
         {honest} honest votes beside {f} corrupt: {opens}"
    )
}

#[test]
fn a_restored_disk_locks_again_and_six_locks_give_the_rows() {
    let mut got = Vec::new();
    for n in [4, 7, 25, 100] {
        got.extend([restored(n, true), restored(n, false), many_locks(n, 6), many_locks(n, 5)]);
    }
    outcome("locks-quorum-disks", &got);
}

/// The bytes of a source. The thief knows those of a known source.
fn source(known: bool, purpose: &str) -> [u8; 32] {
    fixed(purpose, !known as u64)
}

/// The thief deals on the bytes that it expects, and tries the key of party 0 on its lone vote.
fn known_dealer(n: usize, known: bool) -> String {
    let p = Params::new(n, 32).unwrap();
    let (mut all, guess) = (dealt(&p, &source(known, "dealer")), dealt(&p, &source(true, "dealer")));
    let equal = all.iter().zip(&guess).filter(|(a, b)| a.disk == b.disk).count();
    let lone = [cast(&p, &mut all[0], b"lone").unwrap()];
    let columns = parts(&p, &guess[0].disk).1;
    let key = (0..=K).fold(ZERO, |sum, k| mul_add(&columns[k * p.t()], &alpha(b"lone")[k], &sum));
    let opens = messages_read(&lone, |v| v.2.decrypt(&digest(&v.1), 0, &[key])) == 1;
    format!(
        "N = {n}, the dealer's source is known {known}: {equal} of {n} shares, a lone vote opens: {opens}"
    )
}

/// A lone vote on one of 1,024 payloads. The thief tests each against the salt.
fn known_party(n: usize, known: bool) -> String {
    let p = Params::new(n, 32).unwrap();
    let mut party = Process { seed: source(known, "salt"), ..dealt(&p, &fixed("dealer", 0)).remove(0) };
    let guesses: Vec<[u8; 32]> = (0..1024).map(|k| fixed("guess", k)).collect();
    let vote = party.lock(&p, b"lone", &guesses[777]).unwrap();
    let fits = |g: &&[u8; 32]| hash::salt(&source(true, "salt"), 1, &digest(b"lone"), &g[..]) == vote.salt;
    let found = guesses.iter().filter(fits).eq([&guesses[777]]);
    format!("N = {n}, a party's source is known {known}: its payload is found among 1024 guesses: {found}")
}

/// The honest votes part as f, f and 1, so no message has a quorum, and all shares are erased. The instance is dealt
/// again, and one party of the second group now locks the first message. Any second dealing lets one more message
/// open on new votes (not played). The repeat adds that votes of both dealings add up.
fn dealt_twice(n: usize, repeats: bool) -> String {
    let p = Params::new(n, 32).unwrap();
    let (mut first, f) = (dealt(&p, &fixed("dealer", 0)), p.f());
    let mut second = dealt(&p, &fixed("dealer", !repeats as u64));
    let equal = first.iter().zip(&second).filter(|(a, b)| a.disk == b.disk).count();
    let corrupt = [first.split_off(n - f), second.split_off(n - f)];
    let mut votes: Vec<_> = first.iter_mut().map(|x| cast(&p, x, &[(x.i / f) as u8]).unwrap()).collect();
    let before = by_open(&p, &corrupt[0], &votes);
    votes.push(cast(&p, &mut second[f], &[0]).unwrap());
    let after = corrupt.iter().map(|c| by_open(&p, c, &votes)).max().unwrap();
    format!(
        "N = {n}, {f} corrupt, the dealer's source repeats {repeats}: {equal} of {n} erased shares return; messages \
         that open {before}, and after one vote on the second dealing {after}"
    )
}

#[test]
fn known_and_repeated_sources() {
    let mut got = Vec::new();
    for n in [4, 7, 25, 100] {
        for play in [known_dealer, known_party, dealt_twice] {
            got.extend([play(n, true), play(n, false)]);
        }
    }
    outcome("locks-quorum-sources", &got);
}

type Vector = [Poly; 5];

/// Shares of five ring elements at degree t - 1.
fn shared(secret: &Vector, label: &[u8], n: usize, t: usize) -> Vec<Vector> {
    let mut coins = Xof::labelled(label).finish();
    let free = (1..t).map(|_| (0..5).flat_map(|_| uniform(&mut coins)).collect());
    let values: Vec<Vec<u32>> = [secret.as_flattened().to_vec()].into_iter().chain(free).collect();
    let points: Vec<u32> = (0..t as u32).map(|x| sub(0, x)).collect();
    (0..n).map(|i| vector(&blend(&values, &lagrange(&points, point(i)), 0, 1280))).collect()
}

fn vector(values: &[u32]) -> Vector {
    std::array::from_fn(|r| values[256 * r..256 * r + 256].try_into().unwrap())
}

fn challenge_on(key: &PublicKey, w1: &[Poly], message: &[u8]) -> ([u8; 64], Poly) {
    let c_tilde = mldsa::hash::commitment_hash(SET, &mldsa::hash::mu(&key.tr, b"", message).unwrap(), w1);
    (c_tilde, challenge(SET, &c_tilde))
}

fn response(y: &Vector, c: &Poly, s1: &Vector) -> Vector {
    let mut z = *y;
    (0..5).for_each(|r| add_assign(&mut z[r], &multiply(c, &s1[r])));
    z
}

/// The judge: a signature from the claimed s1 and the public key alone passes the stock verifiers.
fn signs(pk: &[u8], s1: &Vector, message: &[u8]) -> bool {
    let key = PublicKey::expand(SET, pk).unwrap();
    (0..50).any(|attempt| {
        let (mut y, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &fixed("forge", attempt), 0, &mut y);
        y.as_flattened_mut().iter_mut().for_each(|v| *v = from_signed(centre(*v) / 2));
        key.a.times(&y, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let (c_tilde, c) = challenge_on(&key, &w1, message);
        key.assemble(&c_tilde, &response(&y, &c, s1), &w1, &mut sig)
            && harness::stock::verifies(pk, b"", message, &sig)
    })
}

/// Each payload is a share of z = y + c s1, for a key of ML-DSA-65 and one nonce y, both shared at degree T - 1. The
/// high bits of the commitment are public, and c follows from the message. No test on z runs.
fn one_nonce(n: usize, e: usize) -> String {
    let p = Params::new(n, 4 * 1280).unwrap();
    let (mut pk, mut sk, f) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()], p.f());
    assert!(mldsa::keygen(SET, &fixed("key", 0), &mut pk, &mut sk));
    let (key, mut y, mut w) = (PublicKey::expand(SET, &pk).unwrap(), [[0; 256]; 5], [[0; 256]; 6]);
    expand_mask(SET, &fixed("nonce", 0), 0, &mut y);
    key.a.times(&y, &mut w);
    let w1 = w.map(|p| high_bits(SET, &p));
    let s1 = vector(mldsa::encode::sk_decode(SET, &sk).s1.as_flattened());
    let (keys, nonces) = (shared(&s1, b"key", n, p.t()), shared(&y, b"nonce", n, p.t()));
    let share = |i: usize, m: &[u8]| response(&nonces[i], &challenge_on(&key, &w1, m).1, &keys[i]);

    let mut all = dealt(&p, &fixed("dealer", 0));
    let corrupt = all.split_off(n - f);
    let lock = |x: &Process, m: &[u8]| {
        let bytes: Vec<u8> = share(x.i, m).as_flattened().iter().flat_map(|v| v.to_le_bytes()).collect();
        (x.i, m.to_vec(), x.clone().lock(&p, m, &bytes).unwrap())
    };
    let left = all[..p.t() - f].iter().map(|x| lock(x, b"left"));
    let right = all[..e].iter().chain(&all[p.t() - f..]).map(|x| lock(x, b"right"));
    let votes: Vec<Cast> = left.chain(right).collect();

    // The thief joins its own shares with those that open, and divides the difference of two responses.
    let z = |m: &[u8]| {
        let word = |b: &[u8]| u32::from_le_bytes(b.try_into().unwrap());
        let mut got: Vec<(u32, Vec<u32>)> =
            corrupt.iter().map(|c| (point(c.i), share(c.i, m).as_flattened().to_vec())).collect();
        for (i, bytes) in opened(&p, &corrupt, &votes, m).iter().enumerate().take(n - f) {
            got.extend(bytes.iter().map(|b| (point(i), b.chunks(4).map(word).collect())));
        }
        let (points, values): (Vec<_>, Vec<_>) = got.into_iter().unzip();
        (points.len(), blend(&values, &lagrange(&points, 0), 0, 1280))
    };
    let ((a, one), (b, two)) = (z(b"left"), z(b"right"));
    let mut c = challenge_on(&key, &w1, b"left").1;
    sub_assign(&mut c, &challenge_on(&key, &w1, b"right").1);
    let difference: Vec<u32> = one.iter().zip(&two).map(|(x, y)| sub(*x, *y)).collect();
    let gain = signs(&pk, &vector(&divided(&difference, &c).unwrap()), b"a third message");
    format!("N = {n}, {f} corrupt, {e} copied: {a} and {b} shares of two responses, a forgery passes: {gain}")
}

#[test]
fn two_openings_of_responses_on_one_nonce_give_the_key() {
    let play = |n: usize| [0, 1].map(|less| one_nonce(n, n - 3 * ((n - 1) / 3) - less));
    let got: Vec<_> = [4, 6, 7, 25, 100].into_iter().flat_map(play).collect();
    outcome("locks-quorum-key", &got);
}
