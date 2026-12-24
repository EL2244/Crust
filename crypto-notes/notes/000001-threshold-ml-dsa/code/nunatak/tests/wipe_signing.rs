//! No freed heap block holds a pair key, a piece of the key, a value of a batch that of_batch lists or a digest of the
//! dealer's proof, after a refused Party::new or store (with the feature cheat), a batch whose first body E2 refuses, a batch
//! that stops midway, a batch that ends, signing, and the drop of the parties. None holds a response that was not
//! sent, or a sum of responses, of an attempt that closes, is rejected, is released or is skipped, also where a
//! refusal keeps message 2, 3 or 4 from leaving. The search takes the first 16 bytes of each value, or 16 small values.
#![allow(unsafe_code)]
mod common;

use common::World;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::ring::{add, mul, multiply};
use mldsa::{PublicKey, Set};
use nunatak::adder::{Planes, Side};
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::Share;
use nunatak::params::{COMMIT_LEN, LEVELS, NONCE_LEN};
use nunatak::party::Party;
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::{Abort, Roles, engine, tags};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// The most values sought.
const MOST: usize = 256;

/// The values sought, by name, and for each pair of first bytes whether a value starts with it.
struct Sought {
    values: Vec<(String, Vec<u8>)>,
    starts: Vec<bool>,
}

static SOUGHT: OnceLock<Sought> = OnceLock::new();
static FOUND: [AtomicU32; MOST] = [const { AtomicU32::new(0) }; MOST];

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(sought) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            for (at, w) in bytes.windows(16).enumerate() {
                if sought.starts[w[0] as usize | (w[1] as usize) << 8] {
                    for (i, value) in sought.values.iter().enumerate() {
                        if bytes[at..].starts_with(&value.1) {
                            FOUND[i].fetch_add(1, Relaxed);
                        }
                    }
                }
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// The names of the values found since the last call.
fn found() -> Vec<&'static str> {
    let values = &SOUGHT.get().unwrap().values;
    (0..values.len()).filter(|&i| FOUND[i].swap(0, Relaxed) > 0).map(|i| values[i].0.as_str()).collect()
}

/// The first 16 bytes of words as they lie in memory.
fn words<const N: usize, T: Copy>(values: &[T], bytes: fn(T) -> [u8; N]) -> Vec<u8> {
    values[..16 / N].iter().flat_map(|&v| bytes(v)).collect()
}

/// Sixteen small values as words, from the first that is not zero, since four of them have too few bits.
fn small_words(values: &[u8]) -> Vec<u8> {
    values.iter().skip_while(|&&v| v == 0).take(16).flat_map(|&v| (v as u32).to_le_bytes()).collect()
}

/// The first 16 bytes of a stream of seed J.
fn head(key: &Key, sid: &Sid, label: &[u8]) -> Vec<u8> {
    let mut out = vec![0; 16];
    hash::stream(key, sid, label, 0).squeeze(&mut out);
    out
}

/// The key material: the shares of an import, and plain copies of the pair keys and the three pieces of s1 and of s2.
struct Material {
    shares: Vec<Share>,
    pair: [Key; 3],
    s1: [Vec<u32>; 3],
    s2: [Vec<u32>; 3],
    pk: Vec<u8>,
}

/// An imported stock key.
fn material(seeds: Seeds) -> Material {
    let (pk, shares) = common::imported(&mut Meter::new(3), seeds);
    let shares = shares.unwrap();
    let holder = |j: usize| &shares[(j + 1) % 3];
    let pair = [0, 1, 2].map(|j| holder(j).keys()[j]);
    let s1 = [0, 1, 2].map(|j| holder(j).s1()[j].clone());
    let s2 = [0, 1, 2].map(|j| holder(j).s2()[j].clone());
    Material { shares, pair, s1, s2, pk }
}

/// The three parties.
fn parties(m: &Material) -> Vec<Party> {
    m.shares.iter().map(|share| Party::from_share(share).unwrap()).collect()
}

/// The name of the batch that World::batch runs at this counter with four fresh nonces.
fn sid_of(m: &Material, seeds: Seeds, roles: Roles, counter: u64) -> Sid {
    let public = PublicKey::expand(Set::MlDsa65, &m.pk).unwrap();
    let n1 = hash::hedge(&seeds.get("n1", roles.first, counter), counter, &m.pair[roles.a()]);
    let n2 = hash::hedge(&seeds.get("n2", roles.second, counter), counter, &m.pair[roles.b()]);
    let plan = engine::Plan { roles, fresh: 4, old: Vec::new(), attempts: vec![0, 1, 2, 3] };
    hash::sid(&engine::request(&public.tr, &plan, &n1, &n2))
}

/// The kinds of items of signing messages.
const OPEN: u8 = 1;
const CLOSE: u8 = 2;
const ANSWER: u8 = 3;
const RELEASE: u8 = 4;
const REJECT: u8 = 5;
const SKIP: u8 = 6;

/// The items of a signing message other than starts, each as its kind, its attempt and its body.
fn items(message: &[u8]) -> Vec<(u8, usize, &[u8])> {
    let number = |at: usize| u32::from_le_bytes(message[at..at + 4].try_into().unwrap()) as usize;
    let (mut out, mut at) = (Vec::new(), 5);
    while at < message.len() {
        let head = if message[at] == 0 { 69 } else { 5 };
        let end = at + head + 4 + number(at + head);
        if head == 5 {
            out.push((message[at], number(at + 1), &message[at + 9..end]));
        }
        at = end;
    }
    out
}

/// Signs the empty message, two attempts at a time. Signing message number change, if any, has its last bit changed.
/// It gives the result and the messages of signing.
fn sign(world: &mut World, roles: Roles, change: usize) -> (Result<Vec<u8>, Abort>, Vec<Vec<u8>>) {
    let (mut meter, log) = (Meter::new(3), Rc::new(RefCell::new(Vec::new())));
    let seen = log.clone();
    meter.tamper(move |hop, mut message| {
        if hop.phase == Phase::Online {
            if seen.borrow().len() == change {
                *message.last_mut().unwrap() ^= 1;
            }
            seen.borrow_mut().push(message.clone());
        }
        Some(message)
    });
    let result = world.sign(&mut meter, roles, b"", b"", 2, 4);
    (result, log.take())
}

/// The first 16 bytes of values at this many bits each, as messages hold them.
fn packed(values: &[u32], bits: u32) -> Vec<u8> {
    let bit = |i: u32| (values[(i / bits) as usize] >> (i % bits) & 1) as u8;
    (0..16).map(|k| (0..8).map(|i| bit(8 * k + i) << i).sum()).collect()
}

/// The counter of a batch whose four attempts end in all four ways, from runs on the same seeds: in the first set
/// one closes and one is rejected, and in the second one is released and one skipped. It lists the responses of each
/// attempt, as words and packed, and their sums, and holds them against the messages and the signature. It gives the
/// counter and the number of the rejected attempt.
fn of_signature(m: &Material, seeds: Seeds, roles: Roles, out: &mut Vec<(String, Vec<u8>)>) -> (u64, usize) {
    let run = |counter: u64| {
        let mut world =
            World { parties: parties(m), seeds, counter: counter - 1, relayed: [0; 2], pk: m.pk.clone() };
        let (signature, log) = sign(&mut world, roles, usize::MAX);
        let kinds = |k: usize| log.get(k).map(|m| items(m).iter().map(|item| item.0).collect::<Vec<u8>>());
        let first = [Some(vec![OPEN, CLOSE]), Some(vec![CLOSE, OPEN])].contains(&kinds(2));
        let all = first && kinds(3) == Some(vec![REJECT]) && kinds(7) == Some(vec![RELEASE, SKIP]);
        (world.counter == counter && all).then(|| (counter, signature.unwrap(), log))
    };
    let (counter, signature, log) = (FROM..).find_map(run).unwrap();
    let (sid, public) = (sid_of(m, seeds, roles, counter), PublicKey::expand(Set::MlDsa65, &m.pk).unwrap());
    let mu = mldsa::hash::mu_internal(&public.tr, &[0, 0]);
    let named = [roles.a(), roles.b(), roles.c()];
    for j in 0..4 {
        let nonces = named.map(|p| NoncePiece::expand(&m.pair[p], &sid, j));
        let top = |indices: [Vec<u32>; 3], low: u32, mask: u32| -> Vec<u32> {
            let sum = |i: usize| 1 + indices[0][i] + indices[1][i] + indices[2][i];
            (0..indices[0].len()).map(|i| sum(i) >> low & mask).collect()
        };
        let g: Vec<u8> =
            top(nonces.each_ref().map(|n| n.indices()), 16, 7).iter().map(|&v| v as u8).collect();
        let x = [0, 1, 2].map(|k| {
            let attempt = AttemptPiece::expand(&m.pair[named[k]], &sid, j);
            let w = pieces::commitment(&public.a, &nonces[k], &attempt, (k == 2).then_some(&g[..]));
            pieces::commit_x(&w, &attempt.dither2, k == 2)
        });
        let w1 = top(x.each_ref().map(|x| pieces::commit_indices(x, None)), 14, 15);
        let mut rows = [[0; 256]; mldsa::MAX_K];
        (0..w1.len()).for_each(|i| rows[i / 256][i % 256] = w1[i]);
        let c_tilde = mldsa::hash::commitment_hash(Set::MlDsa65, &mu, &rows);
        assert_eq!(c_tilde[..48] == signature[..48], j == 2);
        let c = mldsa::sample::challenge(Set::MlDsa65, &c_tilde);
        let shifted = |xi: &[u32], s: &[u32], f: u32| -> Vec<u32> {
            let cs = multiply(&c, &s[..256].try_into().unwrap());
            (0..32).map(|i| add(xi[i], mul(f, cs[i]))).collect()
        };
        let psi = [0, 1, 2].map(|k| shifted(&nonces[k].xi(), &m.s1[named[k]], 8));
        let psi2 = [0, 1, 2].map(|k| shifted(&pieces::commit_xi(&x[k]), &m.s2[named[k]], mldsa::Q - 16));
        let sum = |a: &[u32], b: &[u32], c: &[u32]| -> Vec<u32> {
            (0..4).map(|i| add(add(a[i], b[i]), c[i])).collect()
        };
        let high: Vec<u32> = psi2[1].iter().map(|v| v >> 7 << 7).collect();
        let bottom = sum(&psi2[0], &psi2[2], &high);
        let (tops, low): (Vec<u32>, Vec<u32>) = psi2[1].iter().map(|v| (v >> 7, v & 127)).unzip();
        let (ka, kb) = (&m.pair[named[0]], &m.pair[named[1]]);
        let (eta, key) = ([ka, kb].map(|key| pieces::eta(key, &sid, j)), engine::eta_key(ka, &sid, j));
        let tag = tags::field_bytes(&tags::eta_tag(&key.0, &key.1, &eta[1]));
        let masked: Vec<u8> = (0..16).map(|i| (w1[i] as u8 + eta[0][i] + eta[1][i]) & 15).collect();
        let raw: Vec<u32> =
            AttemptPiece::expand(kb, &sid, j).mask.iter().map(|&v| (v + 171) as u32).collect();
        for (kind, at, body) in log.iter().flat_map(|m| items(m)) {
            if kind == ANSWER && at == j as usize {
                assert!(body[768..800] == tag && body[800..816] == packed(&tops, 16));
            } else if kind == OPEN && at == j as usize {
                assert!(body[..16] == packed(&psi2[0], 23) && body[4416..4432] == packed(&psi[0], 23));
            } else if kind == RELEASE && at == j as usize {
                assert!(body[1..17] == packed(&low, 7) && body[1345..1361] == packed(&psi[1], 23));
                assert!(body[5532..5548] == packed(&raw, 9));
            }
        }
        let mut add = |name: &str, value: Vec<u8>| out.push((format!("{name} of attempt {j}"), value));
        for (k, name) in ["A", "B", "C"].iter().enumerate() {
            add(&format!("psi_{name}"), words(&psi[k], u32::to_le_bytes));
            add(&format!("psi'_{name}"), words(&psi2[k], u32::to_le_bytes));
        }
        add("packed psi_A", packed(&psi[0], 23));
        add("packed psi'_A", packed(&psi2[0], 23));
        add("packed psi_B", packed(&psi[1], 23));
        for (name, values, bits) in [("top bits", &tops, 16), ("low bits", &low, 7), ("m_B + 171", &raw, 9)] {
            add(name, words(values, u32::to_le_bytes));
            add(&format!("packed {name}"), packed(values, bits));
        }
        for (name, values, bits) in [("eta_B", &eta[1], 4), ("u_B", &nonces[1].dither, 3)] {
            add(name, small_words(values));
            add(
                &format!("packed {name}"),
                packed(&values.iter().map(|&v| v as u32).collect::<Vec<_>>(), bits),
            );
        }
        add("packed tag on eta_B", words(&tag, u8::to_le_bytes));
        add("w1 under eta", words(&masked, u8::to_le_bytes));
        add("psi", words(&sum(&psi[0], &psi[1], &psi[2]), u32::to_le_bytes));
        add("psi'", words(&sum(&psi2[0], &psi2[1], &psi2[2]), u32::to_le_bytes));
        add("the least psi'", words(&bottom, u32::to_le_bytes));
        add("the most psi'", words(&bottom.iter().map(|v| v + 127).collect::<Vec<_>>(), u32::to_le_bytes));
    }
    (counter, items(&log[3])[0].1)
}

/// The counter at which the search of of_signature starts. About one batch in 170 fits, and this one does.
const FROM: u64 = 265;

/// Checks that the values found since the last call have left in a message: E2's answer in the first attempts, up to
/// answered, E1's responses in the opened ones, and E2's release. Their packed forms must be found.
fn only_sent(answered: usize, opened: &[usize], released: &[usize], case: &str) {
    let answered: Vec<usize> = (0..answered).collect();
    let sent = [
        (&answered[..], &["top bits", "eta_B", "tag on eta_B"][..]),
        (opened, &["psi_A", "psi'_A"]),
        (released, &["psi_B", "low bits", "u_B", "m_B + 171"]),
    ];
    let mut seen = found();
    for (value, j) in sent.iter().flat_map(|s| s.1.iter().flat_map(|v| s.0.iter().map(move |j| (v, j)))) {
        let (plain, packed) = (format!("{value} of attempt {j}"), format!("packed {value} of attempt {j}"));
        assert!(seen.contains(&packed.as_str()), "{case}: the search misses {packed}");
        seen.retain(|name| *name != plain && *name != packed);
    }
    // E1 joins the top bits and the low bits of a release.
    seen.retain(|name| !released.iter().any(|j| *name == format!("psi'_B of attempt {j}")));
    assert_eq!(seen, Vec::<&str>::new(), "{case}");
}

/// The first and the last digest of the dealer's proof in the batch at this counter, from the dealer's reply in a
/// run on the same seeds. They open E1's part, after its length.
fn of_proof(m: &Material, seeds: Seeds, roles: Roles, counter: u64, out: &mut Vec<(String, Vec<u8>)>) {
    let mut world =
        World { parties: parties(m), seeds, counter: counter - 1, relayed: [0; 2], pk: m.pk.clone() };
    let (mut meter, reply) = (Meter::new(3), Rc::new(RefCell::new(Vec::new())));
    let seen = reply.clone();
    meter.tamper(move |hop, message| {
        if hop.party == roles.dealer && hop.from_party {
            *seen.borrow_mut() = message.clone();
        }
        Some(message)
    });
    world.batch(&mut meter, roles, 4).unwrap();
    let mut pad = [0; 64 * (LEVELS + 1)];
    hash::stream(&m.pair[roles.a()], &sid_of(m, seeds, roles, counter), b"nunatak/dealer", 0)
        .squeeze(&mut pad);
    for i in [0, LEVELS] {
        let digest = (0..16).map(|k| reply.borrow()[4 + 64 * i + k] ^ pad[64 * i + k]).collect();
        out.push((format!("digest {i} of the proof of batch {counter}"), digest));
    }
}

/// The secrets of the batch at this counter.
fn of_batch(m: &Material, seeds: Seeds, roles: Roles, counter: u64, out: &mut Vec<(String, Vec<u8>)>) {
    let (ka, kb, kc) = (&m.pair[roles.a()], &m.pair[roles.b()], &m.pair[roles.c()]);
    let public = PublicKey::expand(Set::MlDsa65, &m.pk).unwrap();
    let sid = sid_of(m, seeds, roles, counter);
    let mut add = |name: &str, value: Vec<u8>| out.push((format!("{name} of batch {counter}"), value));
    let (nonce, attempt) = (NoncePiece::expand(ka, &sid, 0), AttemptPiece::expand(ka, &sid, 0));
    add("Y_A", words(&nonce.y, u32::to_le_bytes));
    add("xi_A", words(&nonce.xi(), u32::to_le_bytes));
    add("the indices of X_A", words(&nonce.indices(), u32::to_le_bytes));
    let all: Vec<u32> = (0..4).flat_map(|j| NoncePiece::expand(ka, &sid, j).indices()).collect();
    add("the planes of X_A", words(&Planes::slice(&all, Side::Nonce.width()).data, u64::to_le_bytes));
    let w = pieces::commitment(&public.a, &nonce, &attempt, None);
    let x = pieces::commit_x(&w, &attempt.dither2, false);
    add("W_A", words(&w, u32::to_le_bytes));
    add("X'_A", words(&x, u64::to_le_bytes));
    add("xi'_A", words(&pieces::commit_xi(&x), u32::to_le_bytes));
    let mut g = [1u32; 16];
    for key in [ka, kb, kc] {
        let indices = NoncePiece::expand(key, &sid, 0).indices();
        (0..16).for_each(|i| g[i] += indices[i]);
    }
    add("g", words(&g.iter().map(|s| (s >> 16 & 7) as u8).collect::<Vec<u8>>(), u8::to_le_bytes));
    let masks = tags::key_masks(kb, &sid);
    let key_tags = tags::key_tags(&tags::Chi::of(kb, &sid), &masks, &m.s1[roles.a()], &m.s2[roles.a()]);
    let mut encoded = Vec::new();
    tags::encode(&key_tags[0], &mut encoded);
    add("a key tag", words(&key_tags[0], u32::to_le_bytes));
    add("an encoded key tag", words(&encoded, u8::to_le_bytes));
    add("E1's chi", words(&hash::chi(ka, &sid), u32::to_le_bytes));
    add("E2's chi", words(&hash::chi(kb, &sid), u32::to_le_bytes));
    add("a key mask", words(&masks[0], u32::to_le_bytes));
    let (chi, (mask, mask2)) = (tags::Chi::of(kb, &sid), tags::tag_masks(kb, &sid, 0));
    let nonce_tag = tags::plus(&chi.apply(&nonce.xi(), &[0; COMMIT_LEN]), &mask);
    let commit_tag = tags::plus(&chi.apply(&[0; NONCE_LEN], &pieces::commit_xi(&x)), &mask2);
    add("a tag mask", words(&mask, u32::to_le_bytes));
    add("a second tag mask", words(&mask2, u32::to_le_bytes));
    add("the tag on xi_A", words(&nonce_tag, u32::to_le_bytes));
    add("the tag on xi'_A", words(&commit_tag, u32::to_le_bytes));
    add("u_A", words(&nonce.dither, u8::to_le_bytes));
    add("m_A", words(&attempt.mask, i32::to_le_bytes));
    add("eta_A", words(&pieces::eta(ka, &sid, 0), u8::to_le_bytes));
    add("the key of the eta tag", words(&hash::eta_key(kb, &sid, 0).0, u8::to_le_bytes));
    add("the mask of the eta tag", words(&hash::eta_key(kb, &sid, 0).1, u8::to_le_bytes));
    add("the key of signing's MACs", words(&hash::online_mac_key(kc, &sid), u8::to_le_bytes));
    add("the key of the exchange's MACs", head(kc, &sid, b"nunatak/exchange-mac"));
    add("the salt of the dealer's digests", head(kb, &sid, b"nunatak/salt"));
    add("the seed of E1's weights", head(kb, &sid, b"nunatak/coins-first"));
    add("the key of E1's coin tags", head(ka, &sid, b"nunatak/coin-keys-first"));
    add("the pad of E1's part", head(ka, &sid, b"nunatak/dealer"));
}

#[test]
fn keys_pieces_and_a_batchs_secrets_leave_no_copy() {
    let seeds = Seeds::Fixed("wipe-signing");
    let roles = Roles::new(2, 0, 1).unwrap();
    let m = material(seeds);
    let mut values = Vec::new();
    for j in 0..3 {
        values.push((format!("pair key {j}"), words(&m.pair[j], u8::to_le_bytes)));
        values.push((format!("piece {j} of s1"), words(&m.s1[j], u32::to_le_bytes)));
        values.push((format!("piece {j} of s2"), words(&m.s2[j], u32::to_le_bytes)));
    }
    let (signs, rejected) = of_signature(&m, seeds, roles, &mut values);
    for counter in [1, 2, signs] {
        of_batch(&m, seeds, roles, counter, &mut values);
        of_proof(&m, seeds, roles, counter, &mut values);
    }
    assert!(values.len() <= MOST);
    let mut starts = vec![false; 1 << 16];
    for value in &values {
        starts[value.1[0] as usize | (value.1[1] as usize) << 8] = true;
    }
    #[cfg(feature = "cheat")]
    let (mut short, mut high) = (material(seeds).shares.remove(0), material(seeds).shares.remove(0));
    // The test's own copies leave the stack, since the unset parts of a new party take along what lay under them.
    drop(mldsa::wipe::StackWipe::<{ 1 << 20 }>);
    let at = |counter| World { parties: parties(&m), seeds, counter, relayed: [0; 2], pk: m.pk.clone() };
    let (mut world, mut refused, mut unopened, mut unreleased, mut unanswered) =
        (at(0), at(1), at(signs - 1), at(signs - 1), at(signs - 1));
    assert!(SOUGHT.set(Sought { values, starts }).is_ok());

    // Only the hook can cut t0 short, or raise a value to q.
    #[cfg(feature = "cheat")]
    {
        short.fields().t0.pop();
        assert!(Party::from_share(&short).is_none());
        drop(short);
        assert_eq!(found(), Vec::<&str>::new(), "a refused Party::new");
        high.fields().s2[2][7] = mldsa::Q;
        assert!(high.encode().is_none());
        drop(high);
        assert_eq!(found(), Vec::<&str>::new(), "a refused store");
    }

    // E2 refuses E1's first body, the second message to it, after it has formed the digests of the dealer's proof.
    let mut meter = Meter::new(3);
    let mut messages = 0;
    meter.tamper(move |hop, mut message| {
        if hop.party == 1 && !hop.from_party {
            messages += 1;
            if messages == 2 {
                *message.last_mut().unwrap() ^= 1;
            }
        }
        Some(message)
    });
    assert_eq!(refused.batch(&mut meter, roles, 4), Err(Abort::Mac));
    drop(refused);
    assert_eq!(found(), Vec::<&str>::new(), "a refused first body");

    // The first batch stops at a changed bit in E2's twentieth reply, after the openings and within the proofs.
    let mut meter = Meter::new(3);
    let mut replies = 0;
    meter.tamper(move |hop, mut message| {
        if hop.party == 1 && hop.from_party {
            replies += 1;
            if replies == 20 {
                message[0] ^= 1;
            }
        }
        Some(message)
    });
    assert!(world.batch(&mut meter, roles, 4).is_err());
    world.parties[0].abandon();
    world.parties[1].abandon();
    assert_eq!(found(), Vec::<&str>::new(), "a batch that stops");

    world.counter = signs - 1;
    world.batch(&mut Meter::new(3), roles, 4).unwrap();
    assert_eq!(found(), Vec::<&str>::new(), "a batch that ends");
    assert!(sign(&mut world, roles, usize::MAX).0.is_ok());
    assert_eq!(world.counter, signs);
    only_sent(4, &[rejected, 2, 3], &[2], "signing");
    drop(world);
    assert_eq!(found(), Vec::<&str>::new(), "the drop of the parties");

    // E2 forms its answer on attempt 2, refuses the start of attempt 3, and sends nothing.
    assert_eq!(sign(&mut unanswered, roles, 4).0, Err(Abort::Mac));
    drop(unanswered);
    only_sent(2, &[rejected], &[], "an answer that does not leave");

    // E1 forms message 3 of attempt 2, refuses the answer on attempt 3, and sends nothing.
    assert_eq!(sign(&mut unopened, roles, 5).0, Err(Abort::Mac));
    drop(unopened);
    only_sent(4, &[rejected], &[], "a message 3 that does not leave");

    // E2 forms the release of attempt 2, refuses message 3 of attempt 3, and sends nothing.
    assert_eq!(sign(&mut unreleased, roles, 6).0, Err(Abort::Mac));
    drop(unreleased);
    only_sent(4, &[rejected, 2, 3], &[], "a release that does not leave");

    // The controls: plain copies are found.
    drop(m);
    assert_eq!(found().len(), 6);
    for value in &SOUGHT.get().unwrap().values {
        drop(std::hint::black_box(value.1.to_vec()));
        assert!(found().contains(&value.0.as_str()));
    }
}
