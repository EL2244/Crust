//! The calls of a party, in key generation and in signing, and the calls on an identity secret clear their stack. Each
//! call runs on a painted stack, which the test then reads. Nothing but the frames of the wipe stays within its depth,
//! and no listed secret and no short polynomial stays below it, where the verifier of mldsa leaves public values. Some
//! calls of the modules, which clear no frames, wipe their arrays one by one, and the last test seeks these.
#![cfg(target_os = "linux")]
mod by_hand;
mod common;
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use by_hand::*;
use common::{CALM, ENDS_NONCE, FAILS, SIGNS, World};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::adder::Rel;
use nunatak_stateless::{check, keys, pieces, reference, sign};
use std::cell::RefCell;
use std::hint::black_box;
use std::mem::forget;
use std::os::unix::fs::FileExt;
use std::rc::Rc;

const READ: usize = 1 << 20;
const ROOM: usize = 8192;
/// The depths that key generation and signing clear.
const KEYGEN: usize = 1 << 18;
const SIGNING: usize = 1 << 17;

/// The stack below a call, lowest byte first. The call's value is kept, so that the frames of a drop do not count.
fn stack_after<T>(mut call: impl FnMut() -> T + Send) -> Vec<u8> {
    #[inline(never)]
    fn paint() {
        black_box(&mut [0xa5u8; READ + 2 * ROOM]);
    }
    /// The call runs below some room, which the read of the stack takes for its own frames.
    #[inline(never)]
    fn below(call: &mut dyn FnMut()) -> usize {
        let room = black_box([0u8; ROOM]);
        black_box(call)();
        black_box(&raw const room) as usize
    }
    let read = move || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; READ]);
        paint();
        let top = below(&mut || forget(call()));
        memory.read_exact_at(&mut stack, (top - READ) as u64).unwrap();
        stack
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}

/// Secrets by name, of which the first 16 bytes are sought.
#[derive(Default)]
struct Sought(Vec<(String, [u8; 16])>);

impl Sought {
    fn bytes(&mut self, name: String, secret: &[u8]) {
        assert!(secret[..16] != [0; 16], "{name}");
        self.0.push((name, secret[..16].try_into().unwrap()));
    }

    fn words(&mut self, name: String, secret: &[u32]) {
        self.bytes(name, &secret[..4].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    }

    /// The stored secrets of a signer.
    fn keys(&mut self, k: &Keys) {
        self.bytes("cookie key".into(), &k.cookie[..]);
        for j in (0..4).filter(|&j| j != k.me) {
            self.bytes(format!("seed {j}"), &k.seeds[j]);
            self.words(format!("piece {j}"), &k.pieces[j]);
            if !k.lacks[j] {
                self.bytes(format!("pair key {j}"), &k.pair[j]);
            }
        }
    }

    /// What a call leaves: the count of bytes within the depth of its wipe, and the secrets at any depth.
    fn after<T>(&self, depth: usize, call: impl FnMut() -> T + Send) -> (usize, Vec<&str>) {
        let stack = stack_after(call);
        let near = stack[READ - depth..].iter().filter(|&&b| b != 0 && b != 0xa5).count();
        let mut first = [false; 256];
        self.0.iter().for_each(|x| first[x.1[0] as usize] = true);
        let places: Vec<&[u8]> = stack.windows(16).filter(|w| first[w[0] as usize]).collect();
        let found = self.0.iter().filter(|x| places.contains(&&x.1[..]));
        (near, found.map(|x| x.0.as_str()).collect())
    }

    /// The same call on two equal states passes this search and that of [left::Left::wiped].
    fn clears<S: Send, T>(
        &self,
        name: &str,
        depth: usize,
        on: [&mut S; 2],
        call: impl Fn(&mut S) -> T + Sync,
    ) {
        let [one, other] = on;
        let (near, found) = self.after(depth, || call(one));
        assert!(near < 256 && found.is_empty(), "{name}: {near} bytes, {found:?}");
        let left = left::left(|| forget(call(other)));
        assert!(left.wiped(), "{name}: {left:?}");
    }
}

type Log = Rc<RefCell<Vec<(usize, Vec<u8>)>>>;

/// A meter that keeps each message to a party, and drops those to and from a silent one.
fn listening(silent: Option<usize>) -> (Meter, Log) {
    let (mut meter, log) = (Meter::new(4), Log::default());
    let kept = log.clone();
    meter.tamper(move |hop, m| {
        if Some(hop.party) == silent {
            return None;
        }
        if !hop.from_party {
            kept.borrow_mut().push((hop.party, m.clone()));
        }
        Some(m)
    });
    (meter, log)
}

/// An identity secret, and the secret part of the key that it gives.
fn identity(sought: &mut Sought, secret: &[u8]) {
    let (mut key, mut encoded) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, secret.try_into().unwrap(), &mut key, &mut encoded));
    sought.bytes("identity secret".into(), secret);
    sought.bytes("its key K".into(), &encoded[32..]);
    sought.bytes("its s1, encoded".into(), &encoded[128..]);
}

#[test]
fn the_search_finds_what_a_call_leaves() {
    let mut sought = Sought::default();
    sought.bytes("near".into(), &[1; 16]);
    sought.bytes("far".into(), &[2; 16]);
    assert_eq!(sought.after(4096, || black_box(&mut [1u8; 1024]).fill(1)).1, ["near"]);
    assert!(sought.after(4096, || black_box(&mut [1u8; 1024]).fill(1)).0 >= 1024);
    let far = || black_box(&mut [0u8; 1 << 16])[..16].fill(black_box(2));
    assert!(matches!(sought.after(4096, far), (0..256, found) if found == ["far"]));
}

#[test]
fn the_calls_on_an_identity_secret_clear_their_stack() {
    let (seed, mut sought) = (*b"an identity secret of 32 bytes..", Sought::default());
    identity(&mut sought, &seed);
    let (key, other) = (ext::identity(&seed).0, ext::identity(&[1; 32]).0);
    sought.bytes("a refused signature".into(), &ext::sign(&seed, &key, &[4; 64]).unwrap()[48..]);
    let none = || [Box::leak(Box::new(())), Box::leak(Box::new(()))];
    sought.clears("identity", KEYGEN, none(), |_| ext::identity(&seed));
    assert!(sought.after(KEYGEN, || ext::identity(&seed)).0 < 128, "identity, which gives no array back");
    sought.clears("generate", 3 << 17, none(), |_| keys::generate(&seed).unwrap());
    sought.clears("secret_hash", KEYGEN, none(), |_| ext::secret_hash(&seed).is_some());
    sought.clears("sign", KEYGEN, none(), |_| ext::sign(&seed, &key, &[3; 64]).unwrap());
    sought.clears("a refusal", KEYGEN, none(), |_| assert!(ext::sign(&seed, &other, &[4; 64]).is_none()));
}

/// A key without party 3, and then its repair under a new draw while a listed dealer is silent, so that holders
/// forward their bytes and finished parties take its new part.
#[test]
fn the_calls_of_key_generation_clear_their_stack() {
    let seeds = Seeds::Fixed("stack calls");
    let secret = |i: usize| ext::identity(&seeds.get("identity", i, 0)).1;
    let fresh = |i: usize, draw: u8| -> [u8; 32] { seeds.get("purpose", i, draw as u64) };
    let start = || {
        let (purpose, mut parties) = common::keygen_parties(seeds);
        parties[3] = common::named(Party::redraw(3, &purpose, &secret(3), 1, &fresh(3, 1)).unwrap());
        (purpose, parties)
    };
    let (purpose, mut parties) = start();
    let (mut c, mut stored) = (common::first_coordinator(&purpose), vec![None; 4]);
    let (mut meter, first) = listening(Some(3));
    assert!(common::drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done && c.repair(3));
    let (mut meter, second) = listening(Some(0));
    assert!(common::drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).stored[3].is_some());
    let sought = [0, 1, 2, 3].map(|i| {
        let (mut sought, disk) = (Sought::default(), parties[i].disk());
        identity(&mut sought, &secret(i));
        sought.bytes("purpose seed".into(), &disk.sigma);
        sought.bytes("purpose seed, second half".into(), &disk.sigma[32..]);
        for j in (0..4).filter(|&j| j != i) {
            sought.bytes(format!("seed of the key for {j}"), &seeds::kem_seed(&disk.sigma, j, disk.draw));
            sought.bytes(format!("contribution {j}"), &seeds::contribution(&disk.sigma, j));
            sought.bytes(format!("own part {j}"), &seeds::part(&disk.sigma, j));
            sought.bytes(format!("part of {j}"), &seeds::part(&parties[j].disk().sigma, i));
        }
        sought.keys(&Keys::decode(stored[i].as_ref().unwrap()).unwrap());
        sought
    });

    let (mut one, mut other, mut steps) = (start().1, start().1, Vec::new());
    for (i, m) in first.borrow().iter().chain(second.borrow().iter()) {
        let on = [&mut one[*i], &mut other[*i]];
        match common::last_step(m) {
            Some(r) => {
                steps.push(r.encode()[0]);
                sought[*i]
                    .clears(&format!("step {} at {i}", r.encode()[0]), KEYGEN, on, |p| p.answer(m).unwrap());
            }
            None => sought[*i].clears(&format!("a delivery to {i}"), KEYGEN, on, |p| p.finish(m)),
        }
    }
    steps.sort();
    steps.dedup();
    assert_eq!(steps, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], "all steps but two, which follow");
    for r in [Request::SignProof, Request::Marks] {
        let (m, on) = (r.encode(), [&mut one[1], &mut other[1]]);
        sought[1].clears(&format!("step {}", m[0]), KEYGEN, on, |p| p.answer(&m).unwrap());
    }

    let (sk, drawn, disk) = (secret(1), fresh(1, 0), one[1].disk().encode());
    let on = [&mut one[1], &mut other[1]];
    sought[1].clears("stored", KEYGEN, on, |p| p.stored().unwrap());
    let none = || [Box::leak(Box::new(())), Box::leak(Box::new(()))];
    sought[1].clears("new", KEYGEN, none(), |_| Party::new(1, &purpose, &sk, &drawn).unwrap());
    sought[1].clears("restore", KEYGEN, none(), |_| Party::restore(1, &purpose, &sk, &disk).unwrap());
    sought[1].clears("after_loss", KEYGEN, none(), |_| Party::after_loss(1, &purpose, &sk, &disk).unwrap());
    let (sk, drawn) = (secret(3), fresh(3, 1));
    sought[3].clears("redraw", KEYGEN, none(), |_| Party::redraw(3, &purpose, &sk, 1, &drawn).unwrap());
}

/// A signing on which an attempt fails, a nonce fails and the next one signs.
#[test]
fn the_answers_of_a_signer_clear_their_stack() {
    let start = || World::generate(Seeds::Run(61));
    let mut world = start();
    let message = world.message_with("stack", &[(0, 0, FAILS), (0, 1, ENDS_NONCE), (1, 0, SIGNS)]);
    let (mut meter, log) = listening(None);
    world.sign(&mut meter, b"", &message, CALM, &[[0, 1, 2]]).unwrap();
    let (mut one, mut other) = (start(), start());
    for (k, (i, m)) in log.borrow().iter().enumerate() {
        let mut sought = Sought::default();
        sought.keys(world.parties[*i].keys());
        let on = [&mut one.parties[*i], &mut other.parties[*i]];
        sought.clears(&format!("request {k}"), SIGNING, on, |p| p.answer(m, b"", &message).unwrap());
    }
}

/// A call leaves none of these values.
fn leaves_none<T>(name: &str, values: &[&[u8]], call: impl FnMut() -> T + Send) {
    let mut sought = Sought::default();
    for (k, value) in values.iter().enumerate() {
        sought.bytes(format!("value {k}"), value);
    }
    let found = sought.after(0, call).1;
    assert!(found.is_empty(), "{name}: {found:?}");
}

#[test]
fn the_calls_of_the_modules_wipe_their_arrays() {
    let s = Setup::new();
    let (pi, ids, sigma) = (s.purpose.digest(), &s.purpose.identities, &s.sigmas);
    let b = |i: usize, l: usize| seeds::contribution(&sigma[i], l);
    leaves_none("kem_seed", &[&view(b"own", &sigma[0])], || Box::new(seeds::kem_seed(&sigma[0], 1, 0)));
    leaves_none("table", &[&b(0, 1), &b(0, 2), &b(0, 3)], || Box::new(seeds::table(&pi, 0, &sigma[0])));
    // Party 1 opens the item of dealer 0, and party 3 the forward of party 1, on the true draw and on another.
    let (header, item, list) = (&s.dealings[0].header, &s.dealings[0].items[0], s.list(0, 2));
    let own = seeds::Own { me: 1, draw: 0, sigma: &sigma[1], purpose: &pi, ids };
    let held = seeds::gather(&own, &list, &s.items(1), &[], &[]).held;
    let made = seeds::make_forward(1, &sigma[1], &s.secrets[1], ids, &pi, &list, &held.bytes, &s.hellos[3]);
    let forward = made.unwrap().unwrap();
    for draw in [0, 1] {
        let (one, three) = (seeds::kem_seed(&sigma[1], 0, draw), seeds::kem_seed(&sigma[3], 1, draw));
        let body = || seeds::open_body(1, draw, &sigma[1], &pi, ids, header, item);
        leaves_none("open_body", &[&one, &one[32..]], body);
        let forwarded = || seeds::open_forward(3, draw, &sigma[3], &pi, ids, &list, &forward);
        leaves_none("open_forward", &[&three, &three[32..]], forwarded);
    }
    let deal = || seeds::open_deal(1, 0, &sigma[1], &pi, ids, header, item);
    leaves_none("open_deal", &[&b(0, 2), &b(0, 3)], deal);
    let mine = [0, 2, 3].map(|j| seeds::part(&sigma[1], j));
    let pairs = || Box::new(seeds::pair_keys(&[9; 64], 1, &sigma[1], &held.parts));
    leaves_none("pair_keys", &[&mine[0], &mine[1], &mine[2]], pairs);

    let stored = keys::generate(&[5; 32]).unwrap().1;
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&stored[i]).unwrap());
    let bytes = |x: &[u32]| x[..4].iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<u8>>();
    let (a, piece) = (&keys[0].public.a, &keys[0].pieces[1]);
    let product = pieces::times_a(a, &piece[..1280]);
    leaves_none("times_a", &[&bytes(piece), &bytes(&product)], || pieces::times_a(a, &piece[..1280]));
    let (c, mut last) = (sign::challenge(&[1; 64], &[0; 1536]).1, [0; 256]);
    last.copy_from_slice(&piece[2560..]);
    mldsa::ring::ntt(&mut last);
    leaves_none("times_c", &[&bytes(&last)], || sign::times_c(&c, piece));
    let all = [0, 1, 2, 3].map(|j| &keys[(j + 1) % 4].seeds[j][..]);
    leaves_none("rounding_in_clear", &all, || reference::rounding_in_clear(&keys, &[0, 0, 1], 0));

    // The salt, the prover's view and the last state of the chain of coins.
    let rel = Rel { products: vec![2], factors: vec![vec![5; 8]; 2], linear: vec![vec![6; 8]] };
    let (key, salt, pv) = (b(1, 0), b(1, 2), view(b"a view", &[]));
    let prove = || check::prove(&rel, &rel, 8, &key, &key, &salt, &pv).unwrap();
    let (levels, mut state, mut at) = (prove().levels, view(b"coins-start", &[&salt[..], &pv].concat()), 0);
    for n in nunatak::proof::sent(2 * 64 * 8 / nunatak::params::LANES) {
        let message = &levels.0[at..at + 32 * n];
        state = view(b"coins", &Code::new().fixed(&salt).fixed(&state).string(message).bytes);
        at += 32 * n;
    }
    leaves_none("prove", &[&salt, &pv, &state[32..]], prove);
    let second = || check::second(&rel, 8, &key, &salt, &pv, &levels.0).unwrap();
    leaves_none("second", &[&salt, &pv, &state[32..]], second);
}
