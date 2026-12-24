//! One lasting flip where no check value looks: at a direct caller of the core, and in a client.
mod common;
use common::Rng;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use sylvanite::{Client, Limits, MemoryStore, Server, Suite, V192};
use sylvanite_core::params::{FP_BYTES, HW};
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::{api, client, keygen, linalg, phash, server, wire};

thread_local! {
    /// The last block of a context's size that this thread allocated.
    static LAST: Cell<usize> = const { Cell::new(0) };
}

struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if l.size() == size_of::<Ctx>() {
            LAST.set(p as usize);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Spy = Spy;

/// g is even, so the flip turns the reply z^g into z^(g + 1). Their quotient is z = b (k + x).
#[test]
fn a_flip_at_a_caller_of_the_core_gives_the_key() {
    let mut cx = api::context(V192::ID).unwrap();
    let (pk, sk) = keygen::generate(&cx, &[1; HW]).ok().unwrap();
    let (sk, key) = (server::load_sk(&cx, &sk).ok().unwrap(), keygen::validate(&cx, &pk).ok().unwrap());
    let (request, state) = client::blind(&cx, &key, b"", vec![b"x".to_vec()], &[2; HW]).ok().unwrap();
    let x = phash::point(&cx, &key.kid, b"", b"x").ok().unwrap();
    let reply = |cx: &Ctx| cx.fc.from_bytes(&server::blind_evaluate(cx, &sk, b"", &request).ok().unwrap()[..FP_BYTES]).unwrap();
    let before = reply(&cx);
    let found = |cx: &Ctx| {
        let (f, y) = (&cx.fc, reply(cx));
        let z = f.mul(&y, &f.inv(&before));
        f.eq(&f.add(&f.mul(&z, &f.inv(&state.blind[0])), &f.neg(&x)), &sk.ek.k[0]) == 1
    };
    assert!(!found(&cx));
    cx.g[0] ^= 1;
    assert!(found(&cx));
}

/// Of ten sessions: in how many the server picks the input out of 50, and how many wrong outputs pass.
fn against_a_client(flip: bool) -> (usize, usize) {
    let rng = &mut Rng::new(7);
    let (srv, pk) = Server::<V192>::generate(rng).unwrap();
    let cx = api::context(V192::ID).unwrap();
    let (f, sk) = (&cx.fc, server::load_sk(&cx, &srv.to_bytes()).ok().unwrap());
    let limits = Limits { limit: 100, burst: 100, ..Limits::default() };
    let mut c = Client::<V192, _>::open(MemoryStore::default(), limits, &[srv.key_ref().as_bytes()]).unwrap();
    c.validate(&pk).unwrap();
    // Either flip leaves the witness short, up to a known factor: the sampler's last step forgets the steps before, or the ladder loses most of its steps.
    let (ladder, theirs) = (cx.s.lad_w, unsafe { &mut (*(LAST.get() as *mut Ctx)).s.lad_w });
    let (last, mut scale) = (ladder.steps[ladder.len - 1], f.one);
    if last.0.count_ones() == 1 {
        theirs.steps[ladder.len - 1].0 ^= if flip { last.0 } else { 0 };
        scale = f.inv(&f.from_wide(&[last.1 as u64]));
    } else if flip {
        theirs.len ^= 1 << ladder.len.ilog2();
    }
    let size = |y: &F| linalg::norm_sq(&cx.sl.round_lift(f, &f.mul(y, &scale)));
    // A slot that holds the input, times this factor, or a check slot by itself is the image of the witness.
    let factor = |input: &[u8]| {
        let x = phash::point(&cx, &sk.ek.kid, b"", input).ok().unwrap();
        f.mul(&x, &f.inv(&f.add(&sk.ek.k[0], &x)))
    };
    let factors: Vec<F> = (0..50).map(|i| factor(&[i])).collect();
    let (mut found, mut wrong) = (0, 0);
    for i in 0..10 {
        let input = 5 * i + 3;
        let (request, job) = c.blind(&[&[input]], b"", 0, rng).unwrap();
        let (u, v) = server::verify_request(&cx, &sk.key, b"", &request).unwrap();
        let mut z = server::decrypt(&cx, &sk.st, &u, &v);
        let score = |m: &F| z.iter().map(|a| size(&f.mul(a, m)).min(size(a))).sum::<u128>();
        let guess = (0..50).min_by_key(|&i| score(&factors[i])).unwrap();
        found += (guess == input as usize) as usize;
        // Double the slots that hold the input.
        for (j, a) in z.iter_mut().enumerate() {
            if j == 0 || size(&f.mul(a, &factors[guess])) < size(a) {
                *a = f.add(a, a);
            }
        }
        let reply = server::respond(&cx, &sk.key.kid, b"", &request[..8 * wire::ct_words(&cx)], &z);
        wrong += c.finalize(&job, &reply, 0).is_ok_and(|y| y[0] != srv.evaluate(&[input], b"").unwrap()) as usize;
    }
    (found, wrong)
}

#[test]
fn a_flip_in_a_client_shows_the_input_and_passes_wrong_outputs() {
    let (control, flipped) = (against_a_client(false), against_a_client(true));
    println!("control {control:?}, flipped {flipped:?}");
    assert!(control.0 <= 2 && control.1 == 0 && flipped.0 >= 8 && flipped.1 >= 1);
}
