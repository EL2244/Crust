//! The contents that stay in memory when it is freed.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use sylvanite_core::api::{PublicKey, Server};
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::{params_ctx::Ctx, server, suites::P192T};

thread_local! {
    static NEEDLE: Cell<Option<[u8; 16]>> = const { Cell::new(None) };
    static SEEN: Cell<usize> = const { Cell::new(0) };
}

struct Spy;
unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if let Some(needle) = NEEDLE.get() {
            let block = unsafe { std::slice::from_raw_parts(p, l.size()) };
            SEEN.set(SEEN.get() + block.windows(16).any(|w| w == needle) as usize);
        }
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Spy = Spy;

/// The number of blocks that hold the first 16 bytes of `secret` when `f` frees them.
fn freed(secret: &[u8], f: impl FnOnce()) -> usize {
    SEEN.set(0);
    NEEDLE.set(Some(secret[..16].try_into().unwrap()));
    f();
    NEEDLE.set(None);
    SEEN.get()
}

#[test]
fn servers() {
    let (cx, seed) = (Ctx::new(&P192T), [1; DIGEST_BYTES]);
    let (mut server, pk) = Server::generate(2, &seed).unwrap();
    let key = server::load_sk(&cx, &server.to_bytes()).unwrap();
    let st: Vec<u8> = key.st.iter().flat_map(|x| x.to_le_bytes()).collect();
    let erased = freed(&st, || Server::generate(2, &seed).unwrap().0.erase());
    assert_eq!(freed(&st, || assert!(Server::from_seed_expecting(2, &seed, &[0; 57]).is_err())), erased, "a key under another reference");

    let (request, _) = PublicKey::validate_any(2, &pk).unwrap().blind(vec![b"x".to_vec()], b"", &seed).unwrap();
    let (u, v) = server::verify_request(&cx, &key.key, b"", &request).unwrap();
    let z: Vec<u8> = server::decrypt(&cx, &key.st, &u, &v)[0].v.iter().flat_map(|x| x.to_le_bytes()).collect();
    let response = server.blind_evaluate(&request, b"").unwrap();
    let left = |s: &Server| [&response, &z].map(|x| freed(x, || drop(s.blind_evaluate(&request, b""))));
    let twice = left(&server);
    server.skip_fault_check();
    let once = left(&server);
    assert!(twice[0] > once[0], "the check computes the response again");
    assert!(twice[1] < 2 * once[1], "and erases the plaintext");
}
