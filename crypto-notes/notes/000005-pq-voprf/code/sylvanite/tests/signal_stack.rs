//! A signal that is handled on an alternate stack saves the registers there, where nothing erases them.
#![cfg(all(target_os = "linux", target_env = "gnu"))]
mod common;
use common::Rng;
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use sylvanite::{PublicKey, Server, Suite, V192};
use sylvanite_core::{api, server};

#[repr(C)]
struct Stack(*mut u64, i32, usize);
#[repr(C)]
struct Action(extern "C" fn(i32), [u64; 16], i32, usize);
unsafe extern "C" {
    fn sigaltstack(new: *const Stack, old: *mut Stack) -> i32;
    fn sigaction(signal: i32, new: *const Action, old: *mut Action) -> i32;
    fn pthread_self() -> usize;
    fn pthread_kill(thread: usize, signal: i32) -> i32;
}
extern "C" fn nothing(_: i32) {}
const SIGUSR1: i32 = 10;
const SA_ONSTACK: i32 = 0x0800_0000;
const WORDS: usize = 1 << 13;
/// The test keeps the words of the key masked, so that its own registers do not hold them.
const MASK: u64 = 0x5a5a_5a5a_5a5a_5a5a;

#[test]
fn words_of_the_key_stay_on_the_signal_stack() {
    let rng = &mut Rng::new(1);
    let (srv, pk) = Server::<V192>::generate(rng).unwrap();
    let sk = server::load_sk(&api::context(V192::ID).unwrap(), &srv.to_bytes()).ok().unwrap();
    let secret: HashSet<u64> = sk.st.iter().copied().filter(|&x| x > 1 << 20).map(|x| x ^ MASK).collect();
    let key = PublicKey::<V192>::validate_any(&pk).unwrap();
    let request = key.blind(b"x", b"", rng).unwrap().0;
    let (stack, done, me) = (vec![0u64; WORDS].leak().as_mut_ptr(), AtomicBool::new(false), unsafe { pthread_self() });
    unsafe {
        assert_eq!(sigaltstack(&Stack(stack, 0, 8 * WORDS), std::ptr::null_mut()), 0);
        assert_eq!(sigaction(SIGUSR1, &Action(nothing, [0; 16], SA_ONSTACK, 0), std::ptr::null_mut()), 0);
    }
    let left = || (0..WORDS).any(|i| secret.contains(&(unsafe { stack.add(i).read_volatile() } ^ MASK)));
    let (control, calls) = std::thread::scope(|s| {
        s.spawn(|| while !done.load(SeqCst) {
            unsafe { pthread_kill(me, SIGUSR1) };
            std::thread::sleep(std::time::Duration::from_micros(300));
        });
        let control = (0..20).any(|_| key.blind(b"x", b"", rng).is_err() || left());
        let calls = (1..=20_000).find(|_| {
            srv.blind_evaluate(&request, b"").unwrap();
            left()
        });
        done.store(true, SeqCst);
        (control, calls)
    });
    println!("after {calls:?} calls");
    assert!(!control && calls.is_some());
}
