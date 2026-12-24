//! A sampling profile: the program counter once a millisecond of processor time, relative to `calibrate`.
use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering::Relaxed};

static PCS: [AtomicIsize; 1 << 16] = [const { AtomicIsize::new(0) }; 1 << 16];
static N: AtomicUsize = AtomicUsize::new(0);

extern "C" fn tick(_: i32, _: *mut libc::siginfo_t, context: *mut libc::c_void) {
    // SAFETY: the kernel passes a ucontext_t.
    let m = unsafe { &(*(context as *const libc::ucontext_t)).uc_mcontext };
    #[cfg(target_arch = "x86_64")]
    let pc = m.gregs[libc::REG_RIP as usize] as isize;
    #[cfg(target_arch = "aarch64")]
    let pc = m.pc as isize;
    if let Some(x) = PCS.get(N.fetch_add(1, Relaxed)) {
        x.store(pc - sylvanite_final::calibrate as *const () as isize, Relaxed)
    }
}

/// Runs f and prints the samples, one per line.
pub fn profile(f: impl FnOnce()) {
    let every = |us| {
        let t = libc::timeval { tv_sec: 0, tv_usec: us };
        // SAFETY: plain system calls on valid arguments.
        unsafe { libc::setitimer(libc::ITIMER_PROF, &libc::itimerval { it_interval: t, it_value: t }, std::ptr::null_mut()) };
    };
    // SAFETY: as above; the handler only writes atomics.
    unsafe {
        let mut a: libc::sigaction = std::mem::zeroed();
        (a.sa_sigaction, a.sa_flags) = (tick as *const () as usize, libc::SA_SIGINFO | libc::SA_RESTART);
        libc::sigaction(libc::SIGPROF, &a, std::ptr::null_mut());
    }
    every(1000);
    f();
    every(0);
    PCS.iter().take(N.load(Relaxed)).for_each(|x| println!("{}", x.load(Relaxed)));
}
