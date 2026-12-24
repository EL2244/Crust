//! Work on all cores, or on the calling thread in a build without the feature parallel and in the translation to Lean.

/// The bytes of stack that a job overwrites when it ends, since jobs read secrets on the threads of the pool. They reach
/// past the 64 kB that the calls of graupel-fhe's dealer overwrite.
#[cfg(all(feature = "parallel", not(lean)))]
pub const STACK: usize = 1 << 17;

/// spread!(jobs, |i| value) lists the value for each i below jobs. The value holds no ? and no return.
#[cfg(all(feature = "parallel", not(lean)))]
macro_rules! spread {
    ($jobs:expr, |$i:ident| $value:expr) => {{
        use rayon::prelude::*;
        let job = |$i| ct::wiping::<{ crate::parallel::STACK }, _>(|| $value);
        (0..$jobs).into_par_iter().map(job).collect::<Vec<_>>()
    }};
}

/// spread!(jobs, |i| value) lists the value for each i below jobs. The value holds no ? and no return.
#[cfg(any(not(feature = "parallel"), lean))]
macro_rules! spread {
    ($jobs:expr, |$i:ident| $value:expr) => {{
        let mut all = Vec::with_capacity($jobs);
        for $i in 0..$jobs {
            all.push($value);
        }
        all
    }};
}
pub(crate) use spread;

#[cfg(all(test, feature = "parallel", not(lean), target_os = "linux"))]
pub(crate) mod tests {
    use core::hint::black_box;
    use rayon::prelude::*;
    use std::os::unix::fs::FileExt;

    const PAINT: u8 = 0xa5;
    const READ: usize = 1 << 20;

    fn pool(threads: usize) -> rayon::ThreadPool {
        rayon::ThreadPoolBuilder::new().num_threads(threads).stack_size(8 << 20).build().unwrap()
    }

    /// The dead stack below the caller's frame.
    #[inline(never)]
    fn below() -> Vec<u8> {
        let mut bytes = vec![0; READ];
        let from = std::ptr::from_ref(&bytes) as u64 - READ as u64;
        std::fs::File::open("/proc/self/mem").unwrap().read_exact_at(&mut bytes, from).unwrap();
        bytes
    }

    /// How far down a call leaves bytes that no wipe has overwritten, with all its inner jobs on one thread.
    pub fn depth(call: impl FnOnce() + Send) -> usize {
        #[inline(never)]
        fn paint() {
            black_box(&mut [PAINT; READ + (1 << 13)]);
        }
        #[inline(never)]
        fn apart(call: impl FnOnce()) {
            call()
        }
        pool(1).install(|| {
            paint();
            apart(call);
            READ - below().iter().position(|&x| x != PAINT && x != 0).unwrap()
        })
    }

    /// Runs a test of this crate again on the portable kernel, which each processor has.
    pub fn again_on_the_portable_kernel(test: &str) {
        if std::env::var_os("GRAUPEL_KERNEL").is_none() {
            let mut again = std::process::Command::new(std::env::current_exe().unwrap());
            let out = again.args(["--exact", test]).env("GRAUPEL_KERNEL", "portable").output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success() && text.contains("1 passed"), "{text}");
        }
    }

    /// Leaves a value near the lower end of what a job overwrites.
    #[inline(never)]
    fn leave(value: &[u8; 32]) {
        let mut room = [0; super::STACK - (1 << 12)];
        room[..32].copy_from_slice(value);
        black_box(&mut room);
        std::thread::sleep(std::time::Duration::from_millis(1));
    }

    #[test]
    fn a_job_overwrites_its_stack() {
        let (pool, value) = (pool(3), *b"a value that a job left behind..");
        let found = || pool.broadcast(|_| below().windows(32).any(|bytes| bytes == value));
        pool.install(|| spread!(300, |_i| leave(&value)));
        assert_eq!(found(), [false; 3]);
        pool.install(|| (0..300).into_par_iter().for_each(|_| leave(&value)));
        assert!(found().contains(&true), "the control is found");
        assert!((super::STACK - (1 << 12)..super::STACK).contains(&depth(|| leave(&value))));
    }
}
