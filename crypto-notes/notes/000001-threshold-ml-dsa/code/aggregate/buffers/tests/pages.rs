//! The arena as a process sees it.
#![allow(unsafe_code)]
use aggregate_buffers::{Buf, Pod};

#[derive(Clone, Copy)]
#[repr(C, align(4096))]
struct Page([u8; 4096]);
// SAFETY: an array of bytes that fills its alignment has no padding.
unsafe impl Pod for Page {}

#[test]
fn a_value_may_be_aligned_to_a_page() {
    assert!(Buf::<Page>::zeroed(2).iter().all(|page| page.0 == [0; 4096]));
}

/// One test, since pooled buffers share the arena and the limit holds for the process.
#[test]
fn early_pages_serve_again_and_a_refusal_of_memory_is_a_panic() {
    let size = 2 << 20;
    let mut first = Buf::<u8>::pooled(size);
    first[0] = 7;
    drop(first);
    // Where the system refuses the arena its space, no memory is used again.
    let first = Buf::<u8>::pooled(size);
    let (at, alone) = (first.ptr(), first[0] != 7);
    let far = Buf::<u8>::pooled(64 * size);
    drop(first);
    assert!(alone || Buf::<u8>::pooled(size).ptr() == at);
    drop(far);

    // Linux counts writable private mappings against this limit.
    #[cfg(target_os = "linux")]
    {
        let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        // SAFETY: both calls take a pointer to one valid value.
        unsafe {
            assert_eq!(libc::getrlimit(libc::RLIMIT_DATA, &mut limit), 0);
            limit.rlim_cur = limit.rlim_max.min(1 << 30);
            assert_eq!(libc::setrlimit(libc::RLIMIT_DATA, &limit), 0);
        }
        assert!(std::panic::catch_unwind(|| Buf::<u8>::pooled(2 << 30)).is_err());
    }
}
