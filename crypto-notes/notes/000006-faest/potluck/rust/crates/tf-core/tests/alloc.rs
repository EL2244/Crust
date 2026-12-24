//! The wiping allocator, observed from outside through `/proc`.

use std::alloc::{GlobalAlloc, Layout};
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use tf_core::alloc::WipingAllocator;

#[global_allocator]
static ALLOCATOR: WipingAllocator = WipingAllocator;

#[test]
fn freeing_and_moving_leave_no_copy() {
    const SECRET: u8 = 0xa7;
    let memory = std::fs::File::open("/proc/self/mem").unwrap();
    for size in [64, 5000, 8 << 20] {
        let mut window = vec![0; size];
        let mut holds_secret = |address: *const u8| {
            memory.read_exact_at(&mut window, address.addr() as u64).unwrap();
            window.chunks(8).any(|word| word == [SECRET; 8])
        };
        let mut secret = black_box(vec![SECRET; size]);
        let first = secret.as_ptr();
        secret.reserve(size);
        let second = black_box(secret.as_ptr());
        assert!(holds_secret(second) && !holds_secret(first));
        assert!(size < 4096 || second.addr().is_multiple_of(64));
        drop(secret);
        assert!(!holds_secret(second));
    }
}

#[test]
fn blocks_start_as_zero_and_do_not_overlap_across_threads() {
    let churn = |thread: u8| {
        let mut coins = tf_core::Prg::new([thread; 32]);
        let mut live = vec![Vec::new(); 32];
        for _ in 0..5000 {
            let [slot, low, high] = coins.bytes();
            let (slot, mark) = (usize::from(slot % 32), 1 + 32 * thread + slot % 32);
            assert!(live[slot].iter().all(|&byte| byte == mark));
            live[slot] = black_box(vec![0; usize::from(u16::from_le_bytes([low, high]) / 3)]);
            assert!(live[slot].iter().all(|&byte| byte == 0));
            live[slot].fill(mark);
        }
    };
    std::thread::scope(|scope| (0..4).for_each(|thread| drop(scope.spawn(move || churn(thread)))));
    // More than the pool grows by at once.
    assert_eq!(black_box(vec![0u8; 300 << 20]).leak().last(), Some(&0));
}

#[test]
fn large_blocks_keep_a_large_alignment() {
    #[repr(align(4096))]
    struct Page(#[expect(dead_code)] u8);
    let blocks = [(); 8].map(|_| (vec![0u8; 5000], Vec::<Page>::with_capacity(2)));
    assert!(blocks.iter().all(|(_, pages)| black_box(pages.as_ptr()).addr().is_multiple_of(4096)));
}

#[test]
fn the_pool_is_private_to_the_process() {
    let block = black_box(vec![1u8; 1 << 20]);
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let holds = |line: &&str| {
        let [start, end] =
            [0, 1].map(|i| usize::from_str_radix(line.split(['-', ' ']).nth(i).unwrap(), 16).unwrap());
        (start..end).contains(&block.as_ptr().addr())
    };
    assert_eq!(maps.lines().find(holds).unwrap().split(' ').nth(1), Some("rw-p"));
}

#[test]
fn a_request_beyond_the_address_space_fails() {
    assert!(Vec::<u8>::new().try_reserve(black_box(1 << 60)).is_err());
}

#[test]
#[cfg_attr(miri, ignore)]
fn blocks_from_the_system_have_unused_ends() {
    unsafe extern "C" {
        fn malloc_usable_size(block: *mut u8) -> usize;
    }
    let sizes = (1..200).chain([4095, 5000]);
    for (size, align) in sizes.flat_map(|size| [1, 16, 64, 128].map(|align| (size, align))) {
        if size >= 4096 && align <= 64 {
            continue;
        }
        let (layout, head) = (Layout::from_size_align(size, align).unwrap(), align.max(32));
        // SAFETY: the size is not zero, and the system's block begins `head` bytes earlier.
        unsafe {
            for block in [WipingAllocator.alloc(layout), WipingAllocator.alloc_zeroed(layout)] {
                assert!(block.addr() % align == 0 && malloc_usable_size(block.sub(head)) >= head + size + 8);
                WipingAllocator.dealloc(block, layout);
            }
        }
    }
    for short in [127, 1 << 20] {
        let huge = Layout::from_size_align(isize::MAX as usize - short, 128).unwrap();
        // SAFETY: the size is not zero.
        assert!(unsafe { WipingAllocator.alloc(huge) }.is_null());
    }
}
