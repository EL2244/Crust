//! The allocator, the guard and the markers on values of every shape. Miri also runs this file.
use std::alloc::{GlobalAlloc, Layout, System};
use std::panic::catch_unwind;
use sylvanite_ct::{Wiping, guard::guarded, *};

#[global_allocator]
static ALLOCATOR: Wiping<System> = Wiping(System);

#[test]
fn blocks_of_any_size_and_alignment() {
    for (size, align) in [(1, 1), (7, 1), (8, 8), (33, 32), (4096, 4096)] {
        let layout = Layout::from_size_align(size, align).unwrap();
        unsafe {
            let p = ALLOCATOR.alloc_zeroed(layout);
            assert!(p.addr() % align == 0 && std::slice::from_raw_parts(p, size).iter().all(|&b| b == 0));
            p.write_bytes(5, size);
            for new in [2 * size + 1, 1] {
                let from = ALLOCATOR.alloc(layout);
                from.copy_from(p, size);
                let to = ALLOCATOR.realloc(from, layout, new);
                assert!(std::slice::from_raw_parts(to, new.min(size)).iter().all(|&b| b == 5));
                ALLOCATOR.dealloc(to, Layout::from_size_align(new, align).unwrap());
            }
            ALLOCATOR.dealloc(p, layout);
            // A block that was never written.
            ALLOCATOR.dealloc(ALLOCATOR.alloc(layout), layout);
        }
    }
}

/// Notes the last block that it handed out.
struct Last(std::sync::Mutex<(usize, usize)>);

unsafe impl GlobalAlloc for Last {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        *self.0.lock().unwrap() = (p.addr(), layout.size());
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        assert_eq!(*self.0.lock().unwrap(), (p.addr(), layout.size()));
        unsafe { System.dealloc(p, layout) }
    }
}

#[test]
fn blocks_keep_away_from_the_ends() {
    let a = Wiping(Last(Default::default()));
    for (size, align) in [(1, 1), (24, 8), (64, 64)] {
        let layout = Layout::from_size_align(size, align).unwrap();
        let p = unsafe { a.alloc(layout) };
        let (at, len) = *a.0.0.lock().unwrap();
        assert_eq!((p.addr() - at, at + len - p.addr() - size), (align.max(32), 8));
        unsafe { a.dealloc(p, layout) };
    }
    assert!(unsafe { a.alloc(Layout::from_size_align(isize::MAX as usize - 8, 1).unwrap()) }.is_null());
}

#[test]
fn blocks_move_between_threads() {
    let v: Vec<Box<[u8]>> = (0..20).map(|n| vec![n as u8; n].into()).collect();
    assert_eq!(std::thread::spawn(move || v.into_iter().map(|b| b.len()).sum::<usize>()).join().unwrap(), 190);
}

#[test]
fn guarded_returns_each_value_once() {
    guarded(|| ());
    assert!(guarded(|| true));
    assert_eq!(guarded(|| (1u8, 2u32)), (1, 2));
    assert_eq!(guarded(|| [3u8; 9]), [3; 9]);
    assert_eq!(*guarded(|| Box::new(4u64)), 4);
    assert_eq!(guarded(|| guarded(|| vec![5; 50])), [5; 50]);
    let shared = std::rc::Rc::new(());
    drop(guarded(|| shared.clone()));
    assert_eq!(std::rc::Rc::strong_count(&shared), 1);
}

#[test]
fn guarded_unwinds() {
    assert!(catch_unwind(|| guarded(|| -> Box<u8> { panic!() })).is_err());
    assert!(catch_unwind(|| guarded(|| -> Vec<u8> { panic!() })).is_err());
}

#[test]
fn barriers_and_markers_change_nothing() {
    for x in [0, 1, 0x80, 1 << 31, 1 << 62, 1 << 63, u64::MAX] {
        assert_eq!([barrier64(x), wasm_barrier64(x), public64(x)], [x; 3]);
        assert_eq!([barrier32(x as u32), wasm_barrier32(x as u32)], [x as u32; 2]);
        assert_eq!([barrier8(x as u8), wasm_barrier8(x as u8)], [x as u8; 2]);
        assert_eq!(if_top_bit64(x, 7), if x >> 63 == 1 { 7 } else { 0 });
    }
    assert!(public_bool(true) && !public_bool(false));
    for v in [&[][..], &[1u16, 2, 3]] {
        public_slice(v);
        keep(v);
        assert_eq!(hide_ref(v), v);
    }
}
