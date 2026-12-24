//! `guarded` sets MXCSR and removes planted secrets from every register and from the stack.

#[path = "support/remains.rs"]
#[allow(dead_code)]
mod remains;
#[path = "support/residue.rs"]
mod residue;

use residue::{Heap::Searched, Left, assert_cleared, both_ways, watch};
use std::{hint::black_box, time::Duration};
use tf_core::guard::{DEEP_WORDS, Spare, WORDS, guarded, guarded_deep};
use tf_core::{mlkem::Matrix, prg::os_random};

const SECRET: u64 = 0x0123_4567_89ab_cdef;

/// Puts the secret in every register that a call may change, and on the stack almost as far down as is cleared.
fn plant<const N: usize>() {
    // SAFETY: this writes only free stack and registers that a call may change, AVX-512's after detecting them.
    unsafe {
        std::arch::asm!(
            "lea rdi, [rsp - {bytes}]; mov ecx, {bytes} / 8; rep stosq",
            "vmovq xmm0, rax",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; vpbroadcastq ymm\\r, xmm0; .endr",
            "test esi, esi; jz 2f",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; vpbroadcastq zmm\\r, rax; .endr",
            ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vpbroadcastq zmm\\r, rax; .endr",
            ".irp r,0,1,2,3,4,5,6,7; kmovw k\\r, eax; .endr",
            "2:",
            ".irp r,rcx,rdx,rsi,rdi,r8,r9,r10,r11; mov \\r, rax; .endr",
            bytes = const 8 * N - 64,
            inout("rax") SECRET => _,
            inout("esi") u32::from(is_x86_feature_detected!("avx512f")) => _,
            clobber_abi("sysv64"),
        )
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn planted_secrets_are_seen_and_cleared() {
    let (_, left) = watch(Searched, plant::<WORDS>);
    assert_eq!(left.find(&SECRET.to_le_bytes()), ["registers", "stack"]);
    assert!(!left.vectors_are_clear() && left.depth() >= 8 * WORDS - 64);

    let short = watch(Searched, || guarded(plant::<WORDS>)).1;
    let long = watch(Searched, || guarded_deep(plant::<DEEP_WORDS>)).1;
    for (left, kib) in [(short, 32), (long, 128)] {
        assert!(left.find(&SECRET.to_le_bytes()).is_empty() && left.vectors_are_clear());
        assert_eq!(left.written() / 1024, kib);
    }

    let (_, left) = watch(Searched, || drop(std::hint::black_box(SECRET.to_le_bytes().to_vec())));
    assert!(left.find(&SECRET.to_le_bytes()).contains(&"heap"));
}

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn a_panic_clears_too() {
    let (result, left) = watch(Searched, || {
        guarded::<()>(|| {
            plant::<WORDS>();
            std::panic::resume_unwind(Box::new(()))
        })
    });
    assert!(result.is_err() && mxcsr() != 0x1fbf && left.find(&SECRET.to_le_bytes()).is_empty());
}

struct Padded {
    byte: u8,
    words: [u64; 4],
    time: Duration,
    inner: Option<Result<(u8, u64), u16>>,
    nothing: (),
}

tf_core::spare!(Padded { nothing, byte, words, time, inner });

/// The mark of stale bytes, which no field holds.
const STALE: u8 = 0xee;

/// A value that `write` puts over stale bytes.
#[inline(never)]
fn over_stale<T>(write: impl FnOnce(*mut T)) -> Box<T> {
    let mut place = Box::<T>::new_uninit();
    // SAFETY: the place is allocated; each caller writes all fields.
    unsafe {
        place.as_mut_ptr().write_bytes(STALE, 1);
        write(black_box(place.as_mut_ptr()));
        place.assume_init()
    }
}

fn padded(inner: u8) -> Box<Padded> {
    // SAFETY: the pointers lead to the fields.
    over_stale(|place: *mut Padded| unsafe {
        (&raw mut (*place).byte).write(1);
        (&raw mut (*place).words).write([2; 4]);
        (&raw mut (*place).time).write(Duration::new(3, 4));
        match inner {
            0 => (&raw mut (*place).inner).write(None),
            1 => (&raw mut (*place).inner).write(Some(Ok((5, 6)))),
            _ => (&raw mut (*place).inner).write(Some(Err(7))),
        }
    })
}

fn stale<T>(value: &T) -> usize {
    // SAFETY: the bytes are allocated and were written.
    let bytes = unsafe { std::slice::from_raw_parts(black_box(&raw const *value).cast(), size_of::<T>()) };
    bytes.iter().filter(|&&byte: &&u8| byte == STALE).count()
}

#[test]
#[cfg_attr(any(debug_assertions, miri), ignore = "builds with checks copy whole values")]
fn spare_bytes_are_cleared() {
    for inner in 0..3 {
        let fields = |value: &Padded| (value.byte, value.words, value.time, value.inner);
        let before = padded(inner);
        // The padding of the struct and of the time, and more inside the enums.
        assert!(stale(&*before) > 7 + 4);
        let boxed = guarded(|| padded(inner));
        assert_eq!((stale(&*boxed), fields(&boxed)), (0, fields(&before)));
        for value in guarded_deep(|| [vec![padded(inner)], vec![padded(inner)]]).iter().flatten() {
            assert_eq!(stale(&**value), 0);
        }

        let count = |left: &Left| left.result().iter().filter(|&&byte| byte == STALE).count();
        assert!(count(&watch(Searched, || *padded(inner)).1) > 7 + 4);
        let (value, left) = watch(Searched, || guarded(|| *padded(inner)));
        assert_eq!((count(&left), fields(&value.unwrap())), (0, fields(&before)));
    }

    // SAFETY: the pointers lead to the fields.
    let pair = || {
        over_stale(|place: *mut (u8, u64)| unsafe {
            (&raw mut (*place).0).write(1);
            (&raw mut (*place).1).write(2)
        })
    };
    let (first, second) = guarded(|| (pair(), pair()));
    assert_eq!([stale(&*pair()), stale(&*first), stale(&*second)], [7, 0, 0]);
}

#[test]
fn values_survive_the_clearing_of_spare_bytes() {
    let mut values = vec![None, Some(Ok((vec![1u8], Box::new((2u64, 3u8))))), Some(Err(Duration::new(4, 5)))];
    let before = values.clone();
    values.clear_spare();
    assert_eq!(values, before);
    let mut value = padded(1);
    value.clear_spare();
    assert_eq!((value.byte, value.words, value.inner), (1, [2; 4], Some(Ok((5, 6)))));
}

fn mxcsr() -> u32 {
    let mut value = 0;
    // SAFETY: this writes the variable.
    unsafe { std::arch::asm!("vstmxcsr [{}]", in(reg) &mut value, options(nostack)) };
    value
}

#[test]
fn the_flags_are_set_within_a_call_and_restored() {
    for outside in [0x1f80u32, 0x1fa0] {
        // SAFETY: these values differ from the default in a flag at most.
        unsafe { std::arch::asm!("vldmxcsr [{}]", in(reg) &outside, options(nostack)) };
        assert_eq!(
            [guarded(mxcsr), mxcsr(), guarded_deep(mxcsr), mxcsr()],
            [0x1fbf, outside, 0x1fbf, outside]
        );
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn residue_of_ml_kem() {
    both_ways(&[], || {
        let (matrix, [sigma, message]): (_, [[u8; 32]; 2]) =
            (Matrix::expand([1; 32]), [os_random(), os_random()]);
        let key =
            assert_cleared("key_pair", Searched, || matrix.key_pair(&sigma, [2; 32]), |_| vec![sigma.into()]);
        let encapsulate = || matrix.encapsulate(&key.public, &message);
        let (_, ciphertext) = assert_cleared("encapsulate", Searched, encapsulate, |_| vec![message.into()]);
        assert_cleared(
            "decapsulate",
            Searched,
            || matrix.decapsulate(&key, &ciphertext),
            |_| vec![message.into()],
        );
    });
}
