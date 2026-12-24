//! Leftovers of a call in registers, on the stack and in freed memory. Tests include this file by its path,
//! beside `remains.rs`.
#![allow(dead_code)]

use super::remains::freed;
use std::collections::BTreeSet;
use std::hint::black_box;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use tf_core::guard::{DEEP_WORDS, LAST, SKIP, Spare, guarded};

const PAINT: u64 = 0xa5a5_a5a5_a5a5_a5a5;
const WORDS: usize = 3 * DEEP_WORDS;
/// The most that the frames of [`watch`] and the public function occupy, without copies of arguments and
/// result. They are searched but need not be zero.
const OWN_BYTES: usize = 1024;
/// Room for the frames of what the public function calls after its guard, plus extra if it drops an argument.
const LATER_BYTES: usize = 64;
/// A signal frame holding AVX-512's registers uses less than half of this.
const SIGNAL_BYTES: usize = 8 << 10;

/// The state after a call.
#[repr(C, align(64))]
pub struct Left {
    /// As XSAVE writes the vector and mask registers.
    vectors: [u64; 512],
    /// The general registers that a call may change.
    general: [u64; 9],
    top: usize,
    /// From the lowest address up.
    stack: [u64; WORDS],
    heap: Vec<u8>,
    result: Vec<u8>,
}

/// Runs `call` on a painted stack.
pub fn watch<T>(heap: Heap, call: impl FnOnce() -> T) -> (std::thread::Result<T>, Box<Left>) {
    extern "C" fn enter(call: &mut &mut dyn FnMut()) {
        call()
    }
    // The result is placed directly on the heap so that no register has to move it.
    let (mut call, mut result) = (Some(call), Box::new_zeroed());
    let mut outcome = Ok(());
    let mut once = || outcome = catch_unwind(AssertUnwindSafe(|| _ = result.write(call.take().unwrap()())));
    // SAFETY: all zeros are valid words; the vectors are written before they are read or dropped.
    let mut left = unsafe {
        let mut left = Box::<Left>::new_zeroed();
        (&raw mut (*left.as_mut_ptr()).heap).write(Vec::new());
        (&raw mut (*left.as_mut_ptr()).result).write(Vec::new());
        left.assume_init()
    };
    // SAFETY: threads have 2 MiB of stack, of which this uses the free part; the fields are at these offsets.
    let mut run = || unsafe {
        std::arch::asm!(
            // The test moves its values out of the registers that a call preserves.
            "push rbx; push rbp; xor ebx, ebx; xor ebp, ebp",
            "lea rdi, [rsp - 8 * {words}]; mov ecx, {words}; rep stosq",
            "mov rdi, r12; call {enter}",
            "mov [r13 + 4096], rax; mov [r13 + 4104], rcx; mov [r13 + 4112], rdx; mov [r13 + 4120], rsi",
            "mov [r13 + 4128], rdi; mov [r13 + 4136], r8; mov [r13 + 4144], r9; mov [r13 + 4152], r10",
            "mov [r13 + 4160], r11; mov [r13 + 4168], rsp",
            "mov eax, 0xe6; xor edx, edx; xsave [r13]",
            "lea rsi, [rsp - 8 * {words}]; lea rdi, [r13 + 4176]; mov ecx, {words}; rep movsq",
            "pop rbp; pop rbx",
            words = const WORDS,
            enter = sym enter,
            inout("rax") PAINT => _,
            in("r12") &mut (&mut once as &mut dyn FnMut()),
            in("r13") &raw mut *left,
            inout("r14") 0 => _,
            inout("r15") 0 => _,
            clobber_abi("sysv64"),
        )
    };
    let heap = if heap == Heap::Searched { freed(run) } else { (run(), Vec::new()).1 };
    left.heap = heap;
    // SAFETY: the bytes are allocated and were zero before the call.
    left.result = unsafe { std::slice::from_raw_parts(result.as_ptr().cast(), size_of::<T>()) }.to_vec();
    // SAFETY: the call has written its result unless it panicked.
    (outcome.map(|()| unsafe { *result.assume_init() }), left)
}

impl Left {
    /// Whether the vector and mask registers hold nothing but zeros and parts of the result.
    pub fn vectors_are_clear(&self) -> bool {
        let of_result = |word: &u64| self.result.array_windows().any(|part| *part == word.to_le_bytes());
        self.vectors[20..52].iter().chain(&self.vectors[72..]).all(|word| *word == 0 || of_result(word))
    }

    /// The bytes of the result, padding included.
    pub fn result(&self) -> &[u8] {
        &self.result
    }

    /// How many bytes down the stack holds something other than paint and zeros.
    pub fn depth(&self) -> usize {
        8 * (WORDS - self.stack.iter().position(|&word| word != PAINT && word != 0).unwrap_or(WORDS))
    }

    /// How many bytes down the paint is gone.
    pub fn written(&self) -> usize {
        8 * (WORDS - self.stack.iter().position(|&word| word != PAINT).unwrap_or(WORDS))
    }

    /// Where eight bytes of `secret` are found.
    pub fn find(&self, secret: &[u8]) -> Vec<&'static str> {
        assert!(secret.len() >= 8);
        let parts: BTreeSet<_> = secret.as_chunks::<8>().0.iter().filter(|&&part| part != [0; 8]).collect();
        let bytes = |words: &[u64]| Vec::from_iter(words.iter().flat_map(|word| word.to_le_bytes()));
        let registers = bytes(&[&self.vectors[..], &self.general].concat());
        let stack = bytes(&self.stack[WORDS - self.depth() / 8..]);
        let places = [("registers", &registers), ("stack", &stack), ("heap", &self.heap)];
        let mut starts = vec![false; 1 << 24];
        let start = |part: &[u8; 8]| u64::from_le_bytes(*part) as usize % (1 << 24);
        parts.iter().for_each(|part| starts[start(part)] = true);
        let matches = |part| starts[start(part)] && parts.contains(part);
        let found = places.into_iter().filter(|(_, place)| place.array_windows().any(matches));
        found.map(|(name, _)| name).collect()
    }
}

/// Where a call's freed memory is searched.
#[derive(Clone, Copy, PartialEq)]
pub enum Heap {
    Searched,
    /// The call relies on the wiping allocator.
    Exempt,
}

/// Returns the result of `call`. Panics if the call leaves anything on the stack below the frame of the public
/// function, in a vector register or in the spare bytes of the result, or one of the `secrets` anywhere.
pub fn assert_cleared<T: Spare, F: FnOnce() -> T>(
    name: &'static str,
    heap: Heap,
    call: F,
    secrets: impl FnOnce(&T) -> Vec<Vec<u8>>,
) -> T {
    let own = OWN_BYTES + 2 * (size_of::<T>() + size_of_val(&call));
    let dropped = if std::mem::needs_drop::<F>() { 512 } else { 0 };
    SKIP.set(SKIPPING.load(Relaxed));
    LAST.take();
    let (result, left) = watch(heap, call);
    let (result, range) = (result.unwrap_or_else(|panic| resume_unwind(panic)), LAST.take());
    assert!(left.top - range.end <= own, "{name} has no guard");
    let skipped = SKIP.take();
    let (result, stale) = clear_again(result, &left.result);
    if skipped {
        eprintln!("{name}: {} bytes of stack, {stale} stale bytes in the result", left.written());
        assert!(
            left.top - left.written() >= range.start + SIGNAL_BYTES,
            "{name} goes {} bytes down",
            left.written()
        );
        assert!(left.depth() > own || !left.vectors_are_clear(), "{name} leaves nothing to clear");
        let seen =
            secrets(&result).into_iter().enumerate().filter(|(_, secret)| !left.find(secret).is_empty());
        SEEN.lock().unwrap().extend(seen.map(|(index, _)| (name, index)));
        return result;
    }
    assert!(stale == 0, "{name} leaves {stale} spare bytes of its result");
    let below = left.depth().saturating_sub(left.top - range.end);
    assert!(below <= LATER_BYTES + dropped, "{name} leaves words {below} bytes below its frame");
    assert!(dropped > 0 || left.vectors_are_clear(), "{name} leaves vector registers");
    for (index, secret) in secrets(&result).iter().enumerate() {
        let places = left.find(secret);
        assert!(places.is_empty(), "{name} leaves secret {index} in {places:?}");
    }
    result
}

/// Clears the spare bytes of `value` on a cleared stack and counts the bytes that differ from `before`.
fn clear_again<T: Spare>(value: T, before: &[u8]) -> (T, usize) {
    let mut value = Box::new(value);
    guarded(|| ());
    value.clear_spare();
    // SAFETY: the bytes are allocated; the spare ones are now zero.
    let after =
        unsafe { std::slice::from_raw_parts(black_box(&raw const *value).cast::<u8>(), size_of::<T>()) };
    let stale = after.iter().zip(before).filter(|(after, before)| after != before).count();
    (*value, stale)
}

/// Runs `test` without clearing, to measure the stack and to see that there is something to clear, such as the
/// `expected` secrets of some calls, and then with it.
pub fn both_ways(expected: &[(&str, usize)], test: impl Fn()) {
    for skipping in [true, false] {
        SKIPPING.store(skipping, Relaxed);
        test();
    }
    let seen = SEEN.lock().unwrap();
    eprintln!("found without clearing: {seen:?}");
    assert!(expected.iter().all(|secret| seen.contains(secret)));
}

static SKIPPING: AtomicBool = AtomicBool::new(false);
static SEEN: Mutex<BTreeSet<(&str, usize)>> = Mutex::new(BTreeSet::new());
