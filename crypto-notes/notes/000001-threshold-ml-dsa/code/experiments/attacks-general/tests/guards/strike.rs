//! Faults of memory in compiled code, with no hook in the crate under test. A value gets pages of its own, and these
//! pages trap each access. So a play can give chosen reads of the value other bytes for as long as these reads last.
//! A read is a load that begins inside the value. A wider load that begins before it is not counted, and neither is
//! an instruction that also writes. Such a load finds the struck bytes if it falls between two chosen reads, and the
//! count of loads in a copy depends on the memcpy of the machine. A call may wipe and free the value, and must not
//! change it otherwise. The tool serves one thread, so each test of a file with two tests takes alone first.
//! It needs Linux on x86-64.
#![allow(unsafe_code, dead_code)]
use libc::{c_int, c_void, siginfo_t, ucontext_t};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ops::Range;
use std::sync::atomic::Ordering::SeqCst;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::{Mutex, MutexGuard, Once, PoisonError};

const PAGE: usize = 4096;
const TRAP_FLAG: i64 = 0x100;
const STORE: i64 = 2;
/// A fault that lasts to the end of the call.
pub const END: usize = usize::MAX;

thread_local! {
    static APART: Cell<bool> = const { Cell::new(false) };
}
static BLOCKS: [(AtomicUsize, AtomicUsize); 4096] =
    [const { (AtomicUsize::new(0), AtomicUsize::new(0)) }; 4096];

/// The allocator of the system, which gives each block whole pages inside a call of apart.
pub struct Paged;

fn pages(size: usize) -> Layout {
    Layout::from_size_align(size.next_multiple_of(PAGE), PAGE).unwrap()
}

unsafe impl GlobalAlloc for Paged {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if APART.try_with(Cell::get) != Ok(true) {
            return unsafe { System.alloc(layout) };
        }
        let p = unsafe { System.alloc_zeroed(pages(layout.size())) };
        let free = BLOCKS.iter().find(|b| b.0.compare_exchange(0, p as usize, SeqCst, SeqCst).is_ok());
        free.unwrap_or_else(|| std::process::abort()).1.store(layout.size(), SeqCst);
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        let listed = || BLOCKS.iter().find(|b| b.0.load(SeqCst) == p as usize);
        match if (p as usize).is_multiple_of(PAGE) { listed() } else { None } {
            Some(block) => {
                if (p as usize..p as usize + layout.size()).contains(&get(AT)) && ON.swap(false, SeqCst) {
                    protect(libc::PROT_READ | libc::PROT_WRITE);
                }
                block.0.store(0, SeqCst);
                unsafe { System.dealloc(p, pages(layout.size())) }
            }
            None => unsafe { System.dealloc(p, layout) },
        }
    }
}

/// The turn of a test, which it holds from its first line to its end.
pub fn alone() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Makes a value whose blocks lie apart.
pub fn apart<T>(make: impl FnOnce() -> T) -> T {
    APART.set(true);
    let made = make();
    APART.set(false);
    made
}

/// Some bytes inside a block that lies apart.
#[derive(Clone, Copy)]
pub struct Place {
    at: usize,
    len: usize,
}

impl Place {
    /// The one live block of this length that passes the test.
    pub fn block(len: usize, test: impl Fn(&[u8]) -> bool) -> Place {
        let live = BLOCKS.iter().map(|b| Place { at: b.0.load(SeqCst), len: b.1.load(SeqCst) });
        let found: Vec<_> = live.filter(|b| b.at != 0 && b.len == len && test(&b.bytes())).collect();
        assert_eq!(found.len(), 1, "one block");
        found[0]
    }

    /// The bytes of a value in a box that lies apart.
    pub fn of<T>(value: &T) -> Place {
        Place { at: &raw const *value as usize, len: size_of::<T>() }
    }

    /// The bytes of a list that lies apart.
    pub fn of_list<T>(list: &[T]) -> Place {
        Place { at: list.as_ptr() as usize, len: size_of_val(list) }
    }

    pub fn part(self, part: Range<usize>) -> Place {
        assert!(part.end <= self.len);
        Place { at: self.at + part.start, len: part.len() }
    }

    pub fn bytes(self) -> Vec<u8> {
        // SAFETY: the block is live. The read is outside Rust's rules, as a fault is.
        (0..self.len).map(|i| unsafe { ((self.at + i) as *const u8).read_volatile() }).collect()
    }

    /// A lasting change.
    pub fn write(self, bytes: &[u8]) {
        assert_eq!(bytes.len(), self.len);
        copy(bytes.as_ptr() as usize, self.at, self.len);
    }
}

fn copy(from: usize, to: usize, len: usize) {
    for i in 0..len {
        // SAFETY: as in Place::bytes.
        unsafe { ((to + i) as *mut u8).write_volatile(((from + i) as *const u8).read_volatile()) }
    }
}

static ON: AtomicBool = AtomicBool::new(false);
static STATE: [AtomicUsize; 10] = [const { AtomicUsize::new(0) }; 10];
const AT: usize = 0;
const LEN: usize = 1;
const SOUND: usize = 2;
const STRUCK: usize = 3;
const CHANGE: usize = 4;
const FROM: usize = 5;
const UNTIL: usize = 6;
const SPAN: usize = 7;
const READS: usize = 8;
const STEPS: usize = 9;

fn get(i: usize) -> usize {
    STATE[i].load(SeqCst)
}

fn watched() -> Range<usize> {
    get(AT) / PAGE * PAGE..(get(AT) + get(LEN)).next_multiple_of(PAGE)
}

fn protect(how: c_int) {
    // SAFETY: the pages hold one block alone.
    assert_eq!(unsafe { libc::mprotect(watched().start as *mut c_void, watched().len(), how) }, 0);
}

/// An access to the pages. It opens them for some instructions. A load that begins inside the value counts as a read.
extern "C" fn accessed(_: c_int, info: *mut siginfo_t, context: *mut c_void) {
    let at = unsafe { (*info).si_addr() } as usize;
    if !ON.load(SeqCst) || !watched().contains(&at) {
        std::process::abort();
    }
    protect(libc::PROT_READ | libc::PROT_WRITE);
    STATE[STEPS].store(1, SeqCst);
    let registers = unsafe { &mut (*context.cast::<ucontext_t>()).uc_mcontext.gregs };
    if (get(AT)..get(AT) + get(LEN)).contains(&at) && registers[libc::REG_ERR as usize] & STORE == 0 {
        if STATE[READS].fetch_add(1, SeqCst) + 1 == get(FROM) {
            copy(get(STRUCK), get(AT), get(LEN));
            STATE[CHANGE].store(1, SeqCst);
        }
        STATE[STEPS].store(get(SPAN), SeqCst);
    }
    registers[libc::REG_EFL as usize] |= TRAP_FLAG;
}

/// One instruction has run. After the last one the fault ends if its last read is over, and the pages close.
extern "C" fn stepped(_: c_int, _: *mut siginfo_t, context: *mut c_void) {
    if STATE[STEPS].fetch_sub(1, SeqCst) > 1 {
        return;
    }
    unsafe { (*context.cast::<ucontext_t>()).uc_mcontext.gregs[libc::REG_EFL as usize] &= !TRAP_FLAG };
    if ON.load(SeqCst) {
        if get(READS) + 1 >= get(UNTIL) && STATE[CHANGE].swap(0, SeqCst) == 1 {
            copy(get(SOUND), get(AT), get(LEN));
        }
        protect(libc::PROT_NONE);
    }
}

/// Ends the watch and the fault, also in a panic. A call that frees the value has ended them already.
struct Watch;

impl Drop for Watch {
    fn drop(&mut self) {
        if ON.swap(false, SeqCst) {
            protect(libc::PROT_READ | libc::PROT_WRITE);
            if STATE[CHANGE].swap(0, SeqCst) == 1 {
                copy(get(SOUND), get(AT), get(LEN));
            }
        }
    }
}

/// Runs the call, in which the reads with a number in the range, counted from 1, find the struck bytes at the place.
/// Accesses within span instructions of a first one are one read. It gives the result and the count of reads.
pub fn struck<T>(
    place: Place,
    bytes: &[u8],
    reads: Range<usize>,
    span: usize,
    call: impl FnOnce() -> T,
) -> (T, usize) {
    static HANDLERS: Once = Once::new();
    HANDLERS.call_once(|| {
        for (signal, handler) in
            [(libc::SIGSEGV, accessed as *const () as usize), (libc::SIGTRAP, stepped as *const () as usize)]
        {
            // SAFETY: the handlers read and write atomics, call mprotect, and read two buffers that outlive Watch.
            unsafe {
                let mut action: libc::sigaction = std::mem::zeroed();
                (action.sa_sigaction, action.sa_flags) = (handler, libc::SA_SIGINFO);
                assert_eq!(libc::sigaction(signal, &action, std::ptr::null_mut()), 0);
            }
        }
    });
    let sound = place.bytes();
    assert_eq!(bytes.len(), place.len);
    let (true_at, struck_at) = (sound.as_ptr() as usize, bytes.as_ptr() as usize);
    let state = [place.at, place.len, true_at, struck_at, 0, reads.start, reads.end, span, 0];
    state.iter().zip(&STATE).for_each(|(&value, cell)| cell.store(value, SeqCst));
    let watch = Watch;
    ON.store(true, SeqCst);
    protect(libc::PROT_NONE);
    let result = call();
    drop(watch);
    (result, get(READS))
}
