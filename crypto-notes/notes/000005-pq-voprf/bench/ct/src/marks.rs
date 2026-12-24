//! Added by the build `marked`. A case makes several calls, and each call clears what the one before it left. Hence, for scan, the scratch
//! registers and the stack are copied after every call to memory that scan compares, and anything the case itself left is cleared before a
//! call. For steptaint, the case's own code runs in the mode for secrets and its calls of the interface in the caller's mode.
#![allow(static_mut_refs)]
use crate::mode;
use ctcheck::{Case, Env};
use std::alloc::{GlobalAlloc, Layout, System};
use std::arch::{asm, global_asm};
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use sylvanite_ct::guard::guarded;

/// Set by the level LEVEL+left.
pub static LEFT: AtomicBool = AtomicBool::new(false);

const CALLS: usize = 96;
const STACK: usize = 80 << 10;

#[repr(C, align(64))]
struct Room<const N: usize>([[u8; N]; CALLS]);

/// The names appear in the reports.
#[unsafe(no_mangle)]
static mut left_in_registers: Room<256> = Room([[0; 256]; CALLS]);
#[unsafe(no_mangle)]
static mut left_in_vectors: Room<4096> = Room([[0; 4096]; CALLS]);
#[unsafe(no_mangle)]
static mut left_on_stack: Room<STACK> = Room([[0; STACK]; CALLS]);
static mut NEXT: usize = 0;
#[unsafe(no_mangle)]
static mut left_in_blocks: u64 = 0;

/// The tools' heaps hand out no block twice, and sessions allocate more than they hold. Hence freed blocks are reused, for scan once their
/// contents have been summed. The cases run on one thread.
pub struct Pool;
static mut FREE: [*mut u8; 64] = [std::ptr::null_mut(); 64];

fn class(l: Layout) -> u32 {
    l.size().max(l.align()).max(8).next_power_of_two().ilog2()
}

unsafe impl GlobalAlloc for Pool {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe {
            let (p, c) = (FREE[class(l) as usize], class(l));
            if p.is_null() {
                return System.alloc(Layout::from_size_align_unchecked(1 << c, 1 << c.min(12)));
            }
            FREE[c as usize] = p.cast::<*mut u8>().replace(std::ptr::null_mut());
            p
        }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe {
            if LEFT.load(Relaxed) {
                let words = std::slice::from_raw_parts(p.cast::<u64>(), l.size().div_ceil(8));
                left_in_blocks = words.iter().fold(left_in_blocks, |s, &w| s.rotate_left(7).wrapping_add(w));
            }
            p.cast::<*mut u8>().write(FREE[class(l) as usize]);
            FREE[class(l) as usize] = p;
        }
    }
}

unsafe extern "C" {
    fn look();
}

#[cfg(target_arch = "x86_64")]
global_asm!(
    ".text", "look:", "push rbx", "pushfq",
    "mov rbx, [rip + {next}]", "shl rbx, 8", "add rbx, [rip + left_in_registers@GOTPCREL]", "pop qword ptr [rbx]",
    ".set n, 8", ".irp r,rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11", "mov [rbx + n], \\r", ".set n, n + 8", ".endr",
    "mov rbx, [rip + {next}]", "mov rdi, rbx", "shl rdi, 12", "add rdi, [rip + left_in_vectors@GOTPCREL]",
    "mov eax, 0xe7", "xor edx, edx", "xsave [rdi]",
    "imul rdi, rbx, {stack}", "add rdi, [rip + left_on_stack@GOTPCREL]", "lea rsi, [rsp - {stack}]", "mov ecx, {stack}", "rep movsb",
    "inc rbx", "mov [rip + {next}], rbx", "pop rbx", "ret",
    next = sym NEXT, stack = const STACK,
);

#[cfg(target_arch = "aarch64")]
global_asm!(
    ".text", ".p2align 2", "look:", "stp x19, x20, [sp, #-16]!",
    "adrp x19, {next}", "ldr x19, [x19, :lo12:{next}]",
    "adrp x20, :got:left_in_registers", "ldr x20, [x20, :got_lo12:left_in_registers]", "add x20, x20, x19, lsl #8",
    ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18", "str x\\r, [x20, #8 * \\r]", ".endr",
    "mrs x0, nzcv", "mrs x1, fpsr", "stp x0, x1, [x20, #160]",
    "adrp x20, :got:left_in_vectors", "ldr x20, [x20, :got_lo12:left_in_vectors]", "add x20, x20, x19, lsl #12",
    ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "str q\\r, [x20, #16 * \\r]", ".endr",
    "adrp x20, :got:left_on_stack", "ldr x20, [x20, :got_lo12:left_on_stack]", "mov x0, #({stack} >> 12)", "lsl x0, x0, #12", "madd x20, x19, x0, x20", "sub x1, sp, x0",
    "1:", "ldr x2, [x1], #8", "str x2, [x20], #8", "subs x0, x0, #8", "b.ne 1b",
    "add x19, x19, #1", "adrp x0, {next}", "str x19, [x0, :lo12:{next}]", "ldp x19, x20, [sp], #16", "ret",
    next = sym NEXT, stack = const STACK,
);

/// Clears the scratch registers and the stack below the caller.
#[inline(always)]
fn clear() {
    guarded(|| ());
    // SAFETY: nothing below the stack pointer is in use.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("lea rdi, [rsp - 4096]", "rep stosb", out("rdi") _, inout("rcx") 4096usize => _, in("al") 0u8)
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("sub {p}, sp, #4096", "1:", "stp xzr, xzr, [{p}], #16", "mov {q}, sp", "cmp {p}, {q}", "b.ne 1b", p = out(reg) _, q = out(reg) _)
    };
}

/// Secrets in all scratch registers, in the flags, on the stack and on the heap, and a product that needs the mode for secrets.
fn planted(e: &mut Env) {
    let s = e.words::<8>();
    e.run(|| guarded(|| {
        drop(black_box(black_box([s; 64]).to_vec()));
        // SAFETY: the only registers written are those declared as clobbered, by instructions available at the level.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            if is_x86_feature_detected!("avx512bw") {
                asm!(".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "vmovdqu64 zmm\\r, [rdi]", ".endr",
                    ".irp r,0,1,2,3,4,5,6,7", "kmovq k\\r, [rdi]", ".endr", in("rdi") &s, clobber_abi("sysv64"));
            }
            asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15", "vmovdqu ymm\\r, [rdi]", ".endr", "vpmuludq ymm0, ymm0, ymm0",
                ".irp r,rax,rcx,rdx,rsi,r8,r9,r10,r11,rdi", "mov \\r, [rdi]", ".endr", "cmp rax, 0", in("rdi") &s, clobber_abi("sysv64"));
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "ldr q\\r, [x0]", ".endr",
                ".irp r,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,0", "ldr x\\r, [x0]", ".endr", "cmp x0, #0", in("x0") &s, out("x18") _,
                out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _, out("v14") _, out("v15") _, clobber_abi("C"));
        }
    }));
    e.show(&s)
}

pub const PLANTED: Case = Case { name: "api_planted", run: planted, timed: false };

static mut SAVED: Option<mode::Saved> = None;

pub fn around(interface: bool) -> [fn(); 3] {
    // A run takes its blocks from the tool's heap.
    unsafe { FREE = [std::ptr::null_mut(); 64] };
    if !LEFT.load(Relaxed) {
        // Code of the case itself runs in the mode for secrets, so that any report belongs to the calls.
        let around: [fn(); 3] = [|| unsafe { mode::leave(SAVED.take().unwrap()) }, || unsafe { SAVED = Some(mode::enter()) }, || ()];
        interface.then(around[1]);
        return if interface { around } else { [|| (); 3] };
    }
    // SAFETY: look takes no arguments, returns nothing, and preserves the callee-saved registers.
    let look = unsafe { std::mem::transmute::<unsafe extern "C" fn(), fn()>(look) };
    [|| { assert!(unsafe { NEXT } < CALLS - 8); clear() }, look, look]
}

#[inline(always)]
pub fn end() {
    unsafe { SAVED.take() }.map(mode::leave);
    if LEFT.load(Relaxed) {
        unsafe { NEXT = 0 };
        clear()
    }
}
