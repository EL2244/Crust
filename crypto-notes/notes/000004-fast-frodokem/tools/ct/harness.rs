//! The program that `check.py` runs under valgrind and the tracer: the library's public interface, as
//! `cargo build --release` compiles it, with no feature and no cfg of its own. The cases are in
//! `frodo.rs`.
//!
//! Usage: `harness memcheck|trace|values CONFIGURATION CASE [OFFSET OFFSET OFFSET]`.
//!
//! - `memcheck` runs CASE once with the secrets marked undefined, checks that the marking reached
//!   every byte of the result that depends on them, and checks the result.
//! - `trace` runs CASE once for each secret of a fixed list, between calls of `ct_begin` and
//!   `ct_end`, which the tracer looks for.
//! - `values` is `trace` on eight of the secrets.
//!
//! CONFIGURATION is the processor whose choice of routines the library makes: `aesni`, `vaes`,
//! `clx`, `icx`, `spr`, `gnr` or `zen4` on x86-64, and `n1`, `v1`, `nosha3` (V1 without the SHA-3
//! instructions) or `sha3` (another core with them) on aarch64.

mod frodo;

use std::hint::black_box;
use std::process::exit;

use fastfrodo::error::OpaqueError;

/// Bytes that the random source can give in one run. A draw takes 112.
const ENTROPY_LEN: usize = 192;
/// The runs of a trace. The tracer ignores the first.
const RUNS: usize = 24;

// Valgrind's client requests (valgrind.h, memcheck.h). Outside valgrind each is a no-op that
// returns the default.
const RUNNING_ON_VALGRIND: u64 = 0x1001;
const CHANGE_ERR_DISABLEMENT: u64 = 0x1801;
const MAKE_MEM_UNDEFINED: u64 = 0x4d43_0001;
const MAKE_MEM_DEFINED: u64 = 0x4d43_0002;
const GET_VBITS: u64 = 0x4d43_0008;

#[inline(never)]
fn request(code: u64, a: u64, b: u64, c: u64) -> u64 {
    let block = [code, a, b, c, 0, 0];
    let result;
    // SAFETY: the rotations add up to a multiple of 64 and the last instruction changes nothing,
    // so the block leaves every register as it was; valgrind reads `block`, which is live.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        std::arch::asm!(
            "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
            inout("rdx") 0u64 => result, in("rax") block.as_ptr(), in("rdi") 0u64,
        );
    }
    // SAFETY: as above.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        std::arch::asm!(
            "ror x12, x12, #3", "ror x12, x12, #13", "ror x12, x12, #51", "ror x12, x12, #61",
            "orr x10, x10, x10",
            inout("x3") 0u64 => result, in("x4") block.as_ptr(), in("x10") 0u64, in("x12") 0u64,
        );
    }
    result
}

fn mark_secret(bytes: &[u8]) {
    request(MAKE_MEM_UNDEFINED, bytes.as_ptr() as u64, bytes.len() as u64, 0);
}

fn mark_public(bytes: &[u8]) {
    request(MAKE_MEM_DEFINED, bytes.as_ptr() as u64, bytes.len() as u64, 0);
}

/// How many bytes of `bytes` memcheck holds wholly undefined. Records no error.
fn secret_bytes(bytes: &[u8]) -> usize {
    let mut bits = vec![0u8; bytes.len()];
    let answer = request(GET_VBITS, bytes.as_ptr() as u64, bits.as_mut_ptr() as u64, bytes.len() as u64);
    assert_eq!(answer, 1, "valgrind did not answer the request for validity bits");
    black_box(&mut bits).iter().filter(|&&b| b == 0xff).count()
}

/// The tracer starts recording at the first instruction of this function.
#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn ct_begin() {
    black_box(1u8);
}

/// The tracer stops recording at the first instruction of this function.
#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn ct_end() {
    black_box(2u16);
}

// The planted leaks. Nothing calls them in the binary as it is linked. `check.py` copies the binary
// and sends the entry of one routine through one of these, using the no-ops and the jump at its
// end. Each reads behind one pointer argument, some at an offset. `branch` branches on a bit,
// `flags` branches on flags that have passed through another instruction and a jump, `joined`
// branches ahead of a branch on a public value that leads to the same place, `address` loads
// from an address made of a byte and drops the loaded value, `test` computes a result that
// does not vary, `prefetch` prefetches, `division` divides by a byte, `count` repeats a load,
// `masked` loads under a mask, `select` moves on a condition, `shift` shifts by a byte, `mask` moves
// on a bit that says whether a word is zero, and `upper` shifts by the upper half of a 256-bit
// register.
#[cfg(target_arch = "x86_64")]
std::arch::global_asm!(
    r#"
    .text
    .macro open name
    .globl \name
    .type \name, @function
\name:
    .endm
    .macro close name
    .fill 16, 1, 0x90
    .byte 0xe9
    .long 0
    .size \name, . - \name
    .endm
    .macro plant n, reg, at=0
    open ct_plant_branch_\n
    testb $1, \at(\reg)
    jz 1f
    nop
1:  close ct_plant_branch_\n
    open ct_plant_flags_\n
    movzbl \at(\reg), %eax
    leaq 1f(%rip), %r11
    cmpl $128, %eax
    movl $0, %eax
    incq %rax                   // keeps the carry
    jmp *%r11
1:  jc 2f
    nop
2:  close ct_plant_flags_\n
    open ct_plant_joined_\n
    movl $1, %eax
    testb $1, \at(\reg)
    jnz 2f
1:  nop
    jmp 3f
2:  testl %eax, %eax
    jnz 1b
    nop
3:  close ct_plant_joined_\n
    open ct_plant_address_\n
    movzbl \at(\reg), %eax
    leaq CT_TABLE(%rip), %r11
    movzbl (%r11,%rax), %eax
    xorl %eax, %eax
    close ct_plant_address_\n
    open ct_plant_test_\n
    movq \at(\reg), %r11
    xorl %eax, %eax
    imulq %r11, %rax            // zero whatever the secret, like a test that random keys all pass
    close ct_plant_test_\n
    open ct_plant_prefetch_\n
    prefetcht0 \at(\reg)
    close ct_plant_prefetch_\n
    open ct_plant_division_\n
    movzbl \at(\reg), %r11d
    orl $1, %r11d
    push %rdx
    movl $255, %eax
    xorl %edx, %edx
    divl %r11d
    pop %rdx
    close ct_plant_division_\n
    open ct_plant_count_\n
    movzbl \at(\reg), %eax
    push %rcx
    push %rsi
    push %rdi
    movl %eax, %ecx
    andl $7, %ecx
    leaq CT_TABLE(%rip), %rsi
    leaq -64(%rsp), %rdi
    rep movsb
    pop %rdi
    pop %rsi
    pop %rcx
    close ct_plant_count_\n
    open ct_plant_masked_\n
    kmovw \at(\reg), %k1
    vmovdqu8 CT_TABLE(%rip), %xmm14 {%k1} {z}
    close ct_plant_masked_\n
    open ct_plant_select_\n
    movzbl \at(\reg), %r11d
    cmpl $256, %r11d            // never equal, so the move is never made
    movl $0, %r11d
    movl $0, %eax
    cmoveq %r11, %rax
    close ct_plant_select_\n
    open ct_plant_shift_\n
    movzbl \at(\reg), %r11d
    movl $1, %eax
    shlxq %r11, %rax, %rax
    close ct_plant_shift_\n
    open ct_plant_mask_\n
    movq \at(\reg), %rax
    orq $1, %rax
    movq %rax, %r11
    negq %rax
    orq %r11, %rax
    shrq $63, %rax              // one in every run
    movl $0, %r11d
    testq %rax, %rax
    cmoveq %r11, %rax
    close ct_plant_mask_\n
    open ct_plant_upper_\n
    vpxor %xmm14, %xmm14, %xmm14
    vinserti128 $1, \at(\reg), %ymm14, %ymm15
    vpsllvd %ymm15, %ymm14, %ymm14
    close ct_plant_upper_\n
    .endm
    plant 0, %rdi
    plant 1, %rsi
    plant 2, %rdx
    plant 0_200, %rdi, 200
    plant 2_16, %rdx, 16
    plant 4, %r8
    "#,
    options(att_syntax, raw)
);

#[cfg(target_arch = "aarch64")]
std::arch::global_asm!(
    r#"
    .text
    .macro open name
    .globl \name
    .type \name, %function
\name:
    .endm
    .macro close name
    nop
    .inst 0x14000000
    .size \name, . - \name
    .endm
    .macro plant n, reg, at=0
    open ct_plant_branch_\n
    ldrb w16, [\reg, #\at]
    tbz w16, #0, 1f
    nop
1:  close ct_plant_branch_\n
    open ct_plant_flags_\n
    ldrb w16, [\reg, #\at]
    adr x17, 1f
    cmp w16, #128
    adcs xzr, xzr, xzr          // zero or not by the carry
    br x17
1:  b.eq 2f
    nop
2:  close ct_plant_flags_\n
    open ct_plant_joined_\n
    ldrb w16, [\reg, #\at]
    mov x17, #1
    tbnz w16, #0, 2f
1:  nop
    b 3f
2:  cbnz x17, 1b
    nop
3:  close ct_plant_joined_\n
    open ct_plant_address_\n
    ldrb w16, [\reg, #\at]
    adrp x17, CT_TABLE
    add x17, x17, :lo12:CT_TABLE
    ldrb w16, [x17, x16]
    mov w16, #0
    close ct_plant_address_\n
    open ct_plant_test_\n
    ldr x16, [\reg, #\at]
    mul x17, x16, xzr           // zero whatever the secret, like a test that random keys all pass
    nop
    close ct_plant_test_\n
    open ct_plant_prefetch_\n
    prfm pldl1keep, [\reg, #\at]
    close ct_plant_prefetch_\n
    open ct_plant_division_\n
    ldrb w16, [\reg, #\at]
    mov w17, #255
    udiv w17, w17, w16
    nop
    close ct_plant_division_\n
    open ct_plant_select_\n
    ldrb w16, [\reg, #\at]
    cmp w16, #256               // never equal, so the result is always zero
    csel x17, x30, xzr, eq
    nop
    close ct_plant_select_\n
    open ct_plant_shift_\n
    ldrb w16, [\reg, #\at]
    mov x17, #1
    lsl x17, x17, x16
    nop
    close ct_plant_shift_\n
    open ct_plant_mask_\n
    ldr x16, [\reg, #\at]
    orr x16, x16, #1
    neg x17, x16
    orr x16, x16, x17
    lsr x16, x16, #63           // one in every run
    cmp x16, #0
    csel x17, x30, xzr, eq
    nop
    close ct_plant_mask_\n
    .endm
    plant 0, x0
    plant 1, x1
    plant 1_16, x1, 16
    plant 1_64, x1, 64
    plant 2_16, x2, 16
    plant 3_16, x3, 16
    plant 3_64, x3, 64
    plant 5, x5
    "#,
    options(raw)
);

unsafe extern "C" {
    fn ct_plant_branch_0();
}

/// What the planted loads read, and the symbol that OFFSET is measured from.
#[unsafe(no_mangle)]
static CT_TABLE: [u8; 256] = [0; 256];

/// The bytes that the random source gives in one run.
struct Secrets {
    entropy: [u8; ENTROPY_LEN],
    drawn: usize,
}

static mut SECRETS: Secrets = Secrets { entropy: [0; ENTROPY_LEN], drawn: 0 };

fn secrets() -> &'static mut Secrets {
    // SAFETY: the program has one thread, and no caller keeps the reference across a call that
    // takes another.
    unsafe { &mut *(&raw mut SECRETS) }
}

fn entropy_source(dest: &mut [u8]) -> Result<(), OpaqueError> {
    let s = secrets();
    dest.copy_from_slice(&s.entropy[s.drawn..s.drawn + dest.len()]);
    s.drawn += dest.len();
    mark_secret(dest);
    Ok(())
}

fn pseudorandom(seed: u64, out: &mut [u8]) {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x2545_f491_4f6c_dd1d;
    for byte in out {
        x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        *byte = (z ^ (z >> 31)) as u8;
    }
}

/// Turns memcheck's reports on or off. It follows the marking either way.
fn report(on: bool) {
    request(CHANGE_ERR_DISABLEMENT, if on { u64::MAX } else { 1 }, 0, 0);
}

/// Runs `op` between the markers, with memcheck's reports on.
#[inline(always)]
fn recorded<T>(op: impl FnOnce() -> T) -> T {
    report(true);
    ct_begin();
    let r = op();
    ct_end();
    report(false);
    r
}

/// Fails unless at least `least` bytes of `result` carry the marking, then declassifies them.
fn declassify(result: &[u8], least: usize) {
    if request(RUNNING_ON_VALGRIND, 0, 0, 0) != 0 {
        let found = secret_bytes(result);
        println!("secret bytes in the result: {found} of {}", result.len());
        assert!(found >= least, "the marking reached {found} bytes of the result, not {least}");
    }
    mark_public(result);
}

/// Writes the values of the named processor into the library's records of the features, of the
/// core and of the registers of AVX-512. The three records lie `offsets` bytes from `CT_TABLE`.
#[cfg(target_arch = "x86_64")]
fn choose(configuration: &str, offsets: &[isize]) {
    use std::sync::atomic::{AtomicU8, AtomicU32, Ordering::Relaxed};
    let words = fastfrodo::cpu::features().words();
    let &[features, core, extended] = offsets else { usage() };
    let place = |offset| (CT_TABLE.as_ptr() as isize + offset) as *const u8;
    // SAFETY: `check.py` took the offsets from the symbol table and checked the sizes: five aligned
    // words, of which four are features and one is a state, and a byte. All are atomics.
    let (record, core) = unsafe {
        (std::slice::from_raw_parts(place(features).cast::<AtomicU32>(), 5), &*place(core).cast::<AtomicU8>())
    };
    let at = (0..2)
        .find(|&at| (0..4).all(|i| record[at + i].load(Relaxed) == words[i]))
        .expect("the record of detected features is not at OFFSET");
    // Intel's, with the hint to avoid 512 bits, with AVX-512 (F, BW, VL and VNNI), with VAES, and
    // the library's number for the family.
    let (intel, avoid_zmm, avx512, vaes, family) = match configuration {
        "aesni" => (0, 0, 0, 0, 3),
        "vaes" => (0, 0, 0, 1, 3),
        "clx" => (1, 1, 1, 0, 1),
        "icx" => (1, 1, 1, 1, 1),
        "spr" => (1, 0, 1, 1, 1),
        "gnr" => (1, 0, 1, 1, 4),
        "zen4" => (0, 0, 1, 1, 3),
        _ => usage(),
    };
    record[at].store(words[0] & !(1 << 30) | intel << 30, Relaxed);
    let wide = 1 << 16 | 3 << 30;
    record[at + 2].store(words[2] & !(wide | 1 << 14) | avoid_zmm << 14 | avx512 * wide, Relaxed);
    record[at + 3].store(words[3] & !(1 << 9 | 1 << 11) | vaes << 9 | avx512 << 11, Relaxed);
    core.store(family, Relaxed);
    if avx512 == 0 {
        // SAFETY: a byte, as above. The library writes 1 where the registers are absent.
        unsafe { &*place(extended).cast::<AtomicU8>() }.store(1, Relaxed);
    }
}

/// Names the core and its features to the library, which selects the routines by them.
#[cfg(target_arch = "aarch64")]
fn choose(configuration: &str, _offsets: &[isize]) {
    use fastfrodo::cpu::aarch64::{Sha3, init_from_hwcap};
    unsafe extern "C" {
        safe fn getauxval(kind: u64) -> u64;
    }
    // Valgrind clears most bits of AT_HWCAP. These are the ones that a build for Neoverse N1 asks
    // for (FPHP, ASIMDHP, ASIMDRDM, LRCPC) and, for v1 and sha3, SHA3. Valgrind cannot run the DIT
    // instructions, so that bit stays as it is found: clear under valgrind, set in a trace run on V1.
    const FLOOR: u64 = 1 << 9 | 1 << 10 | 1 << 12 | 1 << 15;
    let (midr, bits) = match configuration {
        "n1" => (0x413f_d0c1, FLOOR),
        "nosha3" => (0x411f_d401, FLOOR),
        "v1" => (0x411f_d401, FLOOR | 1 << 17),
        "sha3" => (0, FLOOR | 1 << 17),
        _ => usage(),
    };
    let found = getauxval(16) & !(u64::from(configuration == "nosha3") << 17);
    // SAFETY: qemu emulates the named core, which has every feature claimed. An instruction that
    // valgrind cannot run ends the program, and the check with it.
    assert!(unsafe { init_from_hwcap(found | bits, Some(midr)) });
    assert_eq!(Sha3::get().is_some(), matches!(configuration, "v1" | "sha3"));
}

/// The library wipes the stack below its frames. Valgrind maps the stack only as far down as the
/// stack pointer has been, so this takes it there first.
#[inline(never)]
fn grow_stack() {
    black_box(&mut [0u8; 1 << 17]);
}

/// Puts four blocks of each size up to 1,032 bytes into the per-thread cache of glibc's malloc.
/// Without this, malloc can give the first run a leftover block that is larger than asked for,
/// which `free` then caches under its own size. The second run finds none of the size it asks
/// for, and takes another path through malloc than the runs after it. Four blocks are more than a
/// case holds at once and fewer than the cache takes. With `uncached-allocator` there is no cache to fill.
fn fill_malloc_cache() {
    unsafe extern "C" {
        safe fn malloc(size: usize) -> *mut u8;
        fn malloc_usable_size(block: *mut u8) -> usize;
        fn free(block: *mut u8);
    }
    for size in (24..=1032).step_by(16) {
        let blocks = [(); 4].map(|()| {
            // A larger block is never freed, so malloc cannot offer it again.
            (0..64)
                .map(|_| black_box(malloc(size)))
                // SAFETY: malloc has just returned the pointer, and a null one is allowed.
                .find(|&block| unsafe { malloc_usable_size(block) } == size)
                .expect("malloc gave no block of exactly the size asked for")
        });
        // SAFETY: each block came from malloc and is freed once.
        blocks.into_iter().for_each(|block| unsafe { free(block) });
    }
}

fn usage() -> ! {
    eprintln!("usage: harness memcheck|trace|values CONFIGURATION CASE [OFFSET OFFSET OFFSET]");
    exit(64)
}

fn main() {
    // Keeps the planted leaks in the binary.
    black_box(ct_plant_branch_0 as unsafe extern "C" fn());
    report(false);
    grow_stack();
    let args: Vec<String> = std::env::args().collect();
    let [mode, configuration, case] = [1, 2, 3].map(|i| args.get(i).map_or_else(|| usage(), String::as_str));
    let offsets: Vec<isize> = args[4..].iter().map(|s| s.parse().unwrap_or_else(|_| usage())).collect();
    choose(configuration, &offsets);
    fastfrodo::rng::install_entropy_source(entropy_source).unwrap();
    // Memcheck brings its own malloc.
    if mode != "memcheck" {
        fill_malloc_cache();
    }
    match mode {
        "memcheck" => {
            assert_ne!(request(RUNNING_ON_VALGRIND, 0, 0, 0), 0, "not running under valgrind");
            frodo::run(case, 0, true);
        }
        "trace" => (0..RUNS).for_each(|i| frodo::run(case, i, false)),
        "values" => (0..8).for_each(|i| frodo::run(case, i, false)),
        _ => usage(),
    }
    report(true);
    println!("done");
}
