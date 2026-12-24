//! The control of `ct.sh`: a branch, an index, a division, operations in floating point, freed blocks of each kind
//! and a dead frame with a secret, which the check must report, and the same on an opened value, which it must not.
use std::hint::black_box;

#[path = "src/library.rs"]
mod library;
#[path = "registry/src/outside.rs"]
mod outside;

#[inline(never)]
fn branch(x: u64) -> u64 {
    if x & 1 == 1 {
        return black_box(std::process::id() as u64);
    }
    0
}

/// The secret reaches the jump through a carry alone.
#[cfg(not(all(valgrind, target_arch = "aarch64")))]
#[inline(never)]
fn carry(x: u64, bound: u128) -> u64 {
    if (x as u128) < bound {
        return black_box(std::process::id() as u64);
    }
    0
}

/// The same, with the end of a translated block between the carry and the jump.
#[cfg(all(valgrind, target_arch = "aarch64"))]
#[allow(unsafe_code)]
#[inline(never)]
fn carry(x: u64, bound: u128) -> u64 {
    // SAFETY: the code changes the flags alone.
    unsafe {
        std::arch::asm!(
            "cmp {}, {}", "sbcs xzr, xzr, {}", "b 2f", "2: b.lo 3f", "nop", "3:",
            in(reg) x, in(reg) bound as u64, in(reg) (bound >> 64) as u64,
        );
    }
    0
}

/// A conditional move from memory, whose load a processor may skip.
#[cfg(all(valgrind, target_arch = "x86_64"))]
#[allow(unsafe_code)]
#[inline(never)]
fn load(x: u64) {
    // SAFETY: the code reads one word, and changes its register and the flags.
    unsafe { std::arch::asm!("test {0}, 1", "cmovz {0}, [{1}]", inout(reg) x => _, in(reg) &0u64) };
}

#[inline(never)]
fn index(x: u64, table: &[u8; 256]) -> u64 {
    table[(x & 255) as usize] as u64
}

#[inline(never)]
fn division(x: u64, by: u32) -> u64 {
    (x as u32 / by) as u64
}

/// One operation in floating point to a function, which prints its name. The secret lies in rax, in memory, in each
/// lane of xmm0 and in the upper half of xmm1 and of ymm2, while xmm3 is public. The quiet ones must not be reported.
#[cfg(all(valgrind, target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod floats {
    macro_rules! plant {
        ($all:ident, $more:literal: $($name:ident $code:literal)*) => {
            pub fn $all(x: u64) {
                $(
                    #[inline(never)]
                    fn $name(x: u64) {
                        // SAFETY: the code reads x, and changes only registers that a call may change.
                        unsafe {
                            std::arch::asm!(
                                "mov rax, [rcx]", "movq xmm0, rax", "unpcklpd xmm0, xmm0", "xorps xmm1, xmm1",
                                "movhps xmm1, [rcx]", "xorps xmm3, xmm3", $more, $code,
                                inout("rcx") &x => _, clobber_abi("C"),
                            );
                        }
                    }
                    println!("planted {}", stringify!($name));
                    $name(x);
                )*
            }
        };
    }
    plant!(plain, "":
        sum "addsd xmm3, xmm0" product "mulss xmm0, xmm3" quotient "divsd xmm3, xmm0" root "sqrtss xmm3, xmm0"
        sums "addpd xmm3, xmm1" products "mulps xmm1, xmm3" quotients "divpd xmm3, xmm1" roots "sqrtpd xmm3, xmm1"
        least "minsd xmm0, xmm3" order "ucomisd xmm3, xmm0" masks "cmpltps xmm3, xmm1" estimate "rcpss xmm3, xmm0"
        from_integer "cvtsi2sd xmm3, rax" to_integer "cvttsd2si rax, xmm0" from_integers "cvtdq2ps xmm3, xmm1"
        narrow "cvtsd2ss xmm3, xmm0" widen "cvtss2sd xmm3, xmm0" upper_bits "movss xmm0, xmm3; subsd xmm3, xmm0"
        x87 "fld1; fadd qword ptr [rcx]; fstp st(0)" class "fld qword ptr [rcx]; fxam; fstp st(0)"
        from_high "mov rsi, rax; xor edi, edi; call __floattidf" to_wide "call __fixdfti"
        from_low "mov rdi, rax; xor esi, esi; call __floatuntisf" single_to_wide "call __fixsfti"
        library_call "movaps xmm1, xmm3; call hypot"
        after_division "mov ecx, eax; mov eax, 7; cdq; idiv ecx; cvtsi2ss xmm3, ecx"
        quiet_lanes "addsd xmm1, xmm1; ucomisd xmm1, xmm1; movss xmm0, xmm3; mulss xmm0, xmm0; sqrtss xmm0, xmm0"
        quiet_bits "andpd xmm1, xmm0; shufps xmm1, xmm0, 27; fld qword ptr [rcx]; fabs; fchs; fstp st(0)"
    );
    /// A carry that passes an increment, for kept.py.
    #[inline(never)]
    pub fn kept() {
        // SAFETY: the code changes its register and the flags.
        unsafe { std::arch::asm!("inc {0}", "adc {0}, 0", inout(reg) 0u64 => _) };
    }
    #[cfg(target_feature = "avx2")]
    plant!(wide, "vxorps ymm3, ymm3, ymm3; vinsertf128 ymm2, ymm3, xmm0, 1":
        fused "vfmadd213sd xmm0, xmm3, xmm3" factor "vfmadd213sd xmm3, xmm0, xmm3" addend "vfmadd213sd xmm3, xmm3, xmm0"
        rounded "vroundsd xmm3, xmm3, xmm0, 9" halves "vcvtph2ps xmm3, xmm0" to_integers "vcvtps2dq ymm3, ymm2"
        upper_half "vmulpd ymm3, ymm3, ymm2" lower_half "vinsertf128 ymm2, ymm3, xmm0, 0; vaddps ymm3, ymm2, ymm3"
    );
}

/// The same on AArch64. The secret lies in x9, in each lane of v0 and in the upper half of v1, while v3 is public.
#[cfg(all(valgrind, target_arch = "aarch64"))]
#[allow(unsafe_code)]
mod floats {
    macro_rules! plant {
        ($($name:ident $code:literal)*) => {
            pub fn plain(x: u64) {
                $(
                    #[inline(never)]
                    fn $name(x: u64) {
                        // SAFETY: the code reads x, and changes only registers that a call may change.
                        unsafe {
                            std::arch::asm!(
                                "dup v0.2d, x9", "movi v1.2d, #0", "mov v1.d[1], x9", "movi v3.2d, #0", $code,
                                inout("x9") x => _, clobber_abi("C"),
                            );
                        }
                    }
                    println!("planted {}", stringify!($name));
                    $name(x);
                )*
            }
        };
    }
    plant!(
        sum "fadd d3, d3, d0" product "fmul s3, s0, s3" quotient "fdiv d3, d3, d0" root "fsqrt s3, s0"
        sums "fadd v3.2d, v3.2d, v1.2d" products "fmul v3.4s, v1.4s, v3.4s" quotients "fdiv v3.2d, v3.2d, v1.2d"
        roots "fsqrt v3.2d, v1.2d" least "fmin d3, d0, d3" order "fcmp d3, d0" masks "fcmgt v3.4s, v3.4s, v1.4s"
        estimate "frecpe s3, s0" from_integer "scvtf d3, x9" to_integer "fcvtzs x9, d0"
        from_integers "scvtf v3.2d, v1.2d" narrow "fcvt s3, d0" widen "fcvt d3, s0" rounded "frintm d3, d0"
        fused "fmadd d3, d0, d3, d3" addend "fmadd d3, d3, d3, d0"
        from_high "mov x1, x9; mov x0, xzr; bl __floattidf" to_wide "bl __fixdfti"
        from_low "mov x0, x9; mov x1, xzr; bl __floatuntisf" single_to_wide "bl __fixsfti"
        library_call "fmov d1, d3; bl hypot"
        after_division "mov w10, #7; sdiv w10, w10, w9; scvtf s3, w10"
        quiet_lanes "fadd d3, d1, d1; fcmp d1, d1; fsqrt s3, s1"
        quiet_bits "and v1.16b, v1.16b, v0.16b; ext v1.16b, v1.16b, v0.16b, #4; fabs d3, d0; fneg d3, d0"
    );
}

#[inline(never)]
fn outside_product(x: u64) {
    outside::product(x);
    println!("planted outside_product");
}

#[inline(never)]
fn outside_remainder(x: u64) {
    outside::remainder(x);
    println!("planted outside_remainder");
}

/// A test for overflow is a branch too, but one that a correct program never takes. The check lists it apart.
#[inline(never)]
fn checked_sum(x: u64, y: u64) -> u64 {
    x + y
}

/// Leaves its argument in one general and one vector register, and zeros in the argument's own register.
#[cfg(valgrind)]
#[allow(unsafe_code)]
#[inline(never)]
fn registers(x: u64) {
    // SAFETY: the code changes only registers that a call may change.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        std::arch::asm!("mov r11, rdi", "movq xmm15, rdi", "mov edi, 0", inout("rdi") x => _, clobber_abi("C"));
        #[cfg(target_arch = "aarch64")]
        std::arch::asm!("mov x15, x0", "mov v31.d[1], x0", "mov x0, 0", inout("x0") x => _, clobber_abi("C"));
    }
}

/// The same dead frame under the wipe, which must leave nothing.
fn cleared(x: u64) {
    ct::wiped!(4096, {
        black_box(&[x; 100]);
    })
}

/// Frees a block N calls below its caller.
#[inline(never)]
fn below<const N: usize, T>(key: Box<T>) {
    match N {
        0 => drop(black_box(key)),
        1 => below::<0, T>(key),
        2 => below::<1, T>(key),
        3 => below::<2, T>(key),
        _ => below::<3, T>(key),
    }
    black_box(N);
}

/// The free is the last act, so it becomes a jump, which leaves no frame with the name of the type.
#[inline(never)]
fn last(shares: Vec<library::Share>) {
    drop(shares);
}

fn main() {
    let mut x = ct::secret(black_box(0x1234_5677u64));
    if std::env::args().any(|a| a == "opened") {
        x = ct::open(x);
    }
    let sum = branch(x).wrapping_add(index(x, &black_box([3; 256]))).wrapping_add(division(x, black_box(7)));
    black_box(carry(x, black_box(1 << 40)));
    outside_product(x);
    outside_remainder(x);
    #[cfg(valgrind)]
    floats::plain(x);
    #[cfg(all(valgrind, target_arch = "x86_64"))]
    floats::kept();
    #[cfg(all(valgrind, target_arch = "x86_64"))]
    load(x);
    #[cfg(all(valgrind, target_feature = "avx2"))]
    floats::wide(x);
    library::frees(x);
    // One line frees the program's own block and then the library's, which must not hide behind the first.
    for block in black_box(vec![vec![x; 5], library::hands(3, x)]) {
        drop(black_box(block));
    }
    // The same for two pairs of blocks of one size under the same four calls, at two depths, and for three vectors
    // that grow. The second pair lies one call deeper, so that a coarser measure of depth joins one of the pairs.
    below::<2, _>(black_box(Box::new(library::Key([x; 2]))));
    below::<3, _>(library::key(x));
    below::<3, _>(black_box(Box::new(library::Pad([x; 6]))));
    below::<4, _>(library::pad(x));
    last(black_box(vec![library::Share([x; 2])]));
    let mut words = black_box(vec![x; 4]);
    words.push(0);
    black_box((words, library::grows(x), library::twin(x)));
    // The old block of a vector that the program made and grows is its own, whatever the type.
    let mut masks = black_box(vec![library::Mask([x; 3])]);
    masks.push(library::Mask([0; 3]));
    masks[0] = library::Mask([0; 3]);
    black_box(masks);
    ct::watch_stack((0, 0), || {
        black_box(&[x; 100]);
    });
    ct::watch_stack((1, 0), || cleared(x));
    #[cfg(valgrind)]
    for (step, x) in [0, x].into_iter().enumerate() {
        ct::watch_stack((2, step), || registers(x));
    }
    black_box(checked_sum(x, black_box(sum)));
}
