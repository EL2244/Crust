//! Detection on x86-64, from `CPUID` and `XGETBV`.

use core::arch::x86_64::{__cpuid_count, _xgetbv};
use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

use super::UnsupportedCpu;
use super::cell::CapabilityCell;
use super::overrides::{self, DisableTable};

const WORDS: usize = 4;

/// Bits of the four words: a word of this crate's, leaf 1's `ecx`, and leaf 7's `ebx` and `ecx`.
pub(crate) mod bit {
    pub(crate) const W0_INTEL_CPU: u32 = 1 << 30;
    pub(crate) const W1_AESNI: u32 = 1 << 25;
    pub(crate) const W1_OSXSAVE: u32 = 1 << 27;
    pub(crate) const W2_BMI1: u32 = 1 << 3;
    pub(crate) const W2_AVX2: u32 = 1 << 5;
    pub(crate) const W2_BMI2: u32 = 1 << 8;
    /// Not from the processor: set for the Intel models on which 512-bit code is avoided.
    pub(crate) const W2_AVOID_ZMM: u32 = 1 << 14;
    pub(crate) const W2_AVX512F: u32 = 1 << 16;
    pub(crate) const W2_AVX512BW: u32 = 1 << 30;
    pub(crate) const W2_AVX512VL: u32 = 1 << 31;
    pub(crate) const W3_VAES: u32 = 1 << 9;
    pub(crate) const W3_VNNI: u32 = 1 << 11;
}

/// What the floor asks of words 1 and 2: AES-NI, and x86-64-v3 but for LZCNT, which every processor
/// with BMI2 is taken to have.
const FLOOR: [(usize, u32, &str); 14] = [
    (1, bit::W1_AESNI, "AES-NI"),
    (1, 1 << 13, "CMPXCHG16B"),
    (1, 1 << 23, "POPCNT"),
    (1, 1 << 0, "SSE3"),
    (1, 1 << 19, "SSE4.1"),
    (1, 1 << 20, "SSE4.2"),
    (1, 1 << 9, "SSSE3"),
    (1, 1 << 28, "AVX"),
    (1, 1 << 29, "F16C"),
    (1, 1 << 12, "FMA"),
    (1, 1 << 22, "MOVBE"),
    (2, bit::W2_AVX2, "AVX2"),
    (2, bit::W2_BMI1, "BMI1"),
    (2, bit::W2_BMI2, "BMI2"),
];

/// The names that tests and builds for benchmarks can clear.
pub(super) const DISABLE: DisableTable<WORDS> = &[
    ("intel", [bit::W0_INTEL_CPU, 0, 0, 0]),
    ("avx512f", [0, 0, bit::W2_AVX512F, 0]),
    ("avx512bw", [0, 0, bit::W2_AVX512BW, 0]),
    ("avx512vl", [0, 0, bit::W2_AVX512VL, 0]),
    (
        "avx512",
        [0, 0, bit::W2_AVX512F | bit::W2_AVX512BW | bit::W2_AVX512VL, bit::W3_VAES | bit::W3_VNNI],
    ),
    ("vaes", [0, 0, 0, bit::W3_VAES]),
    ("vnni", [0, 0, 0, bit::W3_VNNI]),
    ("zmm-hint", [0, 0, bit::W2_AVOID_ZMM, 0]),
];

/// The values that detection reads.
#[derive(Clone, Copy)]
struct Raw {
    intel: bool,
    signature: u32,
    leaf1_ecx: u32,
    leaf7_ebx: u32,
    leaf7_ecx: u32,
    xcr0: u64,
}

impl Raw {
    #[inline(always)]
    fn read() -> Self {
        // SAFETY: every x86-64 processor has CPUID. Older compilers, Kani's among them, ask for the block.
        #[allow(unused_unsafe)]
        let leaf = |n| unsafe { __cpuid_count(n, 0) };
        let (leaf0, leaf1) = (leaf(0), leaf(1));
        let leaf7 = (leaf0.eax >= 7).then(|| leaf(7));
        Self {
            intel: (leaf0.ebx, leaf0.edx, leaf0.ecx) == (0x756e_6547, 0x4965_6e69, 0x6c65_746e),
            signature: leaf1.eax,
            leaf1_ecx: leaf1.ecx,
            leaf7_ebx: leaf7.map_or(0, |l| l.ebx),
            leaf7_ecx: leaf7.map_or(0, |l| l.ecx),
            // SAFETY: OSXSAVE says that XGETBV is enabled.
            xcr0: if leaf1.ecx & bit::W1_OSXSAVE != 0 { unsafe { _xgetbv(0) } } else { 0 },
        }
    }

    /// The model, if this is an Intel processor of family 6.
    fn intel_model(&self) -> Option<u32> {
        let s = self.signature;
        (self.intel && (s >> 8) & 0xf == 6).then_some((s >> 4) & 0xf | ((s >> 16) & 0xf) << 4)
    }

    fn features(&self) -> Features {
        const YMM: u64 = 0b0110;
        const ZMM: u64 = 0b1110_0110;
        let (mut w1, mut w2) = (self.leaf1_ecx, self.leaf7_ebx & !bit::W2_AVOID_ZMM);
        // A feature counts only if the operating system saves its registers.
        if self.xcr0 & YMM != YMM {
            w1 &= !(1 << 28 | 1 << 12);
            w2 &= !bit::W2_AVX2;
        }
        if self.xcr0 & ZMM != ZMM {
            w2 &= !(bit::W2_AVX512F | bit::W2_AVX512BW | bit::W2_AVX512VL);
        }
        // Skylake-X and Cascade Lake, Ice Lake and Tiger Lake: BoringSSL's list.
        if matches!(self.intel_model(), Some(85 | 106 | 108 | 125 | 126 | 140 | 141)) {
            w2 |= bit::W2_AVOID_ZMM;
        }
        Features::from_words([if self.intel { bit::W0_INTEL_CPU } else { 0 }, w1, w2, self.leaf7_ecx])
    }
}

/// The features of the processor that the choice of routines reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Features {
    words: [u32; WORDS],
}

impl Features {
    pub(crate) const fn from_words(words: [u32; WORDS]) -> Self {
        Self { words }
    }

    /// The words as recorded.
    #[must_use]
    #[inline]
    pub const fn words(&self) -> [u32; 4] {
        self.words
    }

    #[inline]
    const fn has(&self, word: usize, mask: u32) -> bool {
        self.words[word] & mask == mask
    }

    #[inline]
    pub(crate) const fn is_intel(&self) -> bool {
        self.has(0, bit::W0_INTEL_CPU)
    }

    #[inline]
    pub(crate) const fn avx512f(&self) -> bool {
        self.has(2, bit::W2_AVX512F)
    }

    /// Whether this is a model on which 512-bit code lowers the clock enough to be avoided.
    #[inline]
    pub(crate) const fn avoid_zmm_registers(&self) -> bool {
        self.has(2, bit::W2_AVOID_ZMM)
    }

    fn missing(&self) -> Option<&'static str> {
        FLOOR.iter().find(|&&(word, mask, _)| !self.has(word, mask)).map(|row| row.2)
    }
}

static DETECTED: CapabilityCell<WORDS> = CapabilityCell::new();

pub(super) fn try_init() -> Result<(), UnsupportedCpu> {
    if !DETECTED.is_ready() {
        if let Some(feature) = Raw::read().features().missing() {
            return Err(UnsupportedCpu { feature });
        }
        let _ = features();
    }
    Ok(())
}

/// The features of this processor. The first call detects them, and panics below the floor.
#[must_use]
#[inline]
pub fn features() -> Features {
    Features::from_words(DETECTED.get_or_init(detect))
}

/// What [`features`] has returned, or fewer features if it has not yet run. The words come by way
/// of vector registers, so that a check inside a loop puts no loaded word before a jump
/// (`tools/reload`).
#[must_use]
#[inline(always)]
pub(crate) fn detected() -> Features {
    #[inline(always)]
    fn word<const I: usize>() -> u32 {
        let value;
        // SAFETY: word `I` of the cell is at this offset, an aligned load of four bytes is atomic,
        // and the block has no other effect. A word changes once, from zero, and either value may
        // be returned. AVX is in the floor.
        unsafe {
            core::arch::asm!(
                "vmovd {via}, dword ptr [rip + {cell} + {at}]",
                "vmovd {value:e}, {via}",
                cell = sym DETECTED,
                at = const 4 * I,
                via = out(xmm_reg) _,
                value = lateout(reg) value,
                options(pure, readonly, nostack, preserves_flags),
            );
        }
        value
    }
    Features::from_words([word::<0>(), word::<1>(), word::<2>(), word::<3>()])
}

fn detect() -> [u32; WORDS] {
    let raw = Raw::read();
    let probed = raw.features();
    // From the hardware, whatever `overrides` masks: the registers exist and must be cleared.
    let extended = if Avx512Vl::available_in(&probed) { PRESENT } else { ABSENT };
    EXTENDED_VECTOR_FILE.store(extended, Relaxed);
    MICROARCH.store(Microarch::of(&raw) as u8, Relaxed);
    if let Some(feature) = probed.missing() {
        panic!("{}", UnsupportedCpu { feature });
    }
    overrides::masked(probed.words(), DISABLE)
}

/// The families that the choice of routines tells apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Microarch {
    Intel = 1,
    Other = 3,
    GraniteRapids = 4,
}

static MICROARCH: AtomicU8 = AtomicU8::new(0);

impl Microarch {
    fn of(raw: &Raw) -> Self {
        match raw.intel_model() {
            Some(173) => Self::GraniteRapids,
            _ if raw.intel => Self::Intel,
            _ => Self::Other,
        }
    }

    #[must_use]
    pub(crate) fn get() -> Self {
        let _ = features();
        match MICROARCH.load(Relaxed) {
            1 => Self::Intel,
            4 => Self::GraniteRapids,
            _ => Self::Other,
        }
    }
}

/// Proof that vector registers 16 to 31 and the mask registers exist.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExtendedVectorFile(());

static EXTENDED_VECTOR_FILE: AtomicU8 = AtomicU8::new(0);
const ABSENT: u8 = 1;
const PRESENT: u8 = 2;

impl ExtendedVectorFile {
    #[must_use]
    #[inline(always)]
    pub(crate) fn get() -> Option<Self> {
        match EXTENDED_VECTOR_FILE.load(Relaxed) {
            PRESENT => Some(Self(())),
            ABSENT => None,
            _ => Self::get_slow(),
        }
    }

    #[cold]
    fn get_slow() -> Option<Self> {
        let _ = features();
        (EXTENDED_VECTOR_FILE.load(Relaxed) == PRESENT).then_some(Self(()))
    }
}

define_tokens! {
    /// VAES on 256-bit registers.
    Vaes256 => |f| f.has(3, bit::W3_VAES) && f.has(2, bit::W2_AVX2);
    /// AVX-512 F and VL.
    Avx512Vl => |f| f.avx512f() && f.has(2, bit::W2_AVX512VL);
    /// AVX-512 F, BW, VL and VNNI.
    Avx512Vnni => |f| Avx512Vl::available_in(f) && f.has(2, bit::W2_AVX512BW) && f.has(3, bit::W3_VNNI);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::arch::is_x86_feature_detected as detected;

    #[test]
    fn the_stored_words_are_the_features() {
        assert_eq!(features(), detected());
    }

    #[test]
    fn detection_agrees_with_the_standard_library() {
        let f = Raw::read().features();
        assert_eq!(f.missing(), None);
        assert_eq!(Avx512Vl::available_in(&f), detected!("avx512f") && detected!("avx512vl"));
        assert_eq!(Vaes256::available_in(&f), detected!("vaes") && detected!("avx2"));
        let vnni = detected!("avx512vl") && detected!("avx512bw") && detected!("avx512vnni");
        assert_eq!(Avx512Vnni::available_in(&f), vnni);
    }

    #[test]
    fn the_vendor_and_the_family_are_recorded() {
        let family = Microarch::get();
        let cpuinfo = std::fs::read_to_string("/proc/cpuinfo").unwrap();
        assert_eq!(Raw::read().features().is_intel(), cpuinfo.contains("GenuineIntel"));
        assert_eq!(family, Microarch::of(&Raw::read()));
        assert!(try_init().is_ok() && DETECTED.is_ready());
    }

    #[test]
    fn any_first_call_detects() {
        use crate::testkit::child;
        for first in ["try_init", "family", "registers", "guard"] {
            let run = child::run_child(concat!(module_path!(), "::first_child"), &[("FASTFRODO_TEST_FIRST", first)]);
            child::assert_child_passed(&run);
        }
    }

    #[test]
    #[ignore = "run by any_first_call_detects in a child process"]
    fn first_child() {
        let Ok(first) = std::env::var("FASTFRODO_TEST_FIRST") else { return };
        assert!(!DETECTED.is_ready());
        assert_eq!(detected().words(), [0; WORDS]);
        match first.as_str() {
            "try_init" => try_init().unwrap(),
            "family" => assert_eq!(Microarch::get(), Microarch::of(&Raw::read())),
            "registers" => assert_eq!(ExtendedVectorFile::get().is_some(), detected!("avx512vl")),
            _ => drop(crate::cpu::DitGuard::new()),
        }
        assert!(DETECTED.is_ready());
        // What another processor would have recorded is read back.
        for family in [Microarch::Intel, Microarch::Other, Microarch::GraniteRapids] {
            MICROARCH.store(family as u8, Relaxed);
            assert_eq!(Microarch::get(), family);
        }
        for (recorded, present) in [(PRESENT, true), (ABSENT, false)] {
            EXTENDED_VECTOR_FILE.store(recorded, Relaxed);
            assert_eq!(ExtendedVectorFile::get().is_some(), present);
        }
        crate::testkit::child::child_done();
    }

    /// Runs `call` on this processor with `top` as its highest leaf and without the bits `ecx1` of
    /// leaf 1 and `ebx7` of leaf 7. Also returns the numbers of `CPUID` and `XGETBV` executed.
    fn on_lesser<T>(top: u32, ecx1: u32, ebx7: u32, call: impl FnOnce() -> T) -> (T, u32, u32) {
        use crate::testkit::step::{Op, RAX, RBX, RCX, RDX, stepped};
        let (mut cpuids, mut xgetbvs) = (0, 0);
        let result = stepped(call, &mut |op, r| {
            xgetbvs += u32::from(op == Op::Xgetbv);
            if op == Op::Cpuid {
                cpuids += 1;
                let mut found = __cpuid_count(r[RAX] as u32, r[RCX] as u32);
                match r[RAX] as u32 {
                    0 => found.eax = top,
                    1 => found.ecx &= !ecx1,
                    7 => found.ebx &= !ebx7,
                    _ => (),
                }
                [r[RAX], r[RBX], r[RCX], r[RDX]] = [found.eax, found.ebx, found.ecx, found.edx].map(u64::from);
            }
            op == Op::Cpuid
        });
        (result, cpuids, xgetbvs)
    }

    #[test]
    fn only_what_the_processor_offers_is_read() {
        let read = |top, ecx1| {
            let (raw, cpuids, xgetbvs) = on_lesser(top, ecx1, 0, Raw::read);
            (raw.leaf7_ebx, raw.leaf7_ecx, raw.xcr0, cpuids, xgetbvs)
        };
        let here = Raw::read();
        assert_eq!(read(7, 0), (here.leaf7_ebx, here.leaf7_ecx, here.xcr0, 3, 1));
        assert_eq!(read(6, 0), (0, 0, here.xcr0, 2, 1));
        assert_eq!(read(7, bit::W1_OSXSAVE), (here.leaf7_ebx, here.leaf7_ecx, 0, 3, 0));
        try_init().unwrap();
        assert_eq!(on_lesser(7, bit::W1_AESNI, 0, try_init), (Ok(()), 0, 0));
    }

    #[test]
    fn lesser_processors_are_told() {
        use crate::testkit::child;
        for lacking in ["aes", "avx512vl"] {
            let run = child::run_child(concat!(module_path!(), "::lesser_child"), &[("FASTFRODO_TEST_LACKING", lacking)]);
            child::assert_child_passed(&run);
        }
    }

    #[test]
    #[ignore = "run by lesser_processors_are_told in a child process"]
    fn lesser_child() {
        let Ok(lacking) = std::env::var("FASTFRODO_TEST_LACKING") else { return };
        if lacking == "aes" {
            let refused = Err(UnsupportedCpu { feature: "AES-NI" });
            assert_eq!(on_lesser(7, bit::W1_AESNI, 0, try_init).0, refused);
            assert!(on_lesser(7, bit::W1_AESNI, 0, || std::panic::catch_unwind(features)).0.is_err());
        } else {
            assert!(on_lesser(7, 0, bit::W2_AVX512VL, ExtendedVectorFile::get).0.is_none());
        }
        crate::testkit::child::child_done();
    }

    #[test]
    fn each_name_clears_its_bits() {
        let (f, bw, vl, vaes, vnni) = (1 << 16, 1 << 30, 1 << 31, 1 << 9, 1 << 11);
        let expected = [
            ("intel", [bit::W0_INTEL_CPU, 0, 0, 0]),
            ("avx512f", [0, 0, f, 0]),
            ("avx512bw", [0, 0, bw, 0]),
            ("avx512vl", [0, 0, vl, 0]),
            ("avx512", [0, 0, f | bw | vl, vaes | vnni]),
            ("vaes", [0, 0, 0, vaes]),
            ("vnni", [0, 0, 0, vnni]),
            ("zmm-hint", [0, 0, bit::W2_AVOID_ZMM, 0]),
        ];
        assert_eq!(DISABLE, expected);
    }

    /// The positions in Intel's manual, volume 2A, under CPUID.
    #[test]
    fn each_feature_is_its_bit() {
        let without = |word: usize, bit: u32| {
            let mut words = [!0; WORDS];
            words[word] &= !(1 << bit);
            Features::from_words(words)
        };
        let leaf1 = [
            (0, "SSE3"), (9, "SSSE3"), (12, "FMA"), (13, "CMPXCHG16B"), (19, "SSE4.1"), (20, "SSE4.2"),
            (22, "MOVBE"), (23, "POPCNT"), (25, "AES-NI"), (28, "AVX"), (29, "F16C"),
        ];
        let leaf7 = [(3, "BMI1"), (5, "AVX2"), (8, "BMI2")];
        for (word, bit) in (0..WORDS).flat_map(|word| (0..32).map(move |bit| (word, bit))) {
            let f = without(word, bit);
            let floor = [&[][..], &leaf1, &leaf7, &[]][word];
            assert_eq!(f.missing(), floor.iter().find(|row| row.0 == bit).map(|row| row.1));
            let needs = |bits: &[(usize, u32)]| !bits.contains(&(word, bit));
            assert_eq!(Vaes256::available_in(&f), needs(&[(2, 5), (3, 9)]));
            assert_eq!(Avx512Vl::available_in(&f), needs(&[(2, 16), (2, 31)]));
            assert_eq!(Avx512Vnni::available_in(&f), needs(&[(2, 16), (2, 30), (2, 31), (3, 11)]));
        }
        assert_eq!(bit::W1_OSXSAVE, 1 << 27);
    }

    #[test]
    fn models_and_saved_state() {
        let all = |intel, signature, xcr0| Raw {
            intel,
            signature,
            leaf1_ecx: !0,
            leaf7_ebx: !0,
            leaf7_ecx: !0,
            xcr0,
        };
        let (ice_lake, granite, zen4) =
            (all(true, 0x606a6, 0xe7), all(true, 0xa06d1, 0xe7), all(false, 0xa10f11, 0xe7));
        assert!(ice_lake.features().avoid_zmm_registers());
        assert!(!granite.features().avoid_zmm_registers() && !zen4.features().avoid_zmm_registers());
        let families = [ice_lake, granite, zen4].map(|r| Microarch::of(&r));
        assert_eq!(families, [Microarch::Intel, Microarch::GraniteRapids, Microarch::Other]);
        for model in 0..256 {
            let signature = model >> 4 << 16 | (model & 15) << 4;
            let listed = [0x55, 0x6a, 0x6c, 0x7d, 0x7e, 0x8c, 0x8d].contains(&model);
            for (intel, family) in [(true, 6), (true, 7), (true, 15), (false, 6)] {
                let raw = all(intel, signature | family << 8, 0xe7);
                assert_eq!(raw.features().avoid_zmm_registers(), listed && intel && family == 6);
                assert_eq!(raw.features().is_intel(), intel);
                assert_eq!(raw.features().words()[0] != 0, intel);
            }
        }
        // Bits 1 and 2 of XCR0 are the state of AVX, and bits 5 to 7 what AVX-512 adds.
        for missing in 0..8 {
            let words = all(false, 0, 0xff & !(1 << missing)).features().words();
            let (ymm, zmm) = (matches!(missing, 1 | 2), matches!(missing, 1 | 2 | 5..=7));
            assert_eq!(!words[1], if ymm { 1 << 28 | 1 << 12 } else { 0 });
            let wide = if zmm { 1 << 16 | 3 << 30 } else { 0 };
            assert_eq!(!words[2], 1 << 14 | wide | if ymm { 1 << 5 } else { 0 });
        }
    }
}
