//! Detection on aarch64 Linux, from `AT_HWCAP` and the `MIDR_EL1` that sysfs or `/proc/cpuinfo` shows.

use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

use super::UnsupportedCpu;
use super::cell::CapabilityCell;
use super::overrides::{self, DisableTable};

const WORDS: usize = 1;

/// Bits of the one word.
pub(crate) mod bit {
    pub(crate) const SHA3: u32 = 1 << 0;
    pub(crate) const DIT: u32 = 1 << 1;
    pub(crate) const NEOVERSE_N1: u32 = 1 << 2;
    /// V1, V2 or V3.
    pub(crate) const NEOVERSE_V: u32 = 1 << 3;
}

const HWCAP_SHA3: u64 = 1 << 17;
const HWCAP_DIT: u64 = 1 << 24;

/// Target features that the compiler uses if a build enables them, with their bits of `AT_HWCAP`.
const FLOOR: [(bool, u64, &str); 12] = [
    (true, 1 << 0 | 1 << 1, "Advanced SIMD"),
    (true, 1 << 3 | 1 << 4, "AES and PMULL"),
    (cfg!(target_feature = "sha2"), 1 << 5 | 1 << 6, "SHA-1 and SHA-256"),
    (cfg!(target_feature = "lse"), 1 << 8, "LSE"),
    (cfg!(target_feature = "rcpc"), 1 << 15, "RCPC"),
    (cfg!(target_feature = "crc"), 1 << 7, "CRC32"),
    (cfg!(target_feature = "rdm"), 1 << 12, "RDM"),
    (cfg!(target_feature = "dotprod"), 1 << 20, "DotProd"),
    (cfg!(target_feature = "fp16"), 1 << 9 | 1 << 10, "FP16"),
    (cfg!(target_feature = "sha3"), HWCAP_SHA3 | 1 << 21, "SHA-3 and SHA-512"),
    (cfg!(target_feature = "sve"), 1 << 22, "SVE"),
    (cfg!(target_feature = "dit"), HWCAP_DIT, "DIT"),
];
/// The same for `AT_HWCAP2`.
const FLOOR2: [(bool, u64, &str); 2] = [
    (cfg!(target_feature = "sve2"), 1 << 1, "SVE2"),
    (cfg!(target_feature = "rand"), 1 << 16, "RNG"),
];

/// The names that tests and builds for benchmarks can clear.
pub(super) const DISABLE: DisableTable<WORDS> = &[
    ("sha3", [bit::SHA3]),
    ("dit", [bit::DIT]),
    ("neoverse-n1", [bit::NEOVERSE_N1]),
    ("neoverse-v", [bit::NEOVERSE_V]),
];

unsafe extern "C" {
    safe fn getauxval(kind: u64) -> u64;
}

fn hwcap() -> u64 {
    const AT_HWCAP: u64 = 16;
    getauxval(AT_HWCAP)
}

fn hex(text: &str) -> Option<u64> {
    u64::from_str_radix(text.trim().strip_prefix("0x")?, 16).ok()
}

/// The implementer and part fields of `MIDR_EL1`, for the first core that `/proc/cpuinfo` lists.
fn midr_from_cpuinfo(text: &str) -> Option<u64> {
    let field = |name| text.lines().find_map(|l| hex(l.strip_prefix(name)?.split_once(':')?.1));
    Some(field("CPU implementer")? << 24 | field("CPU part")? << 4)
}

fn midr() -> Option<u64> {
    let read = |path| std::fs::read_to_string(path).ok();
    read("/sys/devices/system/cpu/cpu0/regs/identification/midr_el1")
        .and_then(|text| hex(&text))
        .or_else(|| midr_from_cpuinfo(&read("/proc/cpuinfo")?))
}

fn missing(hwcap: u64) -> Option<&'static str> {
    const AT_HWCAP2: u64 = 26;
    let first = |rows: &[(bool, u64, &'static str)], word: u64| {
        rows.iter().find(|&&(built, mask, _)| built && word & mask != mask).map(|row| row.2)
    };
    first(&FLOOR, hwcap).or_else(|| first(&FLOOR2, getauxval(AT_HWCAP2)))
}

/// The features of the processor that the choice of routines reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Features {
    word: u32,
}

impl Features {
    fn of(hwcap: u64, midr: Option<u64>) -> Self {
        const ARM: u64 = 0x41;
        let core = match midr.map(|m| (m >> 24 & 0xff, m >> 4 & 0xfff)) {
            Some((ARM, 0xd0c)) => bit::NEOVERSE_N1,
            Some((ARM, 0xd40 | 0xd4f | 0xd84)) => bit::NEOVERSE_V,
            _ => 0,
        };
        let on = |cap, flag| if hwcap & cap != 0 { flag } else { 0 };
        Self { word: core | on(HWCAP_SHA3, bit::SHA3) | on(HWCAP_DIT, bit::DIT) }
    }

    pub(crate) const fn from_words(words: [u32; WORDS]) -> Self {
        Self { word: words[0] }
    }

    #[inline]
    const fn has(self, mask: u32) -> bool {
        self.word & mask == mask
    }

    #[inline]
    pub(crate) const fn sha3(&self) -> bool {
        self.has(bit::SHA3)
    }

    #[inline]
    pub(crate) const fn dit(&self) -> bool {
        self.has(bit::DIT)
    }

    #[inline]
    pub(crate) const fn is_neoverse_n1(&self) -> bool {
        self.has(bit::NEOVERSE_N1)
    }

    #[inline]
    pub(crate) const fn is_neoverse_v(&self) -> bool {
        self.has(bit::NEOVERSE_V)
    }
}

static DETECTED: CapabilityCell<WORDS> = CapabilityCell::new();
/// Read with a plain load: the cell's acquiring load is an instruction of the floor.
static FLOOR_MET: AtomicBool = AtomicBool::new(false);

pub(super) fn try_init() -> Result<(), UnsupportedCpu> {
    if !FLOOR_MET.load(Relaxed) {
        if let Some(feature) = missing(hwcap()) {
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
    Features::from_words(DETECTED.get_or_init(|| detect(hwcap(), midr())))
}

/// Takes `AT_HWCAP` and the core's identity from the caller, as under an emulator. Returns whether this
/// call came before any detection and so took effect.
///
/// # Safety
///
/// The processor has every feature that `hwcap` reports.
pub unsafe fn init_from_hwcap(hwcap: u64, midr_el1: Option<u64>) -> bool {
    let mut ran = false;
    let _ = DETECTED.get_or_init(|| {
        ran = true;
        detect(hwcap, midr_el1)
    });
    ran
}

fn detect(hwcap: u64, midr: Option<u64>) -> [u32; WORDS] {
    if let Some(feature) = missing(hwcap) {
        panic!("{}", UnsupportedCpu { feature });
    }
    FLOOR_MET.store(true, Relaxed);
    overrides::masked([Features::of(hwcap, midr).word], DISABLE)
}

define_tokens! {
    /// The SHA-3 instructions.
    Sha3 => |f| f.sha3();
    /// The data-independent timing mode.
    Dit => |f| f.dit();
}

/// Setting and clearing `PSTATE.DIT`.
pub(super) mod dit {
    use super::Dit;

    /// Sets `PSTATE.DIT` if the CPU has DIT; returns whether the caller must
    /// clear it again (it was clear on entry and is set now).
    #[inline]
    pub(in crate::cpu) fn enable() -> bool {
        match Dit::get() {
            // SAFETY: the token proves FEAT_DIT is implemented, so the DIT
            // system register and the `MSR DIT, #imm` form exist at EL0.
            Some(_token) => !unsafe { read_and_set() },
            None => false,
        }
    }

    /// Clears `PSTATE.DIT`. Only called by a guard whose `enable` returned
    /// `true`, which implies the `Dit` token was available.
    #[inline]
    pub(in crate::cpu) fn disable() {
        debug_assert!(Dit::get().is_some());
        // SAFETY: only reached after `enable` obtained a `Dit` token in this
        // process (see above), so the instruction exists.
        unsafe { clear() }
    }

    /// Reads `PSTATE.DIT` and, if it is clear, sets it and waits behind a barrier, so that what
    /// follows runs in the mode, speculatively too. Returns the previous value.
    ///
    /// # Safety
    ///
    /// The CPU must implement FEAT_DIT.
    #[target_feature(enable = "dit")]
    unsafe fn read_and_set() -> bool {
        let previous: u64;
        // SAFETY: caller guarantees FEAT_DIT. Deliberately not `nomem`: the
        // block must stay ordered with the memory accesses it protects.
        unsafe {
            core::arch::asm!(
                "mrs {previous}, DIT",
                "tbnz {previous}, #24, 2f",
                "msr DIT, #1",
                "dsb nsh",
                "isb",
                "2:",
                previous = out(reg) previous,
                options(nostack, preserves_flags),
            );
        }
        previous & (1 << 24) != 0
    }

    /// Clears `PSTATE.DIT`.
    ///
    /// # Safety
    ///
    /// The CPU must implement FEAT_DIT.
    #[target_feature(enable = "dit")]
    unsafe fn clear() {
        // SAFETY: caller guarantees FEAT_DIT. Not `nomem`, as above.
        unsafe {
            core::arch::asm!("msr DIT, #0", options(nostack, preserves_flags));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sync::atomic::AtomicU64;

    #[test]
    fn cores_and_floor() {
        assert!(Features::of(0, Some(0x413f_d0c1)).is_neoverse_n1());
        for midr in [0x411f_d401, 0x410f_d4f1, 0x410f_d840] {
            assert_eq!(Features::of(0, Some(midr)), Features::from_words([bit::NEOVERSE_V]));
        }
        assert_eq!(Features::of(0, Some(0x610f_0220)), Features::of(0, None));
        let cpuinfo = "CPU implementer\t: 0x41\nCPU variant\t: 0x3\nCPU part\t: 0xd0c\n";
        assert!(Features::of(0, midr_from_cpuinfo(cpuinfo)).is_neoverse_n1());
        assert_eq!(missing(hwcap()), None);
        assert_eq!(missing(0b11), Some("AES and PMULL"));
        let sha3 = std::arch::is_aarch64_feature_detected!("sha3");
        assert_eq!(Features::of(hwcap(), None).sha3(), sha3);
        assert_eq!(Features::of(hwcap(), None).dit(), std::arch::is_aarch64_feature_detected!("dit"));
        // Another implementer's part with the number of N1, and parts beside those listed.
        for midr in [0x403f_d0c1, 0x423f_d0c1, 0xc13f_d0c1, 0x413f_d0b1, 0x413f_d0d1, 0x413f_50c1, 0x411f_d411] {
            assert_eq!(Features::of(0, Some(midr)), Features::of(0, None));
        }
        assert!(try_init().is_ok() && DETECTED.is_ready());
        // SAFETY: detection has run, so the call changes nothing.
        assert!(!unsafe { init_from_hwcap(0, None) });
    }

    /// In the test binary, `DSB NSH` and `ISB` follow each `MSR DIT, #1`.
    #[test]
    fn a_barrier_follows_the_setting_of_the_mode() {
        let binary = std::fs::read("/proc/self/exe").unwrap();
        let words: std::vec::Vec<u32> = binary.as_chunks().0.iter().map(|w| u32::from_le_bytes(*w)).collect();
        let after: std::vec::Vec<_> = words.windows(3).filter(|w| w[0] == 0xd503_415f).map(|w| (w[1], w[2])).collect();
        assert!(!after.is_empty() && after.iter().all(|&w| w == (0xd503_379f, 0xd503_3fdf)));
    }

    #[test]
    fn the_caller_can_give_the_features_first() {
        use crate::testkit::child;
        assert!(std::panic::catch_unwind(|| detect(0b11, None)).is_err());
        child::assert_child_passed(&child::run_child(concat!(module_path!(), "::given_child"), &[]));
    }

    #[test]
    #[ignore = "run by the_caller_can_give_the_features_first in a child process"]
    fn given_child() {
        if crate::testkit::child::is_child() {
            // SAFETY: fewer features than the processor has.
            assert!(unsafe { init_from_hwcap(hwcap() & !(HWCAP_SHA3 | HWCAP_DIT), Some(0x413f_d0c1)) });
            assert_eq!(features(), Features::from_words([bit::NEOVERSE_N1]));
            assert!(!dit::enable());
            crate::testkit::child::child_done();
        }
    }

    /// The bits that `AT_HWCAP` lacks, and the kinds of entry asked for.
    static HIDDEN: AtomicU64 = AtomicU64::new(0);
    static ASKED: AtomicU64 = AtomicU64::new(0);

    /// Takes the place of the C library's function in the test binary.
    #[unsafe(export_name = "getauxval")]
    extern "C" fn auxiliary_value(kind: u64) -> u64 {
        unsafe extern "C" {
            safe fn __getauxval(kind: u64) -> u64;
        }
        ASKED.fetch_or(1 << (kind % 64), Relaxed);
        __getauxval(kind) & !if kind == 16 { HIDDEN.load(Relaxed) } else { 0 }
    }

    #[test]
    fn a_processor_below_the_floor_is_told() {
        use crate::testkit::child;
        child::assert_child_passed(&child::run_child(concat!(module_path!(), "::floor_child"), &[]));
    }

    #[test]
    #[ignore = "run by a_processor_below_the_floor_is_told in a child process"]
    fn floor_child() {
        if crate::testkit::child::is_child() {
            // A draw too short for the zero check needs no detection.
            crate::rng::fill(&mut [0; 11]).unwrap();
            assert!(!DETECTED.is_ready());
            HIDDEN.store(1 << 3, Relaxed);
            assert_eq!(try_init(), Err(UnsupportedCpu { feature: "AES and PMULL" }));
            HIDDEN.store(0, Relaxed);
            ASKED.store(0, Relaxed);
            assert_eq!((missing(!0), ASKED.load(Relaxed)), (None, 1 << 26));
            try_init().unwrap();
            // The floor is checked once.
            HIDDEN.store(1 << 3, Relaxed);
            try_init().unwrap();
            crate::testkit::child::child_done();
        }
    }

    /// The positions in `asm/hwcap.h` of Linux.
    #[test]
    fn each_feature_is_its_bit() {
        let bits = |rows: &[(bool, u64, &str)]| rows.iter().map(|row| row.1).collect::<std::vec::Vec<_>>();
        let floor = [3, 3 << 3, 3 << 5, 1 << 8, 1 << 15, 1 << 7, 1 << 12, 1 << 20, 3 << 9, 0x11 << 17, 1 << 22, 1 << 24];
        assert_eq!((bits(&FLOOR), bits(&FLOOR2)), (floor.to_vec(), std::vec![1 << 1, 1 << 16]));
        for bit in 0..64 {
            let needed = FLOOR.iter().find(|row| row.0 && row.1 >> bit & 1 == 1);
            assert_eq!(missing(!(1 << bit)), needed.map(|row| row.2));
            let f = Features::of(1 << bit, None);
            assert_eq!((f.sha3(), f.dit()), (bit == 17, bit == 24));
        }
        assert!(FLOOR[0].0 && FLOOR[1].0);
    }
}
