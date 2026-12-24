//! Detection on Apple's systems, cut out of rust/src/aarch64.rs, beside a stand-in for sysctlbyname (make check-rust-apple).
use fastp::Cpu;
use std::{ffi::*, sync::Mutex};
include!(env!("FASTP_DETECT"));

/// What the system has for DIT, SB and SME: 1, 0, or no such name, with 1 left in the caller's word.
static ANSWERS: Mutex<[Option<i32>; 3]> = Mutex::new([None; 3]);

#[export_name = "sysctlbyname"]
unsafe extern "C" fn answer(name: *const c_char, old: *mut i32, size: *mut usize, new: *mut u8, more: usize) -> i32 {
    let names = [c"hw.optional.arm.FEAT_DIT", c"hw.optional.arm.FEAT_SB", c"hw.optional.arm.FEAT_SME"];
    let known = ANSWERS.lock().unwrap()[names.iter().position(|&x| x == CStr::from_ptr(name)).unwrap()];
    assert!(*size == 4 && new.is_null() && more == 0);
    *old = known.unwrap_or(1);
    -(known.is_none() as i32)
}

fn main() {
    for i in 0..27 {
        let answers = [i % 3, i / 3 % 3, i / 9].map(|x| [Some(1), Some(0), None][x]);
        *ANSWERS.lock().unwrap() = answers;
        let [dit, sb, sme] = answers.map(|x| (x == Some(1)) as u32);
        assert_eq!(detect(), Cpu::A64 | dit * (Cpu::DIT | Cpu::PAIRS | Cpu::TUNED) | sb * Cpu::SB | sme * Cpu::WIDE);
    }
}
