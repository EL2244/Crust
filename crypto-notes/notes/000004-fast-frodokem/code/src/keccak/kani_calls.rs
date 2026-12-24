// Written by lean/tools/calls.py from lean/Spec/Contracts.lean and lean/Challenge.lean.

#[cfg(target_arch = "x86_64")]
pub(super) fn kernel_permute(model: *const (), a: &mut [u64; LANES]) {
    let routine = one_of(model, [(model::sha3_keccak_f1600_x1_avx512 as *const (), 0), (model::sha3_keccak_f1600_x1_scalar as *const (), 256)]);
    expect(routine, [Word(at(a)), Holds(&RC), Unused, Unused, Unused, Unused, Unused, Unused]);
}

#[cfg(target_arch = "x86_64")]
pub(super) fn kernel_permute_pair(a: &mut [u64; 50]) {
    let routine = (model::sha3_keccak_f1600_x2_avx2 as *const (), 832);
    expect(routine, [Word(at(a)), Holds(&RC), Holds(&COUNTS), Unused, Unused, Unused, Unused, Unused]);
}

#[cfg(target_arch = "aarch64")]
pub(super) fn kernel_permute(model: *const (), a: &mut [u64; LANES]) {
    let routine = one_of(model, [(model::sha3_keccak_f1600_x1_scalar as *const (), 128), (model::sha3_keccak_f1600_x1_sha3 as *const (), 64)]);
    expect(routine, [Word(at(a)), Holds(&RC), Unused, Unused, Unused, Unused, Unused, Unused]);
}
