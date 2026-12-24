// Written by lean/tools/calls.py from lean/Spec/Contracts.lean and lean/Challenge.lean.

pub(super) fn sample(x: &mut [u8], table: &[u8; 24]) {
    let routine = (model::sample as *const (), 0);
    expect(routine, [Word(at(x)), Word(at(table)), Word(Wrapping((x.len() / 1) as u64)), Unused, Unused, Unused, Unused, Unused]);
    kernel::sample(x, table);
}

pub(super) fn aes_as(form: Runs<AesForm>, out: &mut [u8], st: &[u8], rk: &[u8; 176], stream: &mut [u8], scratch: &mut [u8], n: usize, blocks: usize, rate: usize) {
    let routine = match form.get() {
        AesForm::Aesni => (model::aes_as_aesni as *const (), 144),
        AesForm::Vaes => (model::aes_as_vaes as *const (), 144),
        AesForm::VnniYmm => (model::aes_as_vl as *const (), 144),
        AesForm::Vnni => (model::aes_as_vnni as *const (), 144),
        AesForm::Wino => (model::aes_as_wino as *const (), 144),
    };
    expect(routine, [Word(at(out)), Word(at(st)), Word(at(rk)), Word(at(stream)), Word(at(scratch)), Word(Wrapping(n as u64) | Wrapping(blocks as u64) << 16usize | Wrapping(rate as u64) << 32usize), Unused, Unused]);
    kernel::aes_as(form, out, st, rk, stream, scratch, n, blocks, rate);
}

pub(super) fn aes_sa(form: Runs<AesForm>, out: &mut [u8], s: &[u8], rk: &[u8; 176], stream: &mut [u8], scratch: &mut [u8], n: usize, blocks: usize, rate: usize) {
    let routine = match form.get() {
        AesForm::Aesni => (model::aes_sa_aesni as *const (), 144),
        AesForm::Vaes => (model::aes_sa_vaes as *const (), 144),
        AesForm::VnniYmm => (model::aes_sa_vl as *const (), 144),
        AesForm::Vnni => (model::aes_sa_vnni as *const (), 144),
        AesForm::Wino => (model::aes_sa_wino as *const (), 144),
    };
    expect(routine, [Word(at(out)), Word(at(s)), Word(at(rk)), Word(at(stream)), Word(at(scratch)), Word(Wrapping(n as u64) | Wrapping(blocks as u64) << 16usize | Wrapping(rate as u64) << 32usize), Unused, Unused]);
    kernel::aes_sa(form, out, s, rk, stream, scratch, n, blocks, rate);
}

pub(super) fn sponge2(_runs: Runs<Sponge2>, states: &mut [u64; 50], input: &[u8], out: &mut [u8], blocks: usize, rate_in: usize, rate_out: usize) {
    let routine = (model::sponge2 as *const (), 0);
    expect(routine, [Word(at(states)), Holds(&SPONGE2), Word(at(input)), Word(at(out)), Word(Wrapping(blocks as u64)), Word(Wrapping(rate_in as u64) | Wrapping(rate_out as u64) << 16usize), Unused, Unused]);
    kernel::sponge2(_runs, states, input, out, blocks, rate_in, rate_out);
}

pub(super) fn shake_rows(form: Runs<ShakeRows>, out: &mut [u8], seed: &[u8; 16], first: usize, blocks: usize, stride: usize) {
    let routine = match form.get() {
        ShakeRows::Avx2 => (model::shake_rows4_avx2 as *const (), 1696),
        ShakeRows::Vl => (model::shake_rows4_vl as *const (), 0),
        ShakeRows::Zmm => (model::shake_rows8 as *const (), 0),
    };
    expect(routine, [Word(at(out)), Word(at(seed)), Holds(&RC), Word(Wrapping(first as u64)), Word(Wrapping(blocks as u64)), Word(Wrapping(stride as u64)), Unused, Unused]);
    kernel::shake_rows(form, out, seed, first, blocks, stride);
}

pub(super) fn rows_as(form: Runs<RowsForm>, out: &mut [u8], st: &[u8], rows: &[u8], n: usize, stride: usize, count: usize) {
    let routine = match form.get() {
        RowsForm::Avx2 => (model::rows_as_avx2 as *const (), 0),
        RowsForm::VnniYmm => (model::rows_as_vl as *const (), 0),
        RowsForm::Vnni => (model::rows_as_vnni as *const (), 0),
    };
    expect(routine, [Word(at(out)), Word(at(st)), Word(at(rows)), Word(Wrapping(n as u64)), Word(Wrapping(stride as u64)), Word(Wrapping(count as u64)), Unused, Unused]);
    kernel::rows_as(form, out, st, rows, n, stride, count);
}

pub(super) fn rows_sa(form: Runs<RowsForm>, out: &mut [u8], s: &[u8], first: usize, rows: &[u8], n: usize, stride: usize) {
    let routine = match form.get() {
        RowsForm::Avx2 => (model::rows_sa_avx2 as *const (), 0),
        RowsForm::VnniYmm => (model::rows_sa_vl as *const (), 0),
        RowsForm::Vnni => (model::rows_sa_vnni as *const (), 0),
    };
    expect(routine, [Word(at(out)), Word(at(s) + Wrapping(2u64) * Wrapping(first as u64)), Word(at(rows)), Word(Wrapping(n as u64)), Word(Wrapping(stride as u64)), Unused, Unused, Unused]);
    kernel::rows_sa(form, out, s, first, rows, n, stride);
}
