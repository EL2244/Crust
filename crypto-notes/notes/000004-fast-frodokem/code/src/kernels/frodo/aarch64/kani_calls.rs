// Written by lean/tools/calls.py from lean/Spec/Contracts.lean and lean/Challenge.lean.

pub(super) fn sample(x: &mut [u8], table: &[u8; 24]) {
    let routine = (model::sample as *const (), 0);
    expect(routine, [Word(at(x)), Word(Wrapping((x.len() / 1) as u64)), Word(at(table)), Unused, Unused, Unused, Unused, Unused]);
    kernel::sample(x, table);
}

pub(super) fn prepare(layout: Runs<Layout>, table: &mut [u8], s: &[u8], rk: &[u8; 176], n: usize, by_column: bool) {
    let routine = match layout.get() {
        Layout::Dot => (model::prep_dot as *const (), 0),
        Layout::Mla => (model::prep_mla as *const (), 0),
    };
    expect(routine, [Word(at(table)), Word(at(s)), Word(at(rk)), Word(Wrapping(n as u64)), Word(if by_column { Wrapping(1u64) << 16usize } else { Wrapping(1u64) }), Unused, Unused, Unused]);
    kernel::prepare(layout, table, s, rk, n, by_column);
}

pub(super) fn sa_tile(layout: Runs<Layout>, out: &mut [u8], table: &mut [u8], rk: &[u8; 176], n: usize, first: usize, states: &mut [u64]) {
    let routine = match layout.get() {
        Layout::Dot => (model::sa_dot as *const (), 464),
        Layout::Mla => (model::sa_mla as *const (), 464),
    };
    expect(routine, [Word(at(out)), Word(at(table)), Word(at(rk)), Word(Wrapping(n as u64)), Word(Wrapping(first as u64)), Word(at(states)), Word(Wrapping((states.len() / 25) as u64)), Holds(&RC)]);
    kernel::sa_tile(layout, out, table, rk, n, first, states);
}

pub(super) fn as_tile(layout: Runs<Layout>, out: &mut [u8], table: &[u8], rk: &[u8; 176], n: usize, first: usize, states: &mut [u64]) {
    let routine = match layout.get() {
        Layout::Dot => (model::as_dot as *const (), 464),
        Layout::Mla => (model::as_mla as *const (), 464),
    };
    expect(routine, [Word(at(out)), Word(at(table)), Word(at(rk)), Word(Wrapping(n as u64)), Word(Wrapping(first as u64)), Word(at(states)), Word(Wrapping((states.len() / 25) as u64)), Holds(&RC)]);
    kernel::as_tile(layout, out, table, rk, n, first, states);
}

pub(super) fn table_rows_as(layout: Runs<Layout>, out: &mut [u8], rows: &[u8], stride: usize, table: &[u8], n: usize) {
    let routine = match layout.get() {
        Layout::Dot => (model::rows_as_dot as *const (), 64),
        Layout::Mla => (model::rows_as_mla as *const (), 0),
    };
    expect(routine, [Word(at(out)), Word(at(rows)), Word(Wrapping(stride as u64)), Word(at(table)), Word(Wrapping(n as u64)), Unused, Unused, Unused]);
    kernel::table_rows_as(layout, out, rows, stride, table, n);
}

pub(super) fn table_rows_sa(layout: Runs<Layout>, out: &mut [u8], rows: &[u8], stride: usize, table: &[u8], first: usize, n: usize, count: usize) {
    let routine = match layout.get() {
        Layout::Dot => (model::rows_sa_dot as *const (), 0),
        Layout::Mla => (model::rows_sa_mla as *const (), 0),
    };
    expect(routine, [Word(at(out)), Word(at(rows)), Word(Wrapping(stride as u64)), Word(at(table) + Wrapping(32u64) * Wrapping(first as u64)), Word(Wrapping(n as u64)), Word(Wrapping(count as u64)), Unused, Unused]);
    kernel::table_rows_sa(layout, out, rows, stride, table, first, n, count);
}

pub(super) fn squeeze_rows(form: Runs<Squeeze>, out: &mut [u8], stride: usize, states: &[u64], blocks: usize) {
    let routine = match form.get() {
        Squeeze::Two => (model::squeeze2 as *const (), 224),
        Squeeze::Three => (model::squeeze3 as *const (), 224),
        Squeeze::Four => (model::squeeze4 as *const (), 624),
    };
    expect(routine, [Word(at(out)), Word(Wrapping(stride as u64)), Word(at(states)), Word(Wrapping(blocks as u64)), Holds(&RC), Unused, Unused, Unused]);
    kernel::squeeze_rows(form, out, stride, states, blocks);
}
