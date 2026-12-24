//! The functions of code/ct against their models in lean/Sylvanite/TCB/Model. Returns the number of the first failed check.
use std::hint::black_box as bb;
use sylvanite_ct::*;

#[unsafe(no_mangle)]
pub extern "C" fn failures() -> i32 {
    let mut s = 0x9e3779b97f4a7c15u64;
    let mut values: Vec<u64> = (0..64).flat_map(|k| [(1u64 << k) - 1, 1 << k, !0 << k, !(1 << k)]).chain(0..256).collect();
    values.extend((0..2000).map(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s }));
    for (i, &x) in values.iter().enumerate() {
        let (y, z) = (values[i * 7 % values.len()], values[i * 31 % values.len()]);
        let v = [x, y, z];
        public_slice(&v);
        keep(&v);
        let checks = [
            barrier64(bb(x)) == x && wasm_barrier64(bb(x)) == x,
            barrier32(bb(x as u32)) == x as u32 && wasm_barrier32(bb(x as u32)) == x as u32,
            barrier8(bb(x as u8)) == x as u8 && wasm_barrier8(bb(x as u8)) == x as u8,
            if_top_bit64(bb(x), bb(y)) == if x >= 1 << 63 { y } else { 0 },
            public64(bb(x)) == x && public_bool(bb(x & 1 == 1)) == (x & 1 == 1),
            bb(&v) == &[x, y, z] && hide_ref(&v[1..]) == [y, z],
        ];
        if let Some(k) = checks.iter().position(|ok| !ok) {
            return k as i32 + 1;
        }
    }
    0
}

fn main() {
    std::process::exit(failures())
}
