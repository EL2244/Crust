#!/bin/bash
# hostile.sh build PRINT OUT | run OUT BUILD TRACE: a copy of the print in which ORACLE = 256 label + k replaces the answers of C under one label by a pattern
# (k = 0: zeros, 1: ones, 2: 01 00 .. in blocks of 16, 3: 0 and 1 as first bytes in turn); one process follows the trace with tags made anew.
H=$(dirname "$(realpath "$0")")
if [ $1 = build ]; then export RUSTUP_TOOLCHAIN=$(cd "$H" && rustc --print sysroot); mkdir -p $3; cp -r $2/c $2/rust $3/; cd "$3" || exit 2
  sed -i 's/^  p_sponge_squeeze(pos, 136, 4, state, out, out_len);/&hook(m0[0], out, out_len);/; 1a #include <stdlib.h>\nstatic void hook(uint64_t l, uint8_t *o, uint64_t n) { const char *e = getenv("ORACLE"); uint64_t m = e ? strtoull(e, 0, 0) : 0, k = m \& 255; if (m >> 8 == l) for (uint64_t i = 0; i < n; i++) o[i] = k == 1 ? 255 : i % 16 ? 0 : k == 2 ? 1 : k == 3 ? i / 16 % 2 : 0; }' c/prog.c
  sed -i 's/^    sponge_squeeze(pos, 136, 4, &mut state, out);/&hook(m0[0], out);/' rust/src/lib.rs
  echo 'pub static MODE: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
fn hook(l: u8, o: &mut [u8]) { let m = MODE.load(core::sync::atomic::Ordering::Relaxed); let k = m & 255; if m >> 8 == l as u64 { for i in 0..o.len() { o[i] = if k == 1 { 255 } else if i % 16 != 0 { 0 } else if k == 2 { 1 } else if k == 3 { (i / 16 % 2) as u8 } else { 0 }; } } }' >> rust/src/lib.rs
  sed 's/^    \*g() = S/    prog::MODE.store(std::env::var("ORACLE").map_or(0, |x| x.parse().unwrap()), std::sync::atomic::Ordering::Relaxed);\n&/' $H/../lib.rs > lib.rs
  F='--edition 2021 -C opt-level=2 -C debug-assertions -C overflow-checks -A warnings'; rustc $F --crate-type rlib --crate-name prog rust/src/lib.rs -o libprog.rlib && rustc $F --crate-type cdylib --extern prog=libprog.rlib lib.rs -o lib.so; mv rust rust-src; exit; fi
for l in ${LABELS:-69 70 73 75 76 79 80 90}; do for k in 0 1 2 3; do echo "oracle $l $k"; ORACLE=$((256 * l + k)) LIB=$2/lib.so $2/$3 $4 0 0 1; done; done
