// rustc -O -C target-cpu=native selftest.rs && ./selftest : one keyed hash to compare with any BLAKE3, and 16 lanes against one
#[allow(dead_code)] mod compress; use compress::*;
fn main() {
    let (k, m): (Dg, [u64; 8]) = (std::array::from_fn(|i| 0x0706050403020100 + 0x0808080808080808 * i as u64), std::array::from_fn(|i| 0x0706050403020100 + 0x0808080808080808 * i as u64));
    let hex: String = compress(&k, &m, 0, LF).iter().flat_map(|w| w.to_le_bytes()).map(|b| format!("{b:02x}")).collect();
    println!("key 00..1f, message 00..3f: {hex}");
    let base = 7 << 32 | 5;
    let ok = unsafe { let w: [u32; 16] = std::mem::transmute(m); let (lo, hi) = tw16(base);
        let o: [[u32; 16]; 16] = std::mem::transmute(compress16(&bcast(&k), &w.map(|x| std::arch::x86_64::_mm512_set1_epi32(x as i32)), lo, hi));
        (0..16).all(|l| { let d: [u32; 8] = std::mem::transmute(compress(&k, &m, base + l as u64, LF)); (0..8).all(|i| o[i][l] == d[i]) }) };
    println!("16 lanes agree: {ok}");
    assert!(ok);
}
