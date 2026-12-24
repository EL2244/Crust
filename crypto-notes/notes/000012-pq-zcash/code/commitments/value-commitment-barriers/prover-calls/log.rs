
// Appended to a copy of prover/src/hash.rs, whose two compression functions are renamed with the suffix _raw.

/// The distinct points hashed so far. A point is named by its kind and by 128 bits of its output.
pub static POINTS: std::sync::Mutex<Option<std::collections::HashSet<(u64, u128)>>> = std::sync::Mutex::new(None);
/// Grinding uses the transcript's tag, and is the only caller that does so 16 calls at a time.
pub const GRINDING: u64 = 16;

fn log(kind: u64, output: [u32; 4]) {
    if let Some(points) = POINTS.lock().unwrap().as_mut() {
        points.insert((kind, unsafe { std::mem::transmute(output) }));
    }
}

pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg {
    let o = compress_raw(k, m, t, lf);
    log(t >> 54, unsafe { std::mem::transmute([o[0], o[1]]) });
    o
}

pub unsafe fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 16] {
    let o = compress16_raw(k, m, tlo, thi);
    let tag = _mm512_cvtsi512_si32(thi) as u32 as u64 >> 22;
    let words: [[u32; 16]; 16] = std::mem::transmute(o);
    for lane in 0..16 {
        log(if tag == T_TR { GRINDING } else { tag }, std::array::from_fn(|i| words[i][lane]));
    }
    o
}
