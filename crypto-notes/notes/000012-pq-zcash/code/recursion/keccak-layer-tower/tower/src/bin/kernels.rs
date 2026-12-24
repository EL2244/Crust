//! kernels: the best times of the encoder, the hashes and the trees, on one core.
//! kernels sorted F: a sorted tree of 2^25 leaves with slow nodes and 2^F blocks, on all cores.
use std::time::Instant;
use tower::{encode::*, keccak, sha::*, small::Small, tree::*};
fn best(n: usize, mut f: impl FnMut()) -> f64 {
    (0..n)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_secs_f64() * 1e9
        })
        .fold(f64::MAX, f64::min)
}
fn sorted(blocks: usize) {
    use tower::{bits::*, sorted::*};
    let f = Small::new(25);
    let rows = Rows { f: &f, r: 159, k: 175, coef: (0..159 * 175u32).map(|i| i.wrapping_mul(2654435761) >> 7).collect() };
    let shape = Shape::parse(4, blocks, "229/16384/0,227/16384/0,214/16384/6,213/16384/6,214/16384/5,215/16384/4,216/16384/3,215/16384/3,220/13776/0,219/13776/0,218/13776/0,218/9744/0,\
        219/4864/0,221/1456/0,220/1456/0,223/368/0,222/368/0,225/96/0,224/96/0,225/48/0,226/24/0,227/12/0,228/6/0,233/1/0");
    let t = Instant::now();
    let tree = Sorted::build(&rows, &shape, &[1; 32]);
    println!("build: {:.1} s on {} threads", t.elapsed().as_secs_f64(), rayon::current_num_threads());
    let (mut s, mut total) = (tower::stream::Stream::new(b"q"), 0);
    for _ in 0..5 {
        let pos: Vec<u64> = (0..6).map(|_| s.below(1 << 25)).collect();
        let cols: Vec<_> = pos.iter().map(|p| column_bytes(&rows.column(*p as u32), 25)).collect();
        let (mut w, t) = (BitWriter::default(), Instant::now());
        tree.open(&pos, &cols, &mut w).unwrap();
        let (open, t) = (t.elapsed().as_secs_f64(), Instant::now());
        assert_eq!(rebuild(&shape, &[1; 32], &pos, &cols, &mut BitReader::new(&w.bytes)), Some(tree.cap()));
        println!("paths {} bytes, opened in {open:.3} s, checked in {:.3} s", w.bytes.len(), t.elapsed().as_secs_f64());
        total += w.bytes.len();
    }
    println!("mean {} bytes", total / 5);
}
fn main() {
    if let Some(f) = std::env::args().nth(2) {
        return sorted(f.parse().unwrap());
    }
    rayon::ThreadPoolBuilder::new().num_threads(1).build_global().unwrap();
    let clock = best(50, || {
        let mut x = 1u64;
        for _ in 0..1 << 18 {
            x = std::hint::black_box(x).wrapping_mul(x);
        }
    }) / (1 << 18) as f64;
    println!("a dependent store, load and product: {clock:.2} ns");
    println!(
        "nonce search: {:.1} ns a nonce",
        best(50, || {
            Midstate::tagged(b"x").search(0, 0, 0, 1 << 16, false, |_, _| true);
        }) / 65536.
    );
    println!(
        "stream: {:.1} ns for 32 bytes",
        best(50, || {
            std::hint::black_box(Midstate::tagged(b"x").stream(1 << 16));
        }) / 2048.
    );
    let mut s = unsafe { std::mem::zeroed() };
    println!(
        "Keccak-f: {:.1} ns a call",
        best(50, || for _ in 0..1000 {
            unsafe { keccak::permute8(std::hint::black_box(&mut s), 24) }
        }) / 8000.
    );
    let rows = |f, r: usize, k: usize| Rows { f, r, k, coef: (0..(r * k) as u32).map(|i| i.wrapping_mul(2654435761) >> 12).collect() };
    let f: Vec<Small> = (20..29).map(Small::new).collect();
    for (l, r, k, hidden) in [
        (24, 440, 800, true),
        (23, 288, 550, true),
        (23, 1280, 3225, true),
        (24, 704, 1000, true),
        (24, 181, 200, false),
        (27, 145, 148, false),
        (25, 159, 175, false),
    ] {
        let rows = rows(&f[l - 20], r, k);
        let len = column_len(r, l as u32);
        let e = Encoder::new(&rows, &vec![1; 8 - len % 8], 12);
        let mut b = e.buffers();
        let enc = best((1 << 18) / e.chunk_len(), || e.encode(77, &mut b)) / e.chunk_len() as f64;
        let all = if hidden {
            best(3, || {
                Forest5::build(&rows, &[7; 4], &keccak::key_state(&[0; 32], 24), 0, 24);
            }) / (4. * 5f64.powi(7))
        } else {
            best(8, || {
                Forest2::build(&rows, 1, 18, 1);
            }) / (1 << 18) as f64
        };
        let calls = if hidden { ((len + 1) / 168 + 1) as f64 + 0.25 } else { ((len + 8) / 64 + 3) as f64 };
        println!("L {l} r {r} k {k}: chunk 2^{}, encoding {enc:.0} ns a column ({:.3} a butterfly), tree {all:.0} ns a column, {calls} {} calls ({:.1} each, less encoding)",
            e.c + 3, enc / (r as f64 * (k as f64).log2().ceil() / 2.), if hidden { "Keccak" } else { "SHA-256" }, (all - enc) / calls);
    }
}
