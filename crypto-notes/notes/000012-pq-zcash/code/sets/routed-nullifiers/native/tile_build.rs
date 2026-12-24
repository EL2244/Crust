// tile_build LOG2N [256]: sorts n keys and hashes the tile of section 2.4, on one thread and in memory.
// The default has 184-bit keys and three gaps a leaf; 256 selects 256-bit keys and two gaps a leaf.
// The compression is written over 16 lanes so that the compiler vectorises it, and is checked against the blake3 crate.
use std::time::Instant;
const L: usize = 16;
type V = [u32; L];
const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
#[inline(always)]
fn g(s: &mut [V; 16], a: usize, b: usize, c: usize, d: usize, x: &V, y: &V) {
    for i in 0..L {
        let (mut p, mut q, mut r, mut t) = (s[a][i], s[b][i], s[c][i], s[d][i]);
        p = p.wrapping_add(q).wrapping_add(x[i]);
        t = (t ^ p).rotate_right(16);
        r = r.wrapping_add(t);
        q = (q ^ r).rotate_right(12);
        p = p.wrapping_add(q).wrapping_add(y[i]);
        t = (t ^ p).rotate_right(8);
        r = r.wrapping_add(t);
        q = (q ^ r).rotate_right(7);
        s[a][i] = p;
        s[b][i] = q;
        s[c][i] = r;
        s[d][i] = t;
    }
}
/// each input is a 32-byte key followed by a 64-byte block
fn comp(ctr: u64, inp: &[[u8; 96]; L], out: &mut [[u8; 32]]) {
    let mut m = [[0u32; L]; 16];
    let mut s = [[0u32; L]; 16];
    let w32 = |i: usize, w: usize| u32::from_le_bytes(inp[i][4 * w..4 * w + 4].try_into().unwrap());
    for i in 0..L {
        for w in 0..8 {
            s[w][i] = w32(i, w)
        }
        for w in 0..16 {
            m[w][i] = w32(i, 8 + w)
        }
    }
    for w in 0..4 {
        s[8 + w] = [IV[w]; L]
    }
    s[12] = [ctr as u32; L];
    s[13] = [(ctr >> 32) as u32; L];
    s[14] = [64; L];
    s[15] = [1 | 2 | 8 | 16; L];
    for _ in 0..7 {
        g(&mut s, 0, 4, 8, 12, &m[0], &m[1]);
        g(&mut s, 1, 5, 9, 13, &m[2], &m[3]);
        g(&mut s, 2, 6, 10, 14, &m[4], &m[5]);
        g(&mut s, 3, 7, 11, 15, &m[6], &m[7]);
        g(&mut s, 0, 5, 10, 15, &m[8], &m[9]);
        g(&mut s, 1, 6, 11, 12, &m[10], &m[11]);
        g(&mut s, 2, 7, 8, 13, &m[12], &m[13]);
        g(&mut s, 3, 4, 9, 14, &m[14], &m[15]);
        let o = m;
        for w in 0..16 {
            m[w] = o[PM[w]]
        }
    }
    for (i, o) in out.iter_mut().enumerate() {
        for w in 0..8 {
            o[4 * w..4 * w + 4].copy_from_slice(&(s[w][i] ^ s[w + 8][i]).to_le_bytes())
        }
    }
}
fn one(ctr: u64, x: &[u8; 96]) -> [u8; 32] {
    let mut o = [[0; 32]];
    comp(ctr, &[*x; L], &mut o);
    o[0]
}
/// W words and KB bytes a key, G gaps a leaf
fn run<const W: usize, const KB: usize, const G: usize>(lg: u32) {
    let n = 1usize << lg;
    let cut = !0u64 << 8 * (8 * W - KB);
    let f = |x: u64| {
        let mut z = x.wrapping_mul(0x9E3779B97F4A7C15);
        z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EB);
        z ^ z >> 31
    };
    let nl = n / G + 1;
    let mut a: Vec<[u64; W]> = Vec::with_capacity(G * nl + 1);
    a.push([0; W]);
    a.extend(
        (0..n as u64)
            .map(|i| std::array::from_fn(|j| f(W as u64 * i + j as u64 + 1) & if j == W - 1 { cut } else { !0 })),
    );
    let t = Instant::now();
    a.sort_unstable();
    let ts = t.elapsed().as_secs_f64();
    let t = Instant::now();
    a.resize(G * nl + 1, [!0; W]);
    let put = |b: &mut [u8; 96], k: &[[u64; W]]| {
        for (x, q) in k.iter().enumerate() {
            let mut y = [0u8; 32];
            for j in 0..W {
                y[8 * j..8 * j + 8].copy_from_slice(&q[j].to_be_bytes())
            }
            b[KB * x..KB * x + KB].copy_from_slice(&y[..KB])
        }
    };
    let mut cur = vec![[0u8; 32]; nl];
    let mut c = nl;
    let mut pad = {
        let mut b = [0; 96];
        put(&mut b, &vec![[!0; W]; G + 1]);
        one(8 << 52, &b)
    };
    cur.chunks_mut(L).enumerate().for_each(|(j, o)| {
        let mut b = [[0u8; 96]; L];
        for i in 0..o.len() {
            put(&mut b[i], &a[G * (j * L + i)..G * (j * L + i + 1) + 1])
        }
        comp(8 << 52, &b, o)
    });
    let mut l = 1u64;
    while cur.len() > 1 {
        let mut nx = vec![[0u8; 32]; cur.len().div_ceil(3)];
        c += nx.len();
        nx.chunks_mut(L).enumerate().for_each(|(j, o)| {
            let mut b = [[0u8; 96]; L];
            for i in 0..o.len() {
                for x in 0..3 {
                    b[i][32 * x..32 * x + 32].copy_from_slice(cur.get(3 * (j * L + i) + x).unwrap_or(&pad))
                }
            }
            comp(9 << 52 | l, &b, o)
        });
        pad = one(9 << 52 | l, &[pad; 3].concat().try_into().unwrap());
        cur = nx;
        l += 1;
    }
    let th = t.elapsed().as_secs_f64();
    println!(
        "n=2^{} {}-bit keys: sort {:.2} s, hash {:.2} s ({:.2} compressions a key), {:.1} M keys/s, depth {}, root {:02x?}",
        lg,
        8 * KB,
        ts,
        th,
        c as f64 / n as f64,
        n as f64 / (ts + th) / 1e6,
        l - 1,
        &cur[0][..3]
    );
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let Some(lg) = a.get(1).and_then(|x| x.parse().ok()).filter(|_| a.len() == 2 || a[2..] == ["256"]) else {
        eprintln!("usage: tile_build LOG2N [256]");
        std::process::exit(2)
    };
    {
        let b: [u8; 96] = std::array::from_fn(|i| i as u8);
        let mut x = blake3::Hasher::new_keyed(b[..32].try_into().unwrap()).update(&b[32..]).finalize_xof();
        x.set_position(64 * (8 << 52 | 6));
        let mut y = [0u8; 32];
        x.fill(&mut y);
        assert_eq!(y, one(8 << 52 | 6, &b));
    }
    if a.len() > 2 { run::<4, 32, 2>(lg) } else { run::<3, 23, 3>(lg) }
}
