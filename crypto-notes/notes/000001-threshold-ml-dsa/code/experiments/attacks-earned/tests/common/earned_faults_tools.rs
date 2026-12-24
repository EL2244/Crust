//! What an adversary computes from messages and from keys that it knows, written from specs/rime-earned.md and the files
//! that it changes. Nothing here calls the crate under attack.
#![allow(dead_code)]
use attacks_earned::algebra::{inverse, quotients};
use mldsa::encode::unpack;
use mldsa::ring::{centre, from_signed, intt, mul, multiply, ntt, sub, sub_assign};
use mldsa::{Matrix, Poly, Q, Xof};

pub type Key = [u8; 32];
pub type Digest = [u8; 64];
/// A vector over the integers.
pub type Ints = Vec<[i64; 256]>;
/// The modulus of responses on small groups, and on replicated pieces.
pub const PRIME: i64 = (1 << 20) - 3;
pub const WORD: i64 = 1 << 20;
pub const HEAD: usize = 73;
pub const ECHO: usize = 16;
const CELL: u32 = 523_776;

fn framed(parts: &[&[u8]]) -> Vec<u8> {
    parts.iter().flat_map(|x| [&(x.len() as u64).to_le_bytes(), *x].concat()).collect()
}
fn read(x: Xof, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    x.finish().squeeze(&mut out);
    out
}
/// H of section 2.
pub fn long(tag: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    read(Xof::labelled(format!("rime-earned/{tag}").as_bytes()).with(&framed(parts)), len)
}
pub fn h<const N: usize>(tag: &str, parts: &[&[u8]]) -> [u8; N] {
    long(tag, parts, N).try_into().expect("a length")
}
/// HK and HR of a fixed set: SHAKE256 under a head of 64 bytes that holds the name.
pub fn headed(name: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut head = name.as_bytes().to_vec();
    head.resize(64, 0);
    read(Xof::shake256().with(&head).with(&framed(parts)), len)
}
/// H_x of the keys on small groups.
pub fn hx(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = Xof::labelled(format!("glaze-groups/{label}").as_bytes());
    parts.iter().for_each(|part| x.absorb_string(part));
    read(x, len)
}
/// A hash whose parts follow one another with no frame.
pub fn plain(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    read(Xof::labelled(label.as_bytes()).with(&parts.concat()), len)
}
/// Sample on a stream, at two variances, as ell + k polynomials.
pub fn sample(
    one: (u64, u64),
    two: (u64, u64),
    l: usize,
    k: usize,
    stream: impl Fn(usize) -> Vec<u8>,
) -> Ints {
    let shape = gauss::Shape::new(one, two, l, k);
    let bytes = stream(136 * shape.blocks());
    let blocks: Vec<[u8; 136]> = bytes.chunks(136).map(|b| b.try_into().expect("a block")).collect();
    let (mut a, mut b) = (vec![[0; 256]; l], vec![[0; 256]; k]);
    assert!(shape.sample(&blocks, &mut a, &mut b));
    a.iter().chain(&b).map(|p| p.map(i64::from)).collect()
}
/// count blocks of F.
pub fn f(key: &Key, purpose: u8, label: &Digest, count: usize) -> Vec<u8> {
    let mut blocks = vec![[0; 136]; count];
    rime::parts::f(key, purpose, 0, label, &mut blocks);
    blocks.concat()
}

/// The echo of a request of steps 1 to 5.
pub fn echo(request: &[u8]) -> [u8; ECHO] {
    h("echo", &[request, &[]])
}
/// vw'' of a signer among t, from its requests of Open, Refine and Reveal with k attempts and an empty context.
pub fn view(gid: &Digest, pk: &[u8], t: usize, k: usize, asked: [&[u8]; 3], msg: &[u8]) -> Digest {
    let ([open, refine, reveal], bits) = (asked.map(|r| &r[HEAD..]), k.div_ceil(8));
    let one: Digest =
        h("view", &[gid, &open[..64], &open[64..72], &open[72..72 + 128 * t], &open[72 + 128 * t..]]);
    let (seeds, named) = refine.split_at(48 * t);
    let two: Digest = h("view2", &[&one, seeds, &named[..bits], &named[bits..]]);
    let mu = mldsa::hash::mu(&mldsa::hash::tr(pk), b"", msg).expect("a context");
    h("view3", &[&two, &mu, &reveal[..bits], &reveal[bits..reveal.len() - 1 - msg.len()]])
}
/// The tag from one signer to another.
pub fn tag(key: &Key, from: u16, to: u16, vw: &Digest) -> Vec<u8> {
    f(key, 17, &h("tag", &[vw, &from.to_le_bytes(), &to.to_le_bytes()]), 1)[..32].to_vec()
}
/// kappa of a pair on small groups, from the stored key k.
pub fn kappa(gid: &Digest, i: u16, l: u16, k: &Key) -> Key {
    h("pair", &[gid, &i.min(l).to_le_bytes(), &i.max(l).to_le_bytes(), k])
}
/// The label of the masks of attempt j, from ctilde and the 256 bytes of c'.
pub fn label(vw: &Digest, j: usize, pick: &[u8]) -> Digest {
    let (ctilde, signs) = pick.split_at(pick.len() - 256);
    h("mask", &[vw, &(j as u16).to_le_bytes(), ctilde, signs])
}
/// c' in these bytes.
pub fn challenge(pick: &[u8]) -> [i64; 256] {
    std::array::from_fn(|i| i64::from(pick[pick.len() - 256 + i] as i8))
}
/// Mask, for l polynomials modulo m.
pub fn mask(key: &Key, label: &Digest, l: usize, m: i64) -> Ints {
    let b = f(key, 18, label, 34);
    let value = |x: usize| {
        let at = 5 * x / 2;
        (i64::from(b[at]) | i64::from(b[at + 1]) << 8 | i64::from(b[at + 2]) << 16) >> (4 * (x % 2))
            & 0xf_ffff
    };
    let all: Vec<i64> = (0..1849).map(value).filter(|&v| v < m).collect();
    all.as_chunks().0[..l].to_vec()
}
/// The values of a masked response, and of one in the clear, behind the echo.
pub fn masked(reply: &[u8], l: usize) -> Ints {
    (0..l).map(|a| unpack(reply, ECHO + 640 * a, 20).map(i64::from)).collect()
}
pub fn clear(reply: &[u8], l: usize) -> Ints {
    (0..l).map(|a| unpack(reply, ECHO + 1 + 608 * a, 19).map(|v| i64::from(v) - (1 << 18))).collect()
}

/// a + k b.
pub fn plus(a: &Ints, k: i64, b: &Ints) -> Ints {
    a.iter().zip(b).map(|(x, y)| std::array::from_fn(|i| x[i] + k * y[i])).collect()
}
/// The residues modulo m around zero.
pub fn centred(a: &Ints, m: i64) -> Ints {
    a.iter().map(|x| x.map(|v| (v + m / 2).rem_euclid(m) - m / 2)).collect()
}
/// c a in Z[X]/(X^256 + 1).
pub fn times(c: &[i64; 256], a: &Ints) -> Ints {
    let term =
        |x: &[i64; 256], i: usize, j: usize| if i >= j { c[j] * x[i - j] } else { -c[j] * x[256 + i - j] };
    a.iter()
        .map(|x| std::array::from_fn(|i| (0..256).filter(|&j| c[j] != 0).map(|j| term(x, i, j)).sum()))
        .collect()
}
/// The vector modulo q.
pub fn lifted(a: &Ints) -> Vec<Poly> {
    a.iter().map(|x| x.map(|v| v.rem_euclid(i64::from(Q)) as u32)).collect()
}
/// z / c around zero, modulo p' or else modulo q.
pub fn over(z: &Ints, c: &[i64; 256], m: i64) -> Option<Ints> {
    if m == PRIME {
        return Some(centred(&quotients(c, z, m)?, m));
    }
    let u = inverse(&c.map(|v| from_signed(v as i32)))?;
    Some(lifted(z).iter().map(|x| multiply(x, &u).map(|v| i64::from(centre(v)))).collect())
}

/// n digits below m from Enc: groups of the size that takes the fewest bits for each digit.
fn grouped(b: &[u8], m: u128, n: usize) -> (Vec<u32>, usize) {
    let width = |g: u32| 128 - (m.pow(g) - 1).leading_zeros();
    let sizes = (1..).take_while(|&g| m.pow(g) <= 1 << 64);
    let g = sizes.fold(1, |best, g| if width(g) * best < width(best) * g { g } else { best }) as usize;
    let (mut out, mut at) = (Vec::new(), 0);
    while out.len() < n {
        let size = g.min(n - out.len());
        let bits = width(size as u32) as usize;
        let mut x: u128 = (0..bits).map(|i| u128::from(b[(at + i) / 8] >> ((at + i) % 8) & 1) << i).sum();
        for _ in 0..size {
            out.push((x % m) as u32);
            x /= m;
        }
        at += bits;
    }
    (out, at.div_ceil(8))
}
fn digits(b: &[u8], m: u32, n: usize) -> Vec<u32> {
    b.iter().map(|&x| u32::from(x)).filter(|&x| x < 256 / m * m).map(|x| x % m).take(n).collect()
}
/// The coarse point of party i in attempt j of k, from its reply to Commit and its opened seeds, on grids of l0 and l
/// steps in a cell.
#[allow(clippy::too_many_arguments)]
pub fn point(
    gid: &Digest,
    i: u16,
    (l0, l): (u32, u32),
    rows: usize,
    (j, k): (usize, usize),
    commit: &[u8],
    low: &[u8],
    high: &[u8],
) -> Vec<Poly> {
    let (places, scored, sent) = (256 * rows, 256 * (rows - 1), &commit[ECHO + 128..]);
    let sent = &sent[sent.len() / k * j..];
    let (mut values, used) = grouped(&sent[places / 2..], l0.into(), 256);
    values.extend(grouped(&sent[places / 2 + used..], l.into(), scored).0);
    let room = |m: u32, n: usize| 256 * n / (256 / m * m) as usize + 8 * n.isqrt() + 64;
    let at = 64 + room(l0, 256 * k);
    let b = long("low", &[gid, &i.to_le_bytes(), low], at + room(l, scored * k));
    let (zero, rest) = (digits(&b[64..at], l0, 256 * k), digits(&b[at..], l, scored * k));
    let pads = [&zero[256 * j..256 * (j + 1)], &rest[scored * j..scored * (j + 1)]].concat();
    let tops = long("high", &[gid, &i.to_le_bytes(), high], 64 + places / 2 * k);
    let nibble = |b: &[u8], p: usize| u32::from(b[p / 2] >> (4 * (p % 2)) & 15);
    let at = |p: usize| {
        let steps = if p < 256 { l0 } else { l };
        let padded = values[p] + steps * nibble(sent, p);
        let pad = pads[p] + steps * nibble(&tops[64..], places * j + p);
        (padded + 16 * steps - pad) % (16 * steps) * (CELL / steps)
    };
    (0..rows).map(|r| std::array::from_fn(|c| at(256 * r + c))).collect()
}
/// A word of the matrix that a fault has struck: row, column, place in the transform and bit.
pub type Flip = (usize, usize, usize, u32);
/// The word at this column and place in the transform of s, where z = y + c s, the point w lies near A' y for the
/// struck matrix A', and t lies near A s. It gives nothing if the row shows no change.
pub fn word(
    a: &Matrix,
    (r, col, p, bit): Flip,
    w: &[Poly],
    z: &Ints,
    c: &[i64; 256],
    t: &[Poly],
) -> Option<u32> {
    let (z, c, mut image) = (lifted(z), c.map(|v| from_signed(v as i32)), vec![[0; 256]; a.k]);
    a.times(&z, &mut image);
    sub_assign(&mut image[r], &multiply(&c, &t[r]));
    let mut gap = w[r];
    sub_assign(&mut gap, &image[r]);
    // The gap is (A' - A) y plus short terms, and (A' - A) y is one unknown times a known polynomial.
    let mut shape = [0; 256];
    shape[p] = sub((a.rows[r][col][p] ^ 1 << bit) % Q, a.rows[r][col][p]);
    intt(&mut shape);
    let fits = |u: u32| (0..256).all(|i| centre(sub(gap[i], mul(u, shape[i]))).abs() < 400_000);
    let nonce = (1..Q).find(|&u| fits(u))?;
    let (mut z, mut c) = (z[col], inverse(&c)?);
    ntt(&mut z);
    ntt(&mut c);
    Some(mul(sub(z[p], nonce), c[p]))
}
/// The word at a place in the transform of a polynomial.
pub fn word_of(x: &[i64; 256], p: usize) -> u32 {
    let mut x = lifted(&vec![*x])[0];
    ntt(&mut x);
    x[p]
}
