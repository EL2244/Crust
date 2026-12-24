//! Nonces: a Gaussian first part, and the errors of rounding its image to the grid of its row and, at some places, to
//! the fine grid.
use crate::Digest;
use crate::fixed::coin;
use crate::frame::COARSE;
use crate::frame::FINE;
use crate::frame::FIRST;
use crate::frame::bytes;
use crate::group::Group;
use crate::params::CELL;
use crate::params::Places;
use crate::round::Grid;
use crate::round::point;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::Q;
use mldsa::SignedPoly;
use mldsa::ring::from_signed;

/// The most draws for one nonce.
const DRAWS: u16 = 1024;

/// The nonce of one attempt: y, the noise n and the numbers k of the coarse points, which are not reduced.
pub(crate) struct Nonce {
    pub y: Wiped<Vec<SignedPoly>>,
    pub n: Wiped<Vec<SignedPoly>>,
    pub k: Wiped<Vec<[i16; 256]>>,
}

fn words(b: &[u8], out: &mut [u64]) {
    for x in 0..out.len() {
        let mut word = [0u8; 8];
        word.copy_from_slice(&b[8 * x..8 * x + 8]);
        out[x] = u64::from_le_bytes(word);
    }
}
/// First, and whether the draw is good.
fn first(g: &Group, tk: &Digest, j: u16, r: u16, y: &mut [SignedPoly]) -> bool {
    let mut planes = Wiped::new(vec![0u64; g.first.words()]);
    words(&bytes(tk, FIRST, j, r, 0, 8 * g.first.words()).0, &mut planes.0);
    ct::open(g.first.sample(&planes.0, y))
}
/// The image A y mod q.
fn image(g: &Group, y: &[SignedPoly]) -> Wiped<Vec<Poly>> {
    let (mut lifted, mut u) =
        (Wiped::new(vec![[0u32; 256]; y.len()]), Wiped::new(vec![[0u32; 256]; g.row.k2()]));
    for l in 0..y.len() {
        for i in 0..256 {
            lifted.0[l][i] = from_signed(y[l][i]);
        }
    }
    g.a.times(&lifted.0, &mut u.0);
    u
}
/// Rounds one row to a grid of l steps in a cell, and says whether no place failed.
#[inline(never)]
fn round_row(grid: &Grid, l: u32, u: &Poly, b: &[u8], k: &mut [i16; 256], n: &mut SignedPoly) -> bool {
    let (step, points, mut failed) = (CELL / l, 16 * l, 0);
    for i in 0..256 {
        let (at, fail) = grid.round(u64::from(u[i]), coin(b, 12 * i));
        k[i] = at as i16;
        n[i] = point(at, step, points).wrapping_sub(u[i] as i32);
        failed |= fail;
    }
    ct::open(failed) == 0
}
/// Draw number r, and whether it is kept. A draw that fails shows at which row, and its strings serve no other draw.
fn attempt(g: &Group, tk: &Digest, j: u16, r: u16, x: &mut Nonce) -> bool {
    let mut kept = first(g, tk, j, r, &mut x.y.0);
    let u = image(g, &x.y.0);
    for s in 0..g.row.k2() {
        if kept {
            let b = bytes(tk, COARSE, j, r, s as u8, 3072);
            kept = if s == 0 {
                round_row(&g.wide, g.row.l0, &u.0[s], &b.0, &mut x.k.0[s], &mut x.n.0[s])
            } else {
                round_row(&g.coarse, g.row.l, &u.0[s], &b.0, &mut x.k.0[s], &mut x.n.0[s])
            };
        }
    }
    kept
}
/// Nonce, or None if no draw is kept.
pub(crate) fn draw(g: &Group, tk: &Digest, j: u16) -> Option<Nonce> {
    let mut x = Nonce {
        y: Wiped::new(vec![[0; 256]; g.row.l1()]),
        n: Wiped::new(vec![[0; 256]; g.row.k2()]),
        k: Wiped::new(vec![[0; 256]; g.row.k2()]),
    };
    let (mut kept, mut r) = (false, 0);
    while !kept && r < DRAWS {
        kept = attempt(g, tk, j, r, &mut x);
        r += 1;
    }
    if kept { Some(x) } else { None }
}

/// One place of Finer: the new noise, the difference r of numbers, and 1 if the draw fails.
#[inline(always)]
fn finer_place(g: &Group, k: i32, n: i32, coin: u128) -> (i32, i32, u64) {
    let row = &g.row;
    let (points, turn) = (16 * row.l * row.ratio, (row.bb * u64::from(Q)) as i64);
    let u = point(k, row.coarse_step(), 16 * row.l).wrapping_sub(n);
    let a =
        (row.bb as i64).wrapping_mul(i64::from(u)).wrapping_add((row.ba as i64).wrapping_mul(i64::from(n)));
    // Masks for a centre below zero, and for one that has passed a whole turn.
    let (under, over) = (a >> 63, (turn - 1).wrapping_sub(a) >> 63);
    let centre = a.wrapping_add(under & turn).wrapping_sub(over & turn);
    let (at, fail) = g.fine.round(centre as u64, coin);
    let at = at.wrapping_sub(under as i32 & points as i32).wrapping_add(over as i32 & points as i32);
    let noise = point(at, row.fine_step(), points).wrapping_sub(u);
    (noise, at.wrapping_sub(k.wrapping_mul(row.ratio as i32)), fail)
}
/// Finer: refines the noise at the places, and gives the differences r with the keep bit, which is public.
#[inline(never)]
pub(crate) fn finer(
    g: &Group,
    tk: &Digest,
    j: u16,
    x: &mut Nonce,
    places: &Places,
) -> (Wiped<Vec<i32>>, bool) {
    let count = places.at.len();
    let b = bytes(tk, FINE, j, 0, 0, 12 * count);
    let (mut r, mut failed) = (Wiped::new(vec![0i32; count]), 0);
    for i in 0..count {
        let (s, p) = (places.row(i), usize::from(places.at[i]));
        let (noise, step, fail) = finer_place(g, i32::from(x.k.0[s][p]), x.n.0[s][p], coin(&b.0, 12 * i));
        x.n.0[s][p] = noise;
        r.0[i] = step;
        failed |= fail;
    }
    (r, ct::open(failed) == 0)
}

#[cfg(feature = "trial-rows")]
pub mod units;
