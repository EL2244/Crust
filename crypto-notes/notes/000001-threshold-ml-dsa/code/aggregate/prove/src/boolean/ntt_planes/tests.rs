//! The transform on byte planes against butterflies on single words.
use super::*;
use crate::boolean::tests::words;
use aggregate_buffers::Buf;

type Row = [K; 64];

/// Drawn rows, with zeros in the rows that a test names.
fn drawn(seed: u8, rows: usize, zero: impl Fn(usize) -> bool) -> Vec<Row> {
    let all = words(seed, 64 * rows);
    (0..rows).map(|r| from_fn(|c| K(if zero(r) { 0 } else { all[64 * r + c] }))).collect()
}
/// Rows of eight planes, 64 words each: byte c of plane s is byte s of column c in the tower basis.
fn planes(rows: &[Row]) -> Buf<u64> {
    let mut out = Buf::pooled(64 * rows.len());
    for (row, to) in rows.iter().zip(out.chunks_mut(64)) {
        let tower = row.map(phi_inv);
        let word =
            |k: usize| u64::from_le_bytes(from_fn(|b| (tower[8 * (k % 8) + b] >> (8 * (k / 8))) as u8));
        to.iter_mut().enumerate().for_each(|(k, x)| *x = word(k))
    }
    out
}
/// The layers of a tile of 2^n rows, from the top down.
fn plain(rows: &mut [Row], n: usize, upper: usize, layers: Range<usize>) {
    for l in layers.rev() {
        for (j, block) in rows.chunks_mut(2 << l).enumerate() {
            let (t, (low, high)) = (omega(((upper << (n - l)) + 2 * j) as u64), block.split_at_mut(1 << l));
            for (u, v) in low.as_flattened_mut().iter_mut().zip(high.as_flattened_mut()) {
                *u += t * *v;
                *v += *u
            }
        }
    }
}

#[test]
fn tiles_run_the_layers_of_the_code() {
    // The uppers reach each class, and each step from one class to the next.
    let shapes = [(1, 0, 1), (3, 0, 3), (5, 1, 4), (7, 0, 7), (8, 2, 8), (9, 0, 9)];
    for ((n, lo, top), upper) in
        shapes.into_iter().flat_map(|s| [0, 1, 9, 300, 5000, 1 << 21].map(|u| (s, u)))
    {
        for (way, dead) in [(0, 0), (1, 0), (2, 0), (0, 0x77), (1, 0xdd), (2, 0xfe)] {
            let mut rows = drawn(1, 1 << n, |r| still_dead(dead, top) >> (r % 8) & 1 == 1);
            let (src, tmp, dst) = (planes(&rows), planes(&drawn(2, 1 << n, |_| false)), planes(&rows));
            let mut tab = vec![0; table_words(n - lo)];
            let [s, t, d] = [&src, &tmp, &dst].map(|b| View::rows(b.ptr(), 64));
            // SAFETY: tab has the words of the table, and the three buffers hold 2^n aligned rows of four pairs.
            unsafe {
                let tw = layers(tab.as_mut_ptr(), n, lo, upper);
                tile([[d; 3], [s, t, d], [s, t, t]][way], way == 1, 4, &tw, lo..top, dead);
            }
            _mm_sfence();
            plain(&mut rows, n, upper, lo..top);
            let found = if way == 2 { &tmp } else { &dst };
            assert!(found[..] == planes(&rows)[..], "{n} {lo} {top} {upper} {way} {dead}");
        }
    }
}
#[test]
fn a_tile_reads_runs_and_leaves_out_rows_with_no_memory() {
    for (upper, held) in [(0, 64), (3, 40), (5000, 16), (1 << 21, 48)] {
        let mut rows = drawn(3, 64, |r| r >= held);
        // Runs of four rows lie five rows apart, and the memory ends with the last row that is held.
        let spread = |k: usize| if k % 5 < 4 { rows[k / 5 * 4 + k % 5] } else { [K(7); 64] };
        let src = planes(&Vec::from_iter((0..held / 4 * 5 - 1).map(spread)));
        let (from, dst) =
            (View { run: 5 * 64, log_run: 2, held, ..View::rows(src.ptr(), 64) }, planes(&rows));
        let (mut tab, to) = (vec![0; table_words(6)], View::rows(dst.ptr(), 64));
        // SAFETY: src holds the rows below held, a multiple of 8 where the first pass takes three layers and of
        // 16 where it takes two, and dst holds 64 rows.
        unsafe { tile([from, to, to], false, 4, &layers(tab.as_mut_ptr(), 6, 0, upper), 0..6, 0) };
        plain(&mut rows, 6, upper, 0..6);
        assert!(dst[..] == planes(&rows)[..], "{upper} {held}");
    }
}
#[test]
fn folds_keep_the_lower_half_of_each_layer() {
    let taus: [&[usize]; 7] =
        [&[200], &[40_000], &[3 << 30], &[7, 250], &[65_535, 9], &[1, 2, 255], &[60_000, 300, 5]];
    for (taus, dead) in taus.into_iter().flat_map(|t| [0, 0x55, 0xee].map(|d| (t, d))) {
        let mut rows = drawn(4, 4 << taus.len(), |r| still_dead(dead, 2) >> (r % 8) & 1 == 1);
        let (src, dst) = (planes(&rows), planes(&drawn(5, 4, |_| false)));
        let (t, most) =
            (Vec::from_iter(taus.iter().map(|x| twiddle(*x))), class(*taus.iter().max().unwrap()));
        // SAFETY: src holds four rows for each run and dst four rows, of four pairs each.
        unsafe { fold(View::rows(src.ptr(), 64), View::rows(dst.ptr(), 64), 4, 4, most, &t, dead) };
        for (l, tau) in taus.iter().enumerate().rev() {
            let (low, high) = rows.split_at_mut(4 << l);
            let pairs = low.as_flattened_mut().iter_mut().zip(high.as_flattened());
            pairs.for_each(|(u, v)| *u += omega(*tau as u64) * *v)
        }
        assert!(dst[..] == planes(&rows[..4])[..], "{taus:?} {dead}");
    }
}
#[test]
fn a_walk_gives_rows_of_the_encoded_tile() {
    for (m, count) in [(4, 1), (4, 90), (6, 7), (9, 40)] {
        let mut targets = Vec::from_iter(words(6, count).iter().map(|x| *x as usize % (16 << m)));
        targets.sort();
        let (rows, walk) = (drawn(7, 1 << m, |_| false), Walk::new(&targets, m));
        let (src, dst) = (planes(&rows), planes(&drawn(8, count, |_| true)));
        let mut tab = vec![0; Walk::SCRATCH];
        for h in 0..1 << (m - 4) {
            let from = View::rows(src.ptr().wrapping_add(64 * h), 64 << (m - 4));
            // SAFETY: from names 16 rows of src, dst holds a row for each target, and tab has the scratch words.
            unsafe { walk.add(from, View::rows(dst.ptr(), 64), h, tab.as_mut_ptr(), src.ptr()) }
        }
        for (at, g) in targets.iter().enumerate() {
            let mut code = rows.clone();
            plain(&mut code, m, g >> m, 0..m);
            assert!(dst[64 * at..][..16] == planes(&code[g % (1 << m)..][..1])[..16], "{m} {g}");
        }
    }
}
#[test]
fn rows_stay_dead_if_all_that_they_meet_are() {
    for (dead, beta, r) in (0..=255u8).flat_map(|d| (0..5).flat_map(move |b| (0..8).map(move |r| (d, b, r))))
    {
        let all = (0..8).filter(|i| (i ^ r) % (1 << beta) == 0).all(|i| dead >> i & 1 == 1);
        assert_eq!(still_dead(dead, beta) >> r & 1 == 1, all);
    }
}
#[test]
fn planes_map_and_unpack_to_words() {
    let (x, images) = (words(9, 64), words(10, 64));
    let byte = |k: usize, b: usize| (x[column(8 * (k % 8) + b)] >> (8 * (k / 8))) as u8;
    let held: [u64; 64] = from_fn(|k| u64::from_le_bytes(from_fn(|b| byte(k, b))));
    let m = from_fn(|e| gfni_matrix(from_fn(|b| (images[8 * (e % 8) + b] >> (8 * (e / 8))) as u8)));
    let mut out = [0u64; 64];
    // SAFETY: both arrays hold eight vectors.
    let p = from_fn(|s| unsafe { load(held.as_ptr().add(8 * s)) });
    for (v, words) in unpack(map_planes(&m, p)).into_iter().enumerate() {
        // SAFETY: as above.
        unsafe { store(out.as_mut_ptr().add(8 * v), words) }
    }
    let image = |w: u64| (0..64).filter(|b| w >> b & 1 == 1).fold(0, |sum, b| sum ^ images[b]);
    assert_eq!(out, from_fn(|c| image(x[c])));
}
