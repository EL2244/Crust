//! Bit-matrix transposition, in tiles of 64 by 64 bits.

/// Overwrites `target` with the transpose of `source`, which has `rows` rows of `lanes` bits.
/// Both are laid out like the words of a [`BitMatrix`](super::BitMatrix).
pub fn transpose_into(target: &mut [u64], source: &[u64], rows: usize, lanes: usize) {
    assert_eq!(source.len(), rows * lanes.div_ceil(64));
    assert_eq!(target.len(), lanes * rows.div_ceil(64));
    #[cfg(target_feature = "avx512f")]
    // SAFETY: the feature is enabled at compile time.
    unsafe {
        avx512::transpose(target, source, rows, lanes)
    }
    #[cfg(not(target_feature = "avx512f"))]
    portable(target, source, rows, lanes)
}

#[cfg(any(test, not(target_feature = "avx512f")))]
fn portable(target: &mut [u64], source: &[u64], rows: usize, lanes: usize) {
    let (target_stride, source_stride) = (rows.div_ceil(64), lanes.div_ceil(64));
    let steps = [32, 16, 8, 4, 2, 1].map(|width| (width, alternating(width)));
    for i in 0..target_stride {
        for j in 0..source_stride {
            let mut tile = [0; 64];
            (64 * i..rows).zip(&mut tile).for_each(|(row, word)| *word = source[row * source_stride + j]);
            for (width, low) in steps {
                for block in tile.chunks_exact_mut(2 * width) {
                    let (upper, lower) = block.split_at_mut(width);
                    for (a, b) in upper.iter_mut().zip(lower) {
                        let swapped = (*a >> width ^ *b) & low;
                        *a ^= swapped << width;
                        *b ^= swapped;
                    }
                }
            }
            (64 * j..lanes).zip(tile).for_each(|(row, word)| target[row * target_stride + i] = word);
        }
    }
}

/// Runs of `width` ones and `width` zeros, starting with ones.
const fn alternating(width: usize) -> u64 {
    u64::MAX / ((1 << width) + 1)
}

#[cfg(target_feature = "avx512f")]
mod avx512 {
    use super::alternating;
    use std::arch::x86_64::*;

    /// Vector `v` holds rows `8 * v..8 * v + 8`.
    type Tile = [__m512i; 8];

    /// Works on blocks of up to 8 by 8 tiles, so that whole cache lines are read and written.
    #[target_feature(enable = "avx512f")]
    pub fn transpose(target: &mut [u64], source: &[u64], rows: usize, lanes: usize) {
        let (target_stride, source_stride) = (rows.div_ceil(64), lanes.div_ceil(64));
        // block[j][i] is the tile in column j and row i of the source block.
        let mut block = vec![[[_mm512_setzero_si512(); 8]; 8]; source_stride.min(8)];
        for top in (0..target_stride).step_by(8) {
            for left in (0..source_stride).step_by(8) {
                let height = (target_stride - top).min(8);
                let block = &mut block[..(source_stride - left).min(8)];
                for i in 0..height {
                    read_tiles(block, i, &source[64 * (top + i) * source_stride + left..], source_stride);
                    block.iter_mut().for_each(|column| transpose_tile(&mut column[i]));
                }
                for (j, column) in block.iter().enumerate() {
                    write_tiles(
                        &mut target[64 * (left + j) * target_stride + top..],
                        target_stride,
                        column,
                        height,
                    );
                }
            }
        }
    }

    /// Reads the tiles that lie side by side at the start of `words` into row `i` of `block`.
    /// Missing rows read as zero.
    #[target_feature(enable = "avx512f")]
    fn read_tiles(block: &mut [[Tile; 8]], i: usize, words: &[u64], stride: usize) {
        assert!(block.len() <= stride.min(8));
        if words.len() < 63 * stride + block.len() {
            for (j, column) in block.iter_mut().enumerate() {
                let rows = rows_mut(&mut column[i]);
                rows.fill(0);
                rows.iter_mut().zip(words[j..].iter().step_by(stride)).for_each(|(row, word)| *row = *word);
            }
        } else if stride == 1 {
            rows_mut(&mut block[0][i]).copy_from_slice(&words[..64]);
        } else if stride == 2 {
            for (v, pairs) in words[..128].chunks_exact(16).enumerate() {
                // SAFETY: a chunk is as long as two vectors.
                let [first, second] = unsafe { pairs.as_ptr().cast::<[__m512i; 2]>().read_unaligned() };
                (block[0][i][v], block[1][i][v]) = unzip(first, second);
            }
        } else {
            let mask = first_words(block.len());
            // SAFETY: row < 64, and the length test above covers the masked words of row 63.
            let load = |row: usize| unsafe {
                _mm512_maskz_loadu_epi64(mask, words.as_ptr().add(row * stride).cast())
            };
            for v in 0..8 {
                let vectors = transpose_words(std::array::from_fn(|r| load(8 * v + r)));
                for j in 0..8 {
                    if let Some(column) = block.get_mut(j) {
                        column[i][v] = vectors[j];
                    }
                }
            }
        }
    }

    /// Writes the first `count` tiles side by side at the start of `words`, as far as it has rows.
    #[target_feature(enable = "avx512f")]
    fn write_tiles(words: &mut [u64], stride: usize, tiles: &[Tile; 8], count: usize) {
        assert!(count <= stride.min(8));
        if words.len() < 63 * stride + count {
            for (j, &(mut tile)) in tiles[..count].iter().enumerate() {
                words[j..]
                    .iter_mut()
                    .step_by(stride)
                    .zip(rows_mut(&mut tile))
                    .for_each(|(word, row)| *word = *row);
            }
        } else if stride == 1 {
            words[..64].copy_from_slice(rows_mut(&mut { tiles[0] }));
        } else if stride == 2 {
            for (v, pairs) in words[..128].chunks_exact_mut(16).enumerate() {
                let vectors: [__m512i; 2] = zip(tiles[0][v], tiles[1][v]).into();
                // SAFETY: a chunk is as long as two vectors.
                unsafe { pairs.as_mut_ptr().cast::<[__m512i; 2]>().write_unaligned(vectors) };
            }
        } else {
            let (mask, start) = (first_words(count), words.as_mut_ptr());
            for v in 0..8 {
                let rows = transpose_words(std::array::from_fn(|i| tiles[i][v]));
                for r in 0..8 {
                    // SAFETY: the length test above covers the masked words of row 63.
                    unsafe {
                        _mm512_mask_storeu_epi64(start.add((8 * v + r) * stride).cast(), mask, rows[r])
                    };
                }
            }
        }
    }

    /// Exchanges the off-diagonal quarters of every square of side 64, 32, ..., 2.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn transpose_tile(tile: &mut Tile) {
        swap_quarters::<32>(tile);
        swap_quarters::<16>(tile);
        swap_quarters::<8>(tile);
        swap_quarters::<4>(tile);
        swap_quarters::<2>(tile);
        swap_quarters::<1>(tile);
    }

    /// One step of [`transpose_tile`]: each row trades half its bits with the row `WIDTH` away.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn swap_quarters<const WIDTH: usize>(tile: &mut Tile) {
        let splat = |word: u64| _mm512_set1_epi64(word as i64);
        let low = const { alternating(WIDTH) };
        let partners = _mm512_xor_si512(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), splat(WIDTH as u64 % 8));
        let old = *tile;
        for v in 0..8 {
            let upper_rows = (low >> (8 * v)) as u8;
            let keep = _mm512_mask_blend_epi64(upper_rows, splat(!low), splat(low));
            let rotation = _mm512_mask_blend_epi64(upper_rows, splat(64 - WIDTH as u64), splat(WIDTH as u64));
            let traded =
                _mm512_rolv_epi64(_mm512_permutexvar_epi64(partners, old[v ^ (WIDTH / 8)]), rotation);
            // 0xca selects the second operand where the first is set, and the third elsewhere.
            tile[v] = _mm512_ternarylogic_epi64::<0xca>(keep, old[v], traded);
        }
    }

    /// Transposes an 8 by 8 matrix of words.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn transpose_words(mut rows: [__m512i; 8]) -> [__m512i; 8] {
        for _ in 0..3 {
            let old = rows;
            for i in 0..4 {
                (rows[2 * i], rows[2 * i + 1]) = zip(old[i], old[i + 4]);
            }
        }
        rows
    }

    /// The words of `a` and `b` in alternation.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn zip(a: __m512i, b: __m512i) -> (__m512i, __m512i) {
        (
            _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), b),
            _mm512_permutex2var_epi64(a, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), b),
        )
    }

    /// Inverse of [`zip`].
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn unzip(a: __m512i, b: __m512i) -> (__m512i, __m512i) {
        (
            _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), b),
            _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), b),
        )
    }

    fn rows_mut(tile: &mut Tile) -> &mut [u64; 64] {
        // SAFETY: same size, weaker alignment, and every bit pattern is valid for both types.
        unsafe { &mut *std::ptr::from_mut(tile).cast() }
    }

    fn first_words(count: usize) -> __mmask8 {
        ((1u32 << count) - 1) as u8
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BitMatrix, Prg};

    #[test]
    fn matches_the_definition() {
        let mut prg = Prg::new([5; 32]);
        let sizes = [0, 1, 7, 64, 65, 128, 130, 512, 577, 1100];
        for rows in sizes {
            for lanes in sizes {
                let source = prg.matrix(rows, lanes);
                let expected = BitMatrix::from_fn(lanes, rows, |r, l| source.get(l, r));
                for kernel in [transpose_into, portable] {
                    let mut target = vec![u64::MAX; expected.words().len()];
                    kernel(&mut target, source.words(), rows, lanes);
                    assert!(target == expected.words(), "{rows} x {lanes}");
                }
            }
        }
    }

    #[test]
    fn nothing_beyond_the_slices_is_read_or_written() {
        let sizes = [1, 63, 64, 127, 128, 191, 575];
        for (rows, lanes) in sizes.into_iter().flat_map(|rows| sizes.map(|lanes| (rows, lanes))) {
            let source = Prg::new([6; 32]).matrix(rows, lanes);
            let expected = [source.transpose().words(), &[u64::MAX; 16]].concat();
            let (source, mut target) =
                ([source.words(), &[u64::MAX; 16]].concat(), vec![u64::MAX; expected.len()]);
            transpose_into(&mut target[..expected.len() - 16], &source[..source.len() - 16], rows, lanes);
            let padding = |word: &u64| word >> 1 >> ((rows - 1) % 64);
            let last_words = target[..expected.len() - 16].chunks(rows.div_ceil(64)).filter_map(<[_]>::last);
            assert!(target == expected && last_words.map(padding).all(|bits| bits == 0), "{rows} x {lanes}");
        }
    }
}
