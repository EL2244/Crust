//! Bit matrices against their definitions, bit by bit, and the allocator against a list of its blocks.

use crate::Input;
use std::alloc::{GlobalAlloc, Layout};
use tf_core::{BitMatrix, Prg, alloc::WipingAllocator, sliced};

/// `size` bounds the numbers of rows and lanes.
pub fn matrices(input: &mut Input, size: usize) {
    let mut prg = Prg::new(input.array());
    let (kind, rows, lanes) = (input.byte(), input.length(size), input.length(size));
    let a = prg.matrix(rows, lanes);
    match kind % 6 {
        0 => assert!(a.transpose() == BitMatrix::from_fn(lanes, rows, |i, j| a.get(j, i))),
        1 => {
            let public = prg.matrix(input.length(size / 8), rows);
            let sum = |i, j| (0..rows).fold(false, |sum, k| sum ^ (public.get(i, k) & a.get(k, j)));
            let few = |count: usize| (0..count).step_by(1 + count / 40).chain(count.saturating_sub(2)..count);
            let product = a.mix_rows(&public);
            assert!(few(public.rows()).all(|i| few(lanes).all(|j| product.get(i, j) == sum(i, j))));
            assert!(a.transpose().mix_lanes(&public) == product.transpose());
        }
        2 => {
            let from = input.below(lanes + 1);
            let (count, before, after) =
                (input.below(lanes - from + 1), input.length(size), input.length(size));
            let old = prg.matrix(rows, before + count + after);
            let mut new = old.clone();
            new.xor_lanes(before, &a, from..from + count);
            let added = |i, j| (before..before + count).contains(&j) && a.get(i, j - before + from);
            assert!(new == BitMatrix::from_fn(rows, old.lanes(), |i, j| old.get(i, j) ^ added(i, j)));
            assert!(BitMatrix::concat(&[&a.slice_lanes(0..from), &a.slice_lanes(from..lanes)]) == a);
        }
        3 => {
            let factor = 1 + input.below(24);
            let b = prg.matrix(factor * rows / 8, lanes);
            let (r, l) = if b.rows().is_multiple_of(factor) {
                (b.rows() / factor, lanes * factor)
            } else {
                (lanes, b.rows())
            };
            let bit = |i, j| b.get((i * l + j) / lanes, (i * l + j) % lanes);
            assert!(b.reshape(r, l) == BitMatrix::from_fn(r, l, bit));
        }
        4 => {
            let mut bytes = vec![0; rows * lanes.div_ceil(8)];
            prg.fill(&mut bytes);
            let bit = |i, j: usize| bytes[i * lanes.div_ceil(8) + j / 8] >> (j % 8) & 1 == 1;
            assert!(BitMatrix::from_bytes(rows, lanes, &bytes) == BitMatrix::from_fn(rows, lanes, bit));
            assert!(BitMatrix::from_bytes(rows, lanes, &a.to_bytes()) == a);
            let picked = BitMatrix::from_fn(rows, lanes, |i, j| a.get(rows - 1 - i, j));
            assert!(a.select_rows((0..rows).rev()) == picked);
        }
        _ => {
            let (source, old) = (prg.matrix(3, 64 * rows), prg.matrix(3, 64 * rows));
            let (words, mut new) = (input.below(rows + 1), old.clone());
            let shift = input.below(rows - words + 1);
            for window in sliced::windows(words) {
                window.shifted(shift).store::<3>(&mut new, window.load(&source));
            }
            let moved = |j: usize| (shift..shift + words).contains(&(j / 64));
            let bit = |i, j| if moved(j) { source.get(i, j - 64 * shift) } else { old.get(i, j) };
            assert!(new == BitMatrix::from_fn(3, 64 * rows, bit));
        }
    }
}

/// Blocks are aligned, keep what is written to them, and are zero if they come from the pool.
pub fn allocations(input: &mut Input) {
    let (mut live, mut total): (Vec<(*mut u8, Layout, u8)>, _) = (Vec::new(), 0);
    // SAFETY: sizes are not zero, each block is used within its layout, and each is freed once.
    unsafe {
        let free = |(block, layout, mark): (*mut u8, Layout, u8)| {
            assert!(*block == mark && *block.add(layout.size() - 1) == mark);
            WipingAllocator.dealloc(block, layout);
        };
        for mark in 1..=input.byte() % 32 {
            let layout = Layout::from_size_align(1 + input.length(1 << 16), 1 << input.below(9)).unwrap();
            total += layout.size() + 64;
            let (kind, zeroed) = (input.byte() % 4, layout.size() >= 4096 && layout.align() <= 64);
            if kind >= 2 && !live.is_empty() {
                let (old, old_layout, old_mark) = live.swap_remove(input.below(live.len()));
                if kind == 2 {
                    free((old, old_layout, old_mark));
                    continue;
                }
                let block = WipingAllocator.realloc(old, old_layout, layout.size());
                assert!(*block.add(old_layout.size().min(layout.size()) - 1) == old_mark);
                block.write_bytes(mark, layout.size());
                live.push((block, Layout::from_size_align(layout.size(), old_layout.align()).unwrap(), mark));
                continue;
            }
            let block =
                if kind == 0 { WipingAllocator.alloc(layout) } else { WipingAllocator.alloc_zeroed(layout) };
            assert!(block.addr().is_multiple_of(layout.align()));
            if zeroed || kind != 0 {
                assert!(std::slice::from_raw_parts(block, layout.size()) == vec![0; layout.size()]);
            }
            block.write_bytes(mark, layout.size());
            live.push((block, layout, mark));
        }
        live.into_iter().for_each(free);
        // All the memory that the pool has got back is zero again.
        let layout = Layout::from_size_align(4096 + total, 64).unwrap();
        let block = WipingAllocator.alloc(layout);
        assert!(std::slice::from_raw_parts(block, layout.size()) == vec![0; layout.size()]);
        WipingAllocator.dealloc(block, layout);
    }
}
