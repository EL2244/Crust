//! The recursive design's epoch tree and record, hashed while the sorted words stream past.
//!
//! Leaf a hashes the words 3a to 3a + 3 of the sorted list, which starts with 0 and is padded
//! with all-ones words. A node hashes four nodes, of which the missing ones are 0. The record hashes the
//! four nodes of the top level onto the record before it. Each of the eight lanes builds its own
//! subtree of 256 leaves, and only the tops of these are kept.

use crate::keccak::{block_hash, transpose8};
use crate::sort::{EpochSort, Numeric, Order};
use crate::stream::{Group, Runs};
use crate::Word;
use std::arch::x86_64::*;

const LANES: usize = 8;
const HEIGHT: usize = 4;
const GROUP: usize = 1 << (2 * HEIGHT);
const LEAF: u64 = 4 << 48;
const QUAD: u64 = 5 << 48;
const TREE_DOMAIN: u8 = 0x2b;
const RECORD_DOMAIN: u8 = 0x2c;

/// Four words that are hashed together.
pub type Block = [Word; 4];

/// What a tree is built under: the chain's id, the record before this one and the epoch.
#[derive(Clone, Copy)]
pub struct Context {
    pub chain: Word,
    pub previous: Word,
    pub epoch: u64,
}

/// The blocks from a leaf up to the record, the place of each block's hash in the next, and the
/// place in the leaf of the word below the gap.
#[derive(Clone, Debug, PartialEq)]
pub struct Read {
    pub blocks: Vec<Block>,
    pub places: Vec<usize>,
    pub gap: usize,
}

/// The record, and a read for each word that was asked for.
#[derive(Debug, PartialEq)]
pub struct Built {
    pub record: Word,
    pub top: Block,
    pub reads: Vec<Read>,
}

impl Context {
    fn hash(&self, kind: u64, block: &[Word]) -> Word {
        block_hash(&self.chain, block.as_flattened().try_into().unwrap(), kind, TREE_DOMAIN)
    }

    fn record(&self, top: &Block) -> Word {
        let number = self.epoch | self.epoch << 24;
        block_hash(&self.previous, top.as_flattened().try_into().unwrap(), number, RECORD_DOMAIN)
    }

    /// Whether the read shows that `x` is absent from the epoch with this record.
    pub fn absent(&self, record: &Word, read: &Read, x: &Word) -> bool {
        let Read { blocks, places, gap } = read;
        if blocks.len() < 2 || places.len() + 1 != blocks.len() || *gap > 2 || places.iter().any(|&p| p > 3) {
            return false;
        }
        let kind = |level| if level == 0 { LEAF } else { QUAD };
        let linked = |l: usize| self.hash(kind(l), &blocks[l]) == blocks[l + 1][places[l]];
        (0..places.len()).all(linked)
            && self.record(blocks.last().unwrap()) == *record
            && Numeric::compare(&blocks[0][*gap], x).is_lt()
            && Numeric::compare(x, &blocks[0][gap + 1]).is_lt()
    }

    /// The tops of eight groups.
    fn run(&self, run: &[Word]) -> [Word; LANES] {
        assert!(run.len() > 3 * LANES * GROUP);
        let zero = unsafe { _mm512_setzero_si512() };
        let mut waiting = [[zero; 16]; HEIGHT];
        let mut node = [zero; 4];
        for leaf in 0..GROUP {
            let half = |offset: usize| unsafe {
                let at = run.as_ptr().add(3 * leaf + offset);
                transpose8(std::array::from_fn(|lane| _mm512_loadu_si512(at.add(3 * GROUP * lane).cast())))
            };
            let (low, high) = (half(0), half(2));
            let mut body = std::array::from_fn(|i| if i < 8 { low[i] } else { high[i - 8] });
            let mut kind = LEAF;
            for level in 0..=HEIGHT {
                node = block_hash(&self.chain, &body, kind, TREE_DOMAIN);
                if level == HEIGHT {
                    break;
                }
                let place = leaf >> (2 * level) & 3;
                waiting[level][4 * place..4 * place + 4].copy_from_slice(&node);
                if place < 3 {
                    break;
                }
                body = waiting[level];
                kind = QUAD;
            }
        }
        let rows = transpose8(std::array::from_fn(|i| if i < 4 { node[i] } else { zero }));
        rows.map(|row| unsafe { std::mem::transmute(_mm512_castsi512_si256(row)) })
    }

    fn leaves(&self, sorted: &[Word]) -> Vec<Word> {
        sorted.windows(4).step_by(3).map(|block| self.hash(LEAF, block)).collect()
    }

    /// Hashes `height` levels up from `level`, one call at a time. Appends to each read the blocks
    /// above the node with the number beside it. Gives the top level.
    fn climb(&self, mut level: Vec<Word>, height: usize, reads: &mut [(usize, &mut Read)]) -> Vec<Word> {
        for _ in 0..height {
            open(&mut level, reads);
            for i in 0..level.len() / 4 {
                level[i] = self.hash(QUAD, &level[4 * i..4 * i + 4]);
            }
            level.truncate(level.len() / 4);
        }
        level
    }

    fn close(&self, mut level: Vec<Word>, reads: &mut [(usize, &mut Read)]) -> (Word, Block) {
        open(&mut level, reads);
        let top: Block = level.try_into().unwrap();
        (self.record(&top), top)
    }
}

/// Fills a level up to whole blocks, and adds to each read the block that holds its node.
fn open(level: &mut Vec<Word>, reads: &mut [(usize, &mut Read)]) {
    level.resize(level.len().next_multiple_of(4), [0; 4]);
    for (at, read) in reads.iter_mut() {
        read.blocks.push(level[*at / 4 * 4..][..4].try_into().unwrap());
        read.places.push(*at % 4);
        *at /= 4;
    }
}

/// The least level with at most four nodes.
fn top_level(leaves: usize) -> usize {
    (0..).find(|l| leaves <= 4 << (2 * l)).unwrap()
}

/// All-ones words that complete the last leaf, when `len` words are left, 0 or a shared word first.
fn padding(len: usize) -> usize {
    3 - (len - 1) % 3
}

fn start(words: &[Word], below: usize) -> Read {
    let leaf = words[below / 3 * 3..][..4].try_into().unwrap();
    Read { blocks: vec![leaf], places: Vec::new(), gap: below % 3 }
}

/// Empties the sorter into a tree. The words asked for must not be all ones.
pub fn build(context: &Context, sorter: &mut EpochSort, asked: &[Word]) -> Built {
    let mut runs = Runs::new(3 * LANES * GROUP, 3 * GROUP, asked);
    let mut tops = Vec::new();
    sorter.drain(&mut |sorted| runs.absorb(sorted, |run| tops.extend(context.run(run))));
    let (rest, groups) = runs.finish(padding);
    let leaves = tops.len() * GROUP + rest.len() / 3;
    let low = top_level(leaves).min(HEIGHT);
    let mut reads: Vec<Read> = groups.iter().map(|g| start(&g.words, g.gap)).collect();
    for first in (0..rest.len() - 1).step_by(3 * GROUP) {
        let group = &rest[first..rest.len().min(first + 3 * GROUP + 1)];
        tops.extend(context.climb(context.leaves(group), low, &mut []));
    }
    for (group, read) in groups.iter().zip(&mut reads) {
        context.climb(context.leaves(&group.words), low, &mut [(group.gap / 3, read)]);
    }
    let node = |g: &Group| (g.number * GROUP + g.gap / 3) >> (2 * low);
    let mut upper: Vec<(usize, &mut Read)> = groups.iter().map(node).zip(&mut reads).collect();
    let level = context.climb(tops, top_level(leaves) - low, &mut upper);
    let (record, top) = context.close(level, &mut upper);
    Built { record, top, reads }
}

/// The same tree by a comparison sort and one hash call at a time.
pub fn build_plain(context: &Context, mut values: Vec<Word>, asked: &[Word]) -> Built {
    values.push([0; 4]);
    values.sort_unstable_by(Numeric::compare);
    values.resize(values.len() + padding(values.len()), [u64::MAX; 4]);
    let below = |x: &Word| values.partition_point(|w| Numeric::compare(w, x).is_le()) - 1;
    let gaps: Vec<usize> = asked.iter().map(below).collect();
    let mut reads: Vec<Read> = gaps.iter().map(|&g| start(&values, g)).collect();
    let leaves = values.len() / 3;
    for a in 0..leaves {
        values[a] = context.hash(LEAF, &values[3 * a..3 * a + 4]);
    }
    values.truncate(leaves);
    let mut all: Vec<(usize, &mut Read)> = gaps.iter().map(|g| g / 3).zip(&mut reads).collect();
    let level = context.climb(values, top_level(leaves), &mut all);
    let (record, top) = context.close(level, &mut all);
    Built { record, top, reads }
}
