//! Canonical names of lists, many at a time.
//!
//! A name is `H_list(kind and depth, root)`. The root is that of a full `H_nd` tree over `H_ch`
//! hashes of chunks of 16 words, which hold the list in ascending order and then zeros.

use crate::lanes::Tag;
use crate::sort::{insertion_sort, Bytewise, CountingSort};
use crate::Word;
use prime_rows::gadgets::{depth, em, CH};

pub struct Names {
    chunk: Tag,
    node: Tag,
    list: Tag,
    counting: CountingSort,
    /// The lists so far, each filled up to whole chunks, and their lengths.
    words: Vec<Word>,
    lengths: Vec<usize>,
}

impl Names {
    pub fn new() -> Names {
        Names {
            chunk: Tag::new("ch"),
            node: Tag::new("nd"),
            list: Tag::new("list"),
            counting: CountingSort::default(),
            words: Vec::new(),
            lengths: Vec::new(),
        }
    }

    /// Adds a list, given in any order. Refuses a zero or a repeat.
    pub fn add(&mut self, members: &[Word]) -> bool {
        let start = self.words.len();
        self.words.resize(start + members.len().max(1).next_multiple_of(CH), [0; 4]);
        let sorted = &mut self.words[start..start + members.len()];
        if members.len() <= 2 * CH {
            sorted.copy_from_slice(members);
            insertion_sort::<Bytewise>(sorted);
        } else {
            self.counting.sort::<Bytewise>(&[members], 0, sorted);
        }
        let good = sorted.first() != Some(&[0; 4]) && sorted.windows(2).all(|p| p[0] != p[1]);
        if good {
            self.lengths.push(members.len());
        } else {
            self.clear();
        }
        good
    }

    pub fn clear(&mut self) {
        self.words.clear();
        self.lengths.clear();
    }

    /// The names of the lists added since the last call.
    pub fn take(&mut self, kind: u64) -> Vec<Word> {
        let mut chunks = Vec::new();
        self.chunk.hash_rows(CH, &self.words, &mut chunks);
        let mut heads = Vec::with_capacity(2 * self.lengths.len());
        let mut next = 0;
        for &len in &self.lengths {
            let count = len.max(1).div_ceil(CH);
            let root = if count == 1 { chunks[next] } else { self.root(&chunks[next..next + count]) };
            heads.extend([[kind, depth(len) as u64, 0, 0], root]);
            next += count;
        }
        let mut names = Vec::new();
        self.list.hash_rows(2, &heads, &mut names);
        self.clear();
        names
    }

    fn root(&self, chunks: &[Word]) -> Word {
        let mut level = chunks.to_vec();
        let mut height = 0;
        while level.len() > 1 {
            if level.len() % 2 == 1 {
                level.push(em(height));
            }
            let mut above = Vec::with_capacity(level.len() / 2 + 1);
            self.node.hash_rows(2, &level, &mut above);
            level = above;
            height += 1;
        }
        level[0]
    }
}

impl Default for Names {
    fn default() -> Names {
        Names::new()
    }
}
